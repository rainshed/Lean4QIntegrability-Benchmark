"""What a run of the benchmark writes down, shared by run.py and score.py.

A run is a directory:

    run.json                         what was run: benchmark, project, problems, limits, prover
    results.jsonl                    one record for each trial of each problem
    summary.json                     the totals of the records
    solutions/<id>/<trial>/          Submission.lean and Submission/
    logs/<id>/<trial>/               prover.log, usage.json, verdict.json, the prover's logs

A record says whether the problem was solved, how long the prover took and what
it used.  The time is measured by run.py.  Tokens and cost are whatever the
prover wrote to usage.json: nothing here can observe them.
"""

import argparse
import functools
import json
import math
import os
import platform
import sys
import threading
from datetime import datetime, timezone
from pathlib import Path

import build
import judge as judging
from settings import HERE, PROJECT

SCHEMA_VERSION = 1
# The seconds a prover gets for one problem unless a run says otherwise.  A run
# with another limit says so, and its results compare only with runs of that limit.
STANDARD_TIME_LIMIT = 3600
# The benchmark requires a prover to work without network access.  `none`: its
# process has none, which run.py enforces.  `model-api`: the harness reaches the
# API of its model and nothing else, which the person running it declares.
NETWORK = ("none", "model-api")
SOLVED, UNSOLVED, ERROR = "solved", "unsolved", "error"
# The field of a record's `tokens`, and its name in usage.json.
TOKENS = {
    "input": "input_tokens",
    "output": "output_tokens",
    "cache_read": "cache_read_tokens",
    "cache_write": "cache_write_tokens",
    "reasoning": "reasoning_tokens",
}

WRITING = threading.Lock()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def amount(value, kind=int):
    """A count or a cost as reported, or None: an absent value is unknown, not zero."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    # `json` reads NaN and Infinity, which are no counts.
    if not math.isfinite(value) or value < 0:
        return None
    return kind(value)


def read_usage(path):
    """What a prover reported of itself in usage.json; every field may be missing."""
    try:
        reported = json.loads(path.read_text())
    except (OSError, ValueError, RecursionError):
        reported = None
    if not isinstance(reported, dict):
        reported = {}
    model = reported.get("model")
    return {
        "tokens": {field: amount(reported.get(name)) for field, name in TOKENS.items()},
        "cost_usd": amount(reported.get("cost_usd"), float),
        "model": model if isinstance(model, str) else None,
        "seconds": amount(reported.get("seconds"), float),
    }


def load_listing(environment):
    try:
        return judging.load_listing(environment)
    except judging.Unjudged as fault:
        raise SystemExit(str(fault)) from None


def positive(kind):
    """The reader of a command-line option that is a number above zero."""
    def read(text):
        value = kind(text)
        if not value > 0:
            raise argparse.ArgumentTypeError(f"{text} is not above zero")
        return value

    return read


def origin(listing):
    """Where the problems of a run come from, and what judges its solutions.

    The two checkouts can be at other commits than when the problems were built.
    """
    return {
        **{name: listing[name] for name in ("benchmark", "project", "canary")},
        "judge": {"benchmark": build.state(HERE), "project": build.state(PROJECT)},
    }


def read_info(run):
    """What run.json says, or None if there is none.  Ends the script if this script cannot read it."""
    path = run / "run.json"
    if not path.exists():
        return None
    try:
        info = json.loads(path.read_text())
    except ValueError as fault:
        raise SystemExit(f"{path} cannot be read: {fault}") from None
    version = info.get("schema_version") if isinstance(info, dict) else None
    if version != SCHEMA_VERSION:
        raise SystemExit(f"{path} has the format {version}, and this script reads the format {SCHEMA_VERSION}")
    return info


def machine():
    return {"platform": platform.platform(), "cpus": os.cpu_count()}


def add_declarations(cli, required=True):
    """What only the person who runs a prover can say of it."""
    cli.add_argument(
        "--network", choices=NETWORK, required=required,
        help="`none`: the prover's process has no network access. `model-api`: the harness "
        "reaches the API of its model and nothing else. The benchmark allows nothing more",
    )
    cli.add_argument("--model", help="the model, as its provider names it")
    cli.add_argument("--harness", help="the agent or harness that runs the model")
    cli.add_argument("--harness-version")
    cli.add_argument("--notes", help="anything else a reader of the results should know")


def declarations(options):
    return {
        "model": options.model,
        "harness": options.harness,
        "harness_version": options.harness_version,
        "notes": options.notes,
    }


def planned(problems, trials):
    """The trials that a run is made of, as run.json records its selection."""
    return [(problem_id, trial) for trial in range(1, trials + 1) for problem_id in problems]


def trial_directory(run, kind, problem_id, trial):
    return run / kind / problem_id / str(trial)


def statements(listing):
    return {problem["id"]: problem["statement_sha256"] for problem in listing["problems"]}


def changed(run, listing, names):
    """The problems among `names` that this run already holds in another version than `listing`."""
    earlier = run / "problems.json"
    if not earlier.exists():
        return []
    before, now = statements(json.loads(earlier.read_text())), statements(listing)
    return [name for name in names if before.get(name) != now.get(name)]


def untouched(solution, problem):
    """Whether a solution is missing or still states the problem with `sorry`: nothing to judge."""
    main = solution / f"{build.SOLUTION}.lean"
    template = build.template(problem["module"], problem["statement"])
    return not main.is_file() or main.read_bytes() == template.encode()


def keep_measured(logs, problem, measured):
    """Write down that the prover of a trial has finished, before its solution is judged."""
    write_json(
        logs / "prover.json", {"statement_sha256": problem["statement_sha256"], **measured}
    )


def read_measured(logs, problem):
    """What run.py measured of a prover that has finished, or None if it has not or on another statement."""
    try:
        kept = json.loads((logs / "prover.json").read_text())
        if kept.pop("statement_sha256") != problem["statement_sha256"]:
            return None
        return {field: kept[field] for field in ("seconds", "timed_out", "prover")}
    except (OSError, ValueError, KeyError):
        return None


@functools.cache
def commits():
    """The commits that judge now, which may be later than those that the problems were built from."""
    return {"benchmark": build.head(HERE), "project": build.head(PROJECT)}


def judged(
    problem, solution, environment, run, *, sandboxed=True, timeout=judging.STEP_TIMEOUT, judge=None
):
    """The fields of a record that the judge decides, and its verdict, on a solution of `run`.

    A judge that breaks down is an `error` of this one trial, and the run goes on.
    """
    started = now()
    try:
        verdict = (judge or judging.judge)(
            problem["id"], solution, environment, run=run, sandboxed=sandboxed, timeout=timeout
        )
    except judging.Unjudged as fault:
        verdict = {"verdict": "unjudged", "stage": "judge", "reason": str(fault)}
    except Exception as fault:
        verdict = {
            "verdict": "unjudged", "stage": "judge", "reason": f"{type(fault).__name__}: {fault}",
        }
    outcome = {"verified": SOLVED, "rejected": UNSOLVED}.get(verdict["verdict"], ERROR)
    fields = {
        "outcome": outcome,
        "stage": verdict.get("stage"),
        "reason": verdict.get("reason"),
        "solution_sha256": verdict.get("solution_sha256"),
        "judge": {"started_at": started, "finished_at": now(), **commits()},
    }
    return fields, verdict


def record(problem, trial, fields, usage, *, seconds, timed_out, prover=None, measured=True):
    """One line of results.jsonl."""
    self_reported = ["tokens", "cost_usd"]
    if not measured:
        self_reported.append("seconds")
    return {
        "schema_version": SCHEMA_VERSION,
        "id": problem["id"],
        "trial": trial,
        "statement_sha256": problem["statement_sha256"],
        "outcome": fields["outcome"],
        "stage": fields["stage"],
        "reason": fields["reason"],
        "seconds": seconds,
        "timed_out": timed_out,
        "phases": {"prover": prover, "judge": fields.get("judge")},
        "tokens": usage["tokens"],
        "cost_usd": usage["cost_usd"],
        "model": usage["model"],
        "solution_sha256": fields.get("solution_sha256"),
        "self_reported": self_reported,
    }


def describe(entry):
    """What is printed of a trial when it is over."""
    line = f"{entry['id']} trial {entry['trial']}: {entry['outcome']}"
    if entry["stage"]:
        line += f" ({entry['stage']})"
    if entry["seconds"] is not None:
        line += f", {entry['seconds']} s"
    if prover_failed(entry):
        line += f", the prover exited with {entry['phases']['prover']['exit_status']}"
    if entry["outcome"] == ERROR and entry["reason"]:
        line += ": " + entry["reason"].strip().splitlines()[0]
    return line


def prover_failed(entry):
    """Whether a prover left nothing to judge and says itself that it failed.

    It may never have worked, for instance because it did not find its own files.
    """
    status = (entry["phases"]["prover"] or {}).get("exit_status")
    return entry["stage"] == "no_submission" and status not in (0, None)


def append(run, entry):
    with WRITING, (run / "results.jsonl").open("a+b") as results:
        if results.tell():
            results.seek(-1, os.SEEK_END)
            if results.read(1) != b"\n":
                # The end of a record that was cut off when the machine stopped.
                results.write(b"\n")
        results.write(json.dumps(entry).encode() + b"\n")


def load(run):
    """The records of a run.  One that was cut off is none, and its trial is made again."""
    path = run / "results.jsonl"
    found = []
    if not path.exists():
        return found
    for number, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
        if not line.strip():
            continue
        try:
            entry = json.loads(line)
            # What everything else here asks of a record.
            entry["id"], entry["trial"], entry["outcome"]
            found.append(entry)
        except (ValueError, KeyError, TypeError):
            print(f"{path}: line {number} is no record and is left out", file=sys.stderr)
    return found


def latest(records):
    """{(id, trial): record}: a later record of the same trial replaces an earlier one."""
    return {(entry["id"], entry["trial"]): entry for entry in records}


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2) + "\n")

"""Run a prover on problems of the benchmark, time it, and judge what it wrote (Python 3.11+).

    run.py --prover ~/my_agent/prove.sh --readable ~/my_agent --network model-api \\
        --smoke --output local/runs/my-run

The prover is a command.  It is started once for each trial of each problem, in
a fresh workspace that holds the statement, the definitions it is made of and a file
`Submission.lean`.  It proves `submission` there, adding modules under `Submission/` if it
likes, and exits.  Exit status 75 says that it could not work, for instance because its
sign-in expired: the trial is no attempt then, and the run repeats it when it is
continued.  No other status decides anything.

    BENCHMARK_PROBLEM       the id of the problem
    BENCHMARK_TRIAL         the number of the trial, from 1
    BENCHMARK_TIME_LIMIT    the seconds it has; it is killed when they are over

A run that was stopped continues when it is started again with the same arguments.  A
trial whose prover had finished is then only judged.

The prover may write `usage.json` in the workspace, with any of `model`,
`input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`,
`reasoning_tokens` and `cost_usd`, and it may leave files under `logs/`.  Both
are kept with the run.

A prover works without network access.  `--network none` runs it in a sandbox
that has none.  `--network model-api` is for a harness that must reach the API
of its model: nothing else may be reached, and this script cannot check that.

A prover works from the definitions alone.  With either setting it sees its workspace,
mathlib, Lean, the programs of the system and the files that its command names, and
nothing else of this machine.  `--readable` opens more of it, for instance where its
harness is installed.  A prover writes to its workspace, to a directory for temporary
files that `TMPDIR` names, and to what `--writable` names, for instance where its harness
keeps its state.  The checkouts of the project, which hold the reference proofs, and the
runs, which hold earlier solutions, stay hidden inside what is opened.
A prover that cannot run in this sandbox needs
`--no-prover-sandbox`, and the run then says that nothing held it to this.
"""

import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import build
import judge as judging
import records
import sandbox
import score
import selection
import settings
from settings import HERE

# The judge builds in the environment and in the project, one solution at a time.
JUDGING = threading.Lock()
# The exit status of a prover that could not work.  It is EX_TEMPFAIL of sysexits.h: try again later.
NO_ATTEMPT = 75
# What the first argument of an interpreter ends with, if it is a file.
SCRIPTS = {".py", ".sh", ".js", ".mjs"}
# What must be the same for a run to be continued in its directory: all that its results
# depend on and that its records do not repeat.
SAME = (
    ("benchmark", "commit"), ("project", "commit"), ("selection", "problems"), ("limits",), ("jobs",), ("network",),
    ("prover", "command"), ("prover", "model"), ("prover", "harness"), ("prover", "harness_version"),
    ("prover_sandboxed",), ("prover_readable",), ("prover_writable",), ("judge_sandboxed",),
)


def prover_command(command):
    argv = shlex.split(command)
    if not argv:
        raise SystemExit("--prover is empty")

    def named(argument):
        """A file is named from where this script was started; the prover starts in a workspace."""
        path = os.path.expanduser(argument)
        # Not resolved: the Python of a virtual environment is a link to another one.
        return os.path.abspath(path) if Path(path).is_file() else argument

    found = os.sep not in argv[0] and shutil.which(argv[0])
    argv = [argv[0] if found else named(argv[0]), *map(named, argv[1:])]
    if not shutil.which(argv[0]):
        # In a sandbox it is the sandbox that starts, so this would look like a prover that failed.
        raise SystemExit(f"--prover: {argv[0]} is not a command that can be run")
    # Its interpreter would start and find nothing, for every problem.
    if len(argv) > 1 and Path(argv[1]).suffix in SCRIPTS and not Path(argv[1]).is_file():
        raise SystemExit(f"--prover: there is no file {argv[1]}")
    return argv


def prover_access(run, environment, readable, writable, logs=None):
    """What a prover may read and write.  What is not named here it does not see.

    It reads the system, Lean, the packages and `readable`, and writes to `writable`.  The
    reference proofs and the rest of its run are hidden even inside a directory of these.
    `logs` receives what it prints: on macOS some programs refuse to print to a file that
    is hidden from them.
    """
    return {
        **dict.fromkeys((*judging.programs(), *readable), sandbox.READ),
        **judging.concealed(run),
        build.packages(environment): sandbox.READ,
        **dict.fromkeys(writable, sandbox.WRITE),
        **({logs: sandbox.READ} if logs else {}),
    }


def command_files(argv):
    """The files that a command names, which its prover may read: the program and its arguments."""
    named = [Path(argument) for argument in argv if os.path.isabs(argument) and Path(argument).is_file()]
    found = shutil.which(argv[0])
    return sorted({*named, *([Path(found)] if found else [])})


def secret(paths, run):
    """{path: what it lies in that is hidden from every prover}, for those that lie in such a thing."""
    kept = [Path(os.path.realpath(path)) for path in judging.concealed(run)]
    found = {}
    for path in paths:
        real = Path(os.path.realpath(path))
        for other in kept:
            if other == real or other in real.parents:
                found.setdefault(path, other)
    return found


def opened(writable, run, environment):
    """{path that `--writable` names: what lies in it, or holds it, that no prover may write to}."""
    # The scripts that judge it, and everything else here but what `local/` holds besides.
    own = [settings.FILE, *(path for path in HERE.iterdir() if path != settings.LOCAL)]
    kept = {
        Path(os.path.realpath(path)) for path in (
            *judging.concealed(run), environment, build.packages(environment), *judging.programs(), *own,
        )
    }
    found = {}
    for path in writable:
        for other in sorted(kept):
            if other == path or other in path.parents or path in other.parents:
                found.setdefault(path, other)
    return found


def run_prover(argv, workspace, log, *, problem, trial, time_limit, access, network, temporary):
    """Start the prover and wait for it.  Returns its record fields, or the reason it did not start."""
    env = dict(
        os.environ,
        TMPDIR=str(temporary),
        BENCHMARK_PROBLEM=problem["id"],
        BENCHMARK_TRIAL=str(trial),
        BENCHMARK_TIME_LIMIT=str(time_limit),
    )
    started_at, started = records.now(), time.monotonic()
    with log.open("w") as stream:
        try:
            status = sandbox.run(
                argv, access, network=network, timeout=time_limit,
                cwd=workspace, env=env, stdout=stream, stderr=subprocess.STDOUT,
            )
        except OSError as fault:
            said = judging.tail(judging.output(log))
            return None, f"the prover did not start: {fault}" + (f": {said}" if said else "")
    seconds = round(time.monotonic() - started, 2)
    phase = {"started_at": started_at, "finished_at": records.now(), "exit_status": status}
    return {"seconds": seconds, "timed_out": status is None, "prover": phase}, None


def collect(workspace, solution, logs):
    """Keep the solution, the usage report and the prover's logs of a workspace."""
    solution.mkdir(parents=True)
    try:
        files = judging.solution_files(workspace)
    except PermissionError:
        files = {}
    for inside, path in files.items():
        try:
            data = path.read_bytes()
        except PermissionError as fault:
            # The prover shut it, so it did not hand it in.  That is no fault of the run.
            print(f"{workspace}: {inside} was not kept: {fault}", file=sys.stderr)
            continue
        (solution / inside).parent.mkdir(parents=True, exist_ok=True)
        (solution / inside).write_bytes(data)
    usage, kept = workspace / "usage.json", workspace / "logs"
    try:
        if usage.is_file() and not usage.is_symlink():
            shutil.copyfile(usage, logs / "usage.json")
        if kept.is_dir() and not kept.is_symlink():
            shutil.copytree(kept, logs / "prover", symlinks=True, dirs_exist_ok=True)
    except (OSError, shutil.Error) as fault:
        # A log that cannot be kept takes nothing from the solution.
        print(f"{workspace}: some logs were not kept: {fault}", file=sys.stderr)


def run_trial(problem, trial, config, judge=None):
    """One trial of one problem, and its record whatever happens in it."""
    try:
        entry = attempt(problem, trial, config, judge)
    except Exception as fault:
        # One trial that breaks down is an `error` and does not end the run.
        fields = {
            "outcome": records.ERROR, "stage": "runner", "reason": f"{type(fault).__name__}: {fault}",
        }
        entry = records.record(
            problem, trial, fields, records.read_usage(Path(os.devnull)), seconds=None, timed_out=False
        )
    if sandbox.STOPPING.is_set():
        # Whatever went wrong may be only that.
        raise sandbox.Stopped
    records.append(config["run"], entry)
    print(records.describe(entry), flush=True)
    return entry


def prove(problem, trial, config, solution, logs):
    """Start the prover in a fresh workspace and keep what it leaves.

    Returns what was measured of it, and why this was no attempt if it was none.
    """
    run, environment = config["run"], config["environment"]
    workspaces = records.trial_directory(run, "workspaces", problem["id"], trial)
    name = uuid.uuid4().hex[:8]
    # A short path: that of a socket is at most some hundred characters long.
    temporary = run / "tmp" / name
    for directory in (solution, logs, workspaces):
        shutil.rmtree(directory, ignore_errors=True)
    logs.mkdir(parents=True)
    # Under a name of its own: a prover that outlived an earlier start does not write here.
    workspace = workspaces / name
    build.write_workspace(workspace, environment, problem)
    # Before the clock starts: to build the statement is not the prover's work.
    build.prepare(workspace, problem)
    temporary.mkdir(parents=True)
    writable = [*config["writable"], workspace, temporary]
    try:
        measured, fault = run_prover(
            config["argv"], workspace, logs / "prover.log", temporary=temporary,
            problem=problem, trial=trial, time_limit=config["time_limit"],
            access=(
                prover_access(run, environment, config["readable"], writable, logs)
                if config["prover_sandboxed"] else None
            ),
            network=config["network"] != "none",
        )
    finally:
        shutil.rmtree(temporary, ignore_errors=True)
    if not fault and measured["prover"]["exit_status"] == NO_ATTEMPT:
        fault = f"the prover says that it could not work, by exit status {NO_ATTEMPT}"
    elif not fault:
        collect(workspace, solution, logs)
        records.keep_measured(logs, problem, measured)
    if not config["keep_workspaces"]:
        shutil.rmtree(workspaces, ignore_errors=True)
    return measured, fault


def remove_empty(directory):
    """Remove what is left of a directory once all that it held is gone.

    Only when no trial is at work: another one might be about to use it.
    """
    for path in sorted(directory.glob("**/"), key=lambda path: -len(path.parts)):
        try:
            path.rmdir()
        except OSError:
            pass


def attempt(problem, trial, config, judge=None):
    """Prove, collect and judge.  Returns the record of the trial.

    A prover that finished in an earlier start of this run is not started again: it would
    get a second attempt, and only where the first one left something to judge.
    """
    run = config["run"]
    solution = records.trial_directory(run, "solutions", problem["id"], trial)
    logs = records.trial_directory(run, "logs", problem["id"], trial)
    measured, fault = records.read_measured(logs, problem), None
    if measured is None:
        measured, fault = prove(problem, trial, config, solution, logs)
    if fault:
        fields = {"outcome": records.ERROR, "stage": "prover", "reason": fault}
        measured = {"seconds": None, "timed_out": False, "prover": None}
    elif records.untouched(solution, problem):
        stage = "timeout" if measured["timed_out"] else "no_submission"
        fields = {"outcome": records.UNSOLVED, "stage": stage, "reason": None}
    else:
        with JUDGING:
            fields, verdict = records.judged(
                problem, solution, config["environment"], run,
                sandboxed=config["sandboxed"], timeout=config["judge_timeout"], judge=judge,
            )
        records.write_json(logs / "verdict.json", verdict)
    return records.record(problem, trial, fields, records.read_usage(logs / "usage.json"), **measured)


def pick(info, path):
    for key in path:
        info = (info or {}).get(key)
    return info


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("--prover", required=True, help="the command that proves one problem")
    cli.add_argument(
        "--environment", type=Path, default=settings.BUILD / "environment",
        help="the environment written by build.py (default: local/build/environment)",
    )
    cli.add_argument(
        "--output", type=Path,
        help="the directory of the run (default: a new one under local/runs, named by the time)",
    )
    selection.add_arguments(cli)
    records.add_declarations(cli)
    cli.add_argument(
        "--time-limit", type=records.positive(int), default=records.STANDARD_TIME_LIMIT,
        help=f"seconds a prover gets for one problem (standard: {records.STANDARD_TIME_LIMIT})",
    )
    cli.add_argument(
        "--trials", type=records.positive(int), default=1, help="how often each problem is tried"
    )
    cli.add_argument(
        "--jobs", type=records.positive(int), default=1, help="how many provers run at once"
    )
    cli.add_argument(
        "--judge-timeout", type=records.positive(float), default=judging.STEP_TIMEOUT,
        help="seconds a solution may take to compile, to export and to verify, each "
        f"(default: {judging.STEP_TIMEOUT})",
    )
    cli.add_argument(
        "--readable", type=Path, nargs="+", action="extend", default=[], metavar="PATH",
        help="a directory or file that the prover may read besides its workspace, mathlib, Lean, "
        "the system and the files that its command names, for instance where its harness is installed",
    )
    cli.add_argument(
        "--writable", type=Path, nargs="+", action="extend", default=[], metavar="PATH",
        help="a directory or file that the prover may write to besides its workspace, for "
        "instance where its harness keeps its state. What it leaves there stays for later trials",
    )
    cli.add_argument(
        "--no-prover-sandbox", action="store_true",
        help="start the prover without hiding the reference proofs from it, for a harness that "
        "cannot run in the sandbox: that it reads none is then your word",
    )
    cli.add_argument(
        "--no-sandbox", action="store_true",
        help="have the judge compile solutions without a sandbox: only for a prover you trust",
    )
    cli.add_argument("--keep-workspaces", action="store_true", help="keep each prover's workspace")
    options = cli.parse_args([*settings.arguments(), *sys.argv[1:]])
    settings.need_project()
    environment = options.environment.resolve()
    run = (options.output or settings.RUNS / time.strftime("%Y-%m-%d-%H%M%S")).resolve()
    listing = records.load_listing(environment)
    try:
        chosen = selection.criteria(options)
        problems = selection.select(listing["problems"], chosen)
    except ValueError as fault:
        cli.error(str(fault))
    if not problems:
        cli.error("no problem is chosen")
    argv = prover_command(options.prover)
    # Not resolved: the prover may know what it reads by a link.
    readable = sorted({Path(os.path.abspath(path.expanduser())) for path in options.readable})
    writable = sorted({Path(os.path.realpath(path.expanduser())) for path in options.writable})
    given = (("--readable", readable), ("--writable", writable))
    if options.no_prover_sandbox:
        if options.network == "none":
            cli.error("--network none is enforced by the sandbox of the prover: it needs one")
        for option, paths in given:
            if paths:
                cli.error(f"{option} opens a path in the sandbox of the prover, and there is none")
    else:
        if not sandbox.works():
            cli.error(f"the prover runs in a sandbox that hides the reference proofs. {sandbox.fault()}")
        for option, paths in given:
            absent = [path for path in paths if not path.exists()]
            if absent:
                cli.error(f"{option}: there is no {', '.join(map(str, absent))}")
        try:
            hidden = secret(command_files(argv), run)
            shut = secret(readable, run)
        except ValueError as fault:
            cli.error(str(fault))
        for path, other in shut.items():
            cli.error(f"--readable: {path} lies in {other}, which is hidden from a prover")
        for path, other in opened(writable, run, environment).items():
            where = "is" if path == other else "holds" if path in other.parents else "lies in"
            cli.error(f"--writable: {path} {where} {other}, which a prover must not change")
        if hidden:
            cli.error(
                f"the prover would not see {', '.join(map(str, hidden))}: the project, the problems "
                "and the runs are hidden from it. Keep the prover outside them"
            )
    if not options.no_sandbox and not sandbox.works():
        cli.error(
            f"the judge compiles solutions in a sandbox. {sandbox.fault()}. "
            "--no-sandbox compiles without one"
        )
    info = {
        "schema_version": records.SCHEMA_VERSION,
        **records.origin(listing),
        "selection": {**chosen, "problems": [problem["id"] for problem in problems]},
        "limits": {
            "time_limit_seconds": options.time_limit,
            "standard_time_limit": options.time_limit == records.STANDARD_TIME_LIMIT,
            "trials": options.trials,
            # A solution that is slower than this is rejected.
            "judge_timeout_seconds": options.judge_timeout,
        },
        # Provers that run at once share the machine, and so the time limit.
        "jobs": options.jobs,
        "prover": {"command": shlex.join(argv), **records.declarations(options)},
        "network": options.network,
        # `none` is enforced by the sandbox; `model-api` is the word of whoever runs this.
        "network_enforced": options.network == "none",
        # Whether the reference proofs were hidden from the prover, or that is a word too.
        "prover_sandboxed": not options.no_prover_sandbox,
        # What it could read besides its problem, mathlib, Lean, the system and its command.
        "prover_readable": [str(path) for path in readable],
        # What it could write to besides its own workspace, and so find again in a later trial.
        "prover_writable": [str(path) for path in writable],
        "judge_sandboxed": not options.no_sandbox,
        "seconds_measured": True,
        "machine": records.machine(),
        "started_at": records.now(),
        "finished_at": None,
    }
    earlier, before = run / "run.json", records.read_info(run)
    if before:
        differing = [".".join(path) for path in SAME if pick(before, path) != pick(info, path)]
        differing += [
            f"the statement of {name}"
            for name in records.changed(run, listing, info["selection"]["problems"])
        ]
        if differing:
            raise SystemExit(
                f"{run} holds a run that differs in {', '.join(differing)}: "
                "continue it with the same arguments or choose another directory"
            )
        info["started_at"] = before["started_at"]
    sandbox.end_with_this_script()
    print(f"run:    {run}", flush=True)
    print(f"prover: {info['prover']['command']}", flush=True)
    print("building what is missing and judging an untouched problem, which takes minutes the first time", flush=True)
    try:
        judging.preflight(
            environment, problems, sandboxed=not options.no_sandbox, timeout=options.judge_timeout
        )
    except judging.Unjudged as fault:
        raise SystemExit(f"no prover was started, because its solutions could not be judged: {fault}") from None
    done = {key for key, entry in records.latest(records.load(run)).items() if entry["outcome"] in score.COUNTED}
    chosen_ids = {problem["id"]: problem for problem in problems}
    planned = records.planned(chosen_ids, options.trials)
    todo = [(chosen_ids[name], trial) for name, trial in planned if (name, trial) not in done]
    if before and before["finished_at"] and not todo:
        # It is over: starting it again adds nothing to it.
        info = before
    records.write_json(earlier, info)
    records.write_json(run / "problems.json", listing)
    print(f"{len(problems)} problems, {options.trials} trials each, {len(todo)} trials to run", flush=True)
    config = {
        "run": run,
        "environment": environment,
        "argv": argv,
        "readable": [*command_files(argv), *readable],
        "writable": writable,
        "time_limit": options.time_limit,
        "sandboxed": not options.no_sandbox,
        "judge_timeout": options.judge_timeout,
        "prover_sandboxed": not options.no_prover_sandbox,
        "network": options.network,
        "keep_workspaces": options.keep_workspaces,
    }
    pool = ThreadPoolExecutor(max_workers=options.jobs)
    try:
        for finished in [pool.submit(run_trial, problem, trial, config) for problem, trial in todo]:
            finished.result()
    except BaseException:
        # Ctrl-C, for instance.  No other trial starts, and those at work end without a record.
        print("stopping", file=sys.stderr, flush=True)
        sandbox.stop()
        pool.shutdown(cancel_futures=True)
        remove_empty(run / "tmp")
        print(f"stopped: the same arguments with --output {run} continue this run", file=sys.stderr, flush=True)
        raise
    pool.shutdown()
    for emptied in ("workspaces", "tmp"):
        remove_empty(run / emptied)
    if todo or not info["finished_at"]:
        info["finished_at"] = records.now()
        records.write_json(earlier, info)
    summary = score.summarize(records.load(run), chosen_ids, planned)
    records.write_json(run / "summary.json", summary)
    print(score.report(summary, info, len(listing["problems"])))
    # A script that starts runs learns from this that some trials are still to be made.
    sys.exit(1 if summary["unfinished"] else 0)


if __name__ == "__main__":
    main()

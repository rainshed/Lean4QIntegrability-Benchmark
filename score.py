"""Summarize a run of the benchmark, judge solutions made elsewhere, or check a run again (Python 3.11+).

    score.py RUN                          print the totals of RUN and write RUN/summary.json
    score.py RUN --judge ...              judge the solutions under RUN/solutions that have no record yet
    score.py RUN --rejudge ...            judge every solution of RUN again and compare with its records

A problem counts 1 if the verifier accepted its solution and 0 otherwise.  Time
and tokens are reported beside the share of solved problems, never folded into it.
A trial that failed for a reason outside the prover, `error`, counts neither way.
Checking a run again confirms it only if every recorded result was checked.
The share is of all the trials that run.json plans, so it is given only when each
of them is solved or unsolved: a part of a run is no score.
"""

import argparse
import json
import statistics
import sys
from datetime import date
from pathlib import Path

import judge as judging
import records
import sandbox
import selection
import settings

COUNTED = (records.SOLVED, records.UNSOLVED)


def total_tokens(entry):
    """Input, output and both cache counts of a record, or None if it reports no input or no output.

    Reasoning tokens are a part of the output and are not added again.
    """
    tokens = entry["tokens"]
    if tokens["input"] is None or tokens["output"] is None:
        return None
    return sum(tokens[field] or 0 for field in ("input", "output", "cache_read", "cache_write"))


def median(values):
    return statistics.median(values) if values else None


def tally(entries, problems, name):
    """{a name of problems: their trials and the solved ones}, for the problems that have such a name."""
    found = {}
    for entry in entries:
        named = name(problems[entry["id"]])
        if named:
            of_name = found.setdefault(named, {"trials": 0, "solved": 0})
            of_name["trials"] += 1
            of_name["solved"] += entry["outcome"] == records.SOLVED
    return dict(sorted(found.items()))


def summarize(entries, problems, planned, since=None):
    """The totals of a run.

    `entries` are its records, `problems` {id: problem} and `planned` its trials
    [(id, trial)].  Only planned trials count.  With `since`, only the problems first
    verified on or after that day count: a model may have seen the reference proof of
    an older one.
    """
    dated = lambda name: (problems.get(name, {}).get("first_verified") or "") >= (since or "")
    planned = {(name, trial) for name, trial in planned if dated(name)}
    kept = [entry for key, entry in records.latest(entries).items() if key in planned]
    counted = [entry for entry in kept if entry["outcome"] in COUNTED]
    solved = [entry for entry in counted if entry["outcome"] == records.SOLVED]
    trials = sorted({entry["trial"] for entry in counted})
    rates = []
    for trial in trials:
        of_trial = [entry for entry in counted if entry["trial"] == trial]
        rates.append(sum(entry["outcome"] == records.SOLVED for entry in of_trial) / len(of_trial))
    # A share of some of the trials would depend on which they are: the short problems
    # run first, and whoever hands in solutions made elsewhere chooses which.
    complete = bool(planned) and len(counted) == len(planned)
    judged = [entry["phases"]["judge"] for entry in counted if entry["phases"]["judge"]]
    reporting = [entry for entry in counted if total_tokens(entry) is not None]
    times = [entry["seconds"] for entry in counted if entry["seconds"] is not None]
    costs = [entry["cost_usd"] for entry in counted if entry["cost_usd"] is not None]
    return {
        "schema_version": records.SCHEMA_VERSION,
        "since": since,
        "planned": len(planned),
        # The planned trials that are neither solved nor unsolved, errors included.
        "unfinished": len(planned) - len(counted),
        "problems": len({entry["id"] for entry in counted}),
        "trials_per_problem": len(trials),
        "trials": len(counted),
        "solved": len(solved),
        # The mean over trials of the share solved in each: one attempt per problem.
        # None as long as a planned trial is unfinished.
        "solved_share": statistics.fmean(rates) if complete else None,
        "solved_share_sem": (
            statistics.stdev(rates) / len(rates) ** 0.5 if complete and len(rates) > 1 else None
        ),
        # Solved in at least one trial.  Not a score: it grows with the number of trials.
        "solved_in_any_trial": len({entry["id"] for entry in solved}),
        "errors": sum(entry["outcome"] == records.ERROR for entry in kept),
        # Earlier records of these trials that a later one replaced.  run.py replaces an error only.
        "replaced": sum((entry["id"], entry["trial"]) in planned for entry in entries) - len(kept),
        "timed_out": sum(bool(entry["timed_out"]) for entry in counted),
        # Unsolved trials whose prover left nothing and exited with an error: it may never have worked.
        "provers_failed": sum(records.prover_failed(entry) for entry in counted),
        "seconds": {
            # Of the trials whose time is known.
            "total": sum(times) if times else None,
            "median_solved": median([e["seconds"] for e in solved if e["seconds"] is not None]),
            "trials_without": len(counted) - len(times),
            "self_reported": any("seconds" in entry["self_reported"] for entry in counted),
        },
        "tokens": {
            # Of the trials that reported tokens: a lower bound when some did not.
            "total": sum(total_tokens(entry) for entry in reporting) if reporting else None,
            "median_solved": median(
                [total_tokens(e) for e in solved if total_tokens(e) is not None]
            ),
            "trials_without": len(counted) - len(reporting),
            "self_reported": True,
        },
        "cost_usd": {"total": sum(costs) if costs else None, "trials_without": len(counted) - len(costs)},
        # The commits of the scripts and of the verifier that decided.
        "judge_commits": {
            name: sorted({phase[name] for phase in judged if phase.get(name)}) for name in ("benchmark", "project")
        },
        "by_type": tally(counted, problems, selection.kind_of),
        # Of the problems that are about one model or one criterion.
        "by_model": tally(counted, problems, lambda problem: problem.get("model")),
        "by_criterion": tally(counted, problems, lambda problem: problem.get("criterion")),
        # Whether the generator can compose a proof from other verified propositions.  None of
        # them is given.  Without such a route a problem may still have an argument in common
        # with another.
        "by_origin": tally(
            counted, problems,
            lambda problem: "a route from others is known" if problem.get("implied_by") else "no route is known",
        ),
    }


def count(number, noun):
    return f"{number:,} {noun}" + ("" if number == 1 else "s")


def show(value, unit=""):
    if value is None:
        return "unknown"
    if isinstance(value, float):
        return f"{value:,.1f}{unit}"
    return f"{value:,}{unit}"


def report(summary, run_info=None, listed=None):
    """The totals in words.  `listed` is how many problems the benchmark has."""
    lines = []
    if run_info:
        limits = run_info["limits"]
        if limits["time_limit_seconds"] is None:
            time_limit = "not recorded: the solutions were made elsewhere"
        else:
            time_limit = f"{limits['time_limit_seconds']} s per problem" + (
                "" if limits["standard_time_limit"] else " (not the standard limit)"
            )
        prover = run_info["prover"]
        for name in ("benchmark", "project"):
            commit, later = run_info[name]["commit"], summary["judge_commits"][name]
            changed = run_info[name]["dirty"] or run_info["judge"][name]["dirty"]
            lines.append(f"{name:10} {commit}" + (" with uncommitted changes" if changed else ""))
            if later not in ([], [commit]):
                lines.append(f"           judged at {', '.join(later)}")
        if listed is not None:
            lines.append(f"problems   {selection.describe(run_info['selection'], listed)}")
        lines += [
            f"prover     {prover.get('harness') or prover.get('command') or 'not stated'}"
            + f", model {prover.get('model') or 'not stated'}",
            f"network    {run_info['network']}"
            + (", enforced" if run_info.get("network_enforced") else ", declared"),
            "proofs     "
            + ("hidden from the prover" if run_info.get("prover_sandboxed") else "not hidden from the prover: declared"),
            f"limit      {time_limit}",
        ]
    if summary["since"]:
        lines.append(f"only problems first verified on or after {summary['since']}")
    share = summary["solved_share"]
    solved = f"solved     {summary['solved']} of {count(summary['trials'], 'trial')}"
    if share is not None:
        solved += f", {100 * share:.1f}%"
    if summary["solved_share_sem"] is not None:
        solved += f" ± {100 * summary['solved_share_sem']:.1f} (standard error over {summary['trials_per_problem']} trials)"
    lines.append(solved)
    if summary["unfinished"]:
        lines.append(
            f"INCOMPLETE {summary['unfinished']} of {count(summary['planned'], 'planned trial')} "
            "without a result: this is no score"
        )
    if summary["trials_per_problem"] > 1:
        lines.append(
            f"           {summary['solved_in_any_trial']} of {summary['problems']} problems "
            "solved in at least one trial (not a score)"
        )
    if summary["errors"]:
        lines.append(
            f"errors     {count(summary['errors'], 'trial')} ended without a result, not counted"
        )
    if summary["replaced"]:
        lines.append(
            f"again      {count(summary['replaced'], 'earlier record')} of these trials replaced by a later one"
        )
    if summary["provers_failed"]:
        lines.append(
            f"WARNING    in {count(summary['provers_failed'], 'trial')} the prover left no solution and "
            "exited with an error, so it may never have worked: see logs/<id>/<trial>/prover.log"
        )
    seconds, tokens, cost = summary["seconds"], summary["tokens"], summary["cost_usd"]
    lines.append(
        f"time       {show(seconds['total'], ' s')} in all, median {show(seconds['median_solved'], ' s')} "
        f"on solved problems, {summary['timed_out']} timed out"
        + (
            f" (self-reported; {count(seconds['trials_without'], 'trial')} reported none)"
            if seconds["self_reported"] else ""
        )
    )
    lines.append(
        f"tokens     {show(tokens['total'])} in all, median {show(tokens['median_solved'])} "
        f"on solved problems (self-reported; {count(tokens['trials_without'], 'trial')} reported none)"
    )
    if cost["total"] is not None:
        lines.append(
            f"cost       ${cost['total']:,.2f} "
            f"(self-reported; {count(cost['trials_without'], 'trial')} reported none)"
        )
    for what in ("type", "model", "criterion", "origin"):
        for name, of_name in summary[f"by_{what}"].items():
            lines.append(f"  {what:10} {name:34} {of_name['solved']} of {of_name['trials']}")
    return "\n".join(lines)


def result(problem, directory, environment, run, **how):
    """The fields of a record of this solution, and the verdict if there was anything to judge."""
    if records.untouched(directory, problem):
        return {"outcome": records.UNSOLVED, "stage": "no_submission", "reason": None}, None
    return records.judged(problem, directory, environment, run, **how)


def judge_missing(run, problems, planned, environment, *, sandboxed, timeout):
    """Judge the solutions under `run/solutions` that have no counted record yet.

    For solutions made elsewhere.  Their time comes from usage.json like their
    tokens, and the record says so.  A solution to a trial that the run did not plan
    is not judged: it would let the best of several attempts be handed in.
    """
    done = {key for key, entry in records.latest(records.load(run)).items() if entry["outcome"] in COUNTED}
    planned = set(planned)
    for directory in sorted((run / "solutions").glob("*/*")):
        problem_id, trial = directory.parent.name, directory.name
        # `01` is no other name of trial 1.
        numbered = trial.isdecimal() and trial == str(int(trial))
        if directory.is_dir() and numbered and (problem_id, int(trial)) in done:
            continue
        if not directory.is_dir() or not numbered or (problem_id, int(trial)) not in planned:
            print(f"{problem_id}/{trial}: not a trial that this run plans, skipped", file=sys.stderr)
            continue
        problem = problems[problem_id]
        logs = records.trial_directory(run, "logs", problem_id, trial)
        fields, verdict = result(problem, directory, environment, run, sandboxed=sandboxed, timeout=timeout)
        if verdict is not None:
            records.write_json(logs / "verdict.json", verdict)
        usage = records.read_usage(logs / "usage.json")
        # A run of run.py that was stopped while it judged holds what it measured.
        measured = records.read_measured(logs, problem)
        if measured is None:
            measured = {"seconds": usage["seconds"], "timed_out": False, "measured": False}
        elif verdict is None and measured["timed_out"]:
            fields["stage"] = "timeout"
        entry = records.record(problem, int(trial), fields, usage, **measured)
        records.append(run, entry)
        print(records.describe(entry), flush=True)


def rejudge(run, problems, planned, environment, *, sandboxed, timeout):
    """Judge every recorded result again.

    Returns how many there are, and {trial: why it is not confirmed} of those that are not.
    """
    planned = set(planned)
    recorded = {
        key: entry for key, entry in records.latest(records.load(run)).items()
        if key in planned and entry["outcome"] in COUNTED
    }
    unconfirmed = {}
    for (problem_id, trial), entry in sorted(recorded.items()):
        problem, why = problems.get(problem_id), []
        directory = records.trial_directory(run, "solutions", problem_id, trial)
        if problem is None:
            why.append("the environment lacks the problem")
        elif problem["statement_sha256"] != entry["statement_sha256"]:
            why.append("the environment states the problem in another version")
        elif not directory.is_dir():
            why.append("the solution is missing")
        else:
            fields, _ = result(problem, directory, environment, run, sandboxed=sandboxed, timeout=timeout)
            if fields["outcome"] != entry["outcome"]:
                why.append(f"now {fields['outcome']}" + (f": {fields['reason']}" if fields["reason"] else ""))
            if fields.get("solution_sha256") != entry["solution_sha256"]:
                why.append("the solution is not the one that was judged")
        print(f"{problem_id} trial {trial}: recorded {entry['outcome']}, " + ("; ".join(why) or "confirmed"), flush=True)
        if why:
            unconfirmed[problem_id, trial] = "; ".join(why)
    return len(recorded), unconfirmed


def day(text):
    """A day as it is written in problems.json: the days are compared as text."""
    return date.fromisoformat(text).isoformat()


def contradictions(options, run_info, listing, run):
    """What the options of a later --judge say otherwise than run.json, which stays as it is."""
    limits, prover = run_info["limits"], run_info["prover"]
    said = {
        "network": (options.network, run_info["network"]),
        "trials": (options.trials, limits["trials"]),
        "timeout": (options.timeout, limits["judge_timeout_seconds"]),
        **{
            name.replace("_", "-"): (value, prover[name])
            for name, value in records.declarations(options).items()
        },
    }
    differing = [f"--{name}" for name, (now, before) in said.items() if now is not None and now != before]
    if options.no_sandbox == run_info["judge_sandboxed"]:
        differing.append("--no-sandbox" if options.no_sandbox else "--no-sandbox, which was given and has to be again")
    chosen = selection.criteria(options)
    names = run_info["selection"]["problems"]
    if chosen != selection.NONE_CHOSEN:
        tried = [problem["id"] for problem in selection.select(listing["problems"], chosen)]
        if set(tried) != set(names):
            differing.append("the chosen problems")
    for name in ("benchmark", "project"):
        if listing[name]["commit"] != run_info[name]["commit"]:
            differing.append(f"the commit of the {name}, which must be {run_info[name]['commit']}")
    return differing + [f"the statement of {name}" for name in records.changed(run, listing, names)]


def planned_trials(run_info):
    return records.planned(run_info["selection"]["problems"], run_info["limits"]["trials"])


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("run", type=Path, help="the directory of a run")
    cli.add_argument("--since", metavar="YYYY-MM-DD", type=day, help="count only problems first verified from this day on")
    does = cli.add_mutually_exclusive_group()
    does.add_argument("--judge", action="store_true", help="judge the solutions that have no record yet")
    does.add_argument("--rejudge", action="store_true", help="judge every solution again and compare")
    cli.add_argument(
        "--environment", type=Path,
        help="the environment written by build.py (default: local/build/environment)",
    )
    cli.add_argument("--no-sandbox", action="store_true", help="compile without a sandbox: only for solutions you trust")
    cli.add_argument(
        "--timeout", type=records.positive(float),
        help="seconds a solution may take to compile, to export and to verify, each "
        f"(default: what run.json says, or {judging.STEP_TIMEOUT})",
    )
    elsewhere = cli.add_argument_group(
        "solutions made elsewhere",
        "What the first --judge of a directory without run.json records: the problems that were "
        "tried, all of them unless some are chosen, how often, and by what. A later one may repeat "
        "it and not change it.",
    )
    selection.add_arguments(elsewhere)
    elsewhere.add_argument("--trials", type=records.positive(int), help="how often each problem was tried (default: 1)")
    records.add_declarations(elsewhere, required=False)
    options = cli.parse_args()
    # An option that would be ignored is an error: whoever gives it expects that it counts.
    said = {
        name for name, value in vars(options).items()
        if name not in ("run", "since", "judge", "rejudge") and value not in (None, False)
    }
    ignored = said - (
        said if options.judge else {"environment", "no_sandbox", "timeout"} if options.rejudge else set()
    )
    if ignored:
        names = ", ".join(sorted(f"--{name.replace('_', '-')}" for name in ignored))
        cli.error(f"{names} does nothing here: it belongs to --judge" + ("" if options.rejudge else " or --rejudge"))
    sandbox.end_with_this_script()
    run = options.run.resolve()
    if not run.is_dir():
        cli.error(f"there is no directory {run}")
    info_path = run / "run.json"
    run_info = records.read_info(run)
    if options.judge or options.rejudge:
        settings.need_project()
        environment = (options.environment or settings.BUILD / "environment").resolve()
        listing = records.load_listing(environment)
        problems = {problem["id"]: problem for problem in listing["problems"]}
        recorded = run_info["limits"]["judge_timeout_seconds"] if run_info else None
        how = {
            "sandboxed": not options.no_sandbox,
            "timeout": options.timeout or recorded or judging.STEP_TIMEOUT,
        }
        if how["sandboxed"] and not sandbox.works():
            cli.error(
                f"solutions are compiled in a sandbox. {sandbox.fault()}. "
                "--no-sandbox compiles without one; use it only for solutions you trust"
            )

        def prepare(names):
            try:
                known = [problems[name] for name in names if name in problems]
                if not known:
                    raise SystemExit(f"nothing was judged: {environment} has none of the problems of this run")
                judging.preflight(environment, known, **how)
            except judging.Unjudged as fault:
                raise SystemExit(f"nothing was judged: {fault}") from None

        if options.rejudge:
            if run_info is None:
                raise SystemExit(f"{run} holds no run.json: it is not a run, or none that was judged")
            prepare(run_info["selection"]["problems"])
            total, unconfirmed = rejudge(run, problems, planned_trials(run_info), environment, **how)
            print(f"{total - len(unconfirmed)} of {count(total, 'recorded result')} confirmed")
            left = len(planned_trials(run_info)) - total
            if left:
                print(f"{count(left, 'planned trial')} without a result to check")
            sys.exit(0 if total and not unconfirmed else 1)
        if run_info is None:
            if not options.network:
                cli.error(
                    "these solutions have no run.json: say with --network how their prover "
                    "was kept off the network, and name it with --model and --harness"
                )
            try:
                chosen = selection.criteria(options)
                tried = selection.select(listing["problems"], chosen)
            except ValueError as fault:
                cli.error(str(fault))
            # What this script can say of a run it did not make.  The problems tried, the
            # time limit and the times are the word of whoever made the solutions.
            run_info = {
                "schema_version": records.SCHEMA_VERSION,
                **records.origin(listing),
                "selection": {**chosen, "problems": [problem["id"] for problem in tried]},
                "limits": {
                    "time_limit_seconds": None,
                    "standard_time_limit": None,
                    "trials": options.trials or 1,
                    "judge_timeout_seconds": how["timeout"],
                },
                "jobs": None,
                "prover": {"command": None, **records.declarations(options)},
                "network": options.network,
                "network_enforced": False,
                "prover_sandboxed": False,
                "prover_readable": None,
                "prover_writable": None,
                "judge_sandboxed": not options.no_sandbox,
                "seconds_measured": False,
                "machine": None,
                "started_at": None,
                "finished_at": None,
            }
            prepare(run_info["selection"]["problems"])
            records.write_json(info_path, run_info)
            records.write_json(run / "problems.json", listing)
        else:
            try:
                differing = contradictions(options, run_info, listing, run)
            except ValueError as fault:
                cli.error(str(fault))
            if differing:
                raise SystemExit(
                    f"nothing was judged: {run / 'run.json'} says otherwise of {', '.join(differing)}. "
                    "Say the same as it does, or judge in another directory"
                )
            prepare(run_info["selection"]["problems"])
        judge_missing(run, problems, planned_trials(run_info), environment, **how)
    listing_path = run / "problems.json"
    if not listing_path.exists() or run_info is None:
        raise SystemExit(f"{run} holds no problems.json or no run.json: it is not a run of run.py or of score.py --judge")
    listing = json.loads(listing_path.read_text())
    problems = {problem["id"]: problem for problem in listing["problems"]}
    summary = summarize(records.load(run), problems, planned_trials(run_info), since=options.since)
    if options.since is None:
        records.write_json(run / "summary.json", summary)
    print(report(summary, run_info, len(problems)))


if __name__ == "__main__":
    main()

"""Judge one solution to a benchmark problem (Python 3.11+).

A solution is a file `Submission.lean` that proves `submission`, with any modules
of its own under `Submission/`.  The judge writes a workspace of its own from the
environment that build.py wrote, the same that a prover of the problem gets.
It puts only those files into it, and builds and exports them there, in a sandbox
without network access that can write nowhere else and reads only Lean, mathlib and the
system.  What the judge needs from the workspace for itself it reads before the solution
is in it, and what it writes itself it keeps where the solution reaches nothing.  The
export then goes to
verifier/check.py of the project, which compares it with the proposition it generates
itself, checks its axioms and replays it in the kernel.
The verdict is the verifier's: this script decides nothing about what counts as
proved.

Exit status: 0 verified, 1 rejected, 2 the solution could not be judged.
"""

import argparse
import json
import os
import shutil
import site
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path

import build
import sandbox
import settings
import sources
from settings import PROJECT

SOLUTION = build.SOLUTION
# How much of a tool's output a verdict keeps, and how much of it is read.
TAIL = 4000
READ_LIMIT = 1 << 20
# The seconds that each step on a solution gets unless the caller says otherwise: to
# compile it, to export it and to verify it.  No reference proof needed 1000 for all of
# them together.
STEP_TIMEOUT = 1800
# The name under which verifier/check.py keeps the export it was given.  A command of
# the verifier that failed on this file refused the solution.  Any other failure is one
# of the project, for instance of a generated file that is out of date.
SUBMITTED = "submitted.ndjson"
# What Python says of a command that got this signal.  The kernel sends it when memory is short.
KILLED = "died with <Signals.SIGKILL"


class Unjudged(Exception):
    """The judge could not do its work: the fault is in its setup, not in the solution."""


def tail(text):
    return text[-TAIL:].strip()


def output(path):
    """What a tool wrote, whatever its encoding, without the beginning of a very long output."""
    with path.open("rb") as stream:
        stream.seek(max(0, path.stat().st_size - READ_LIMIT))
        return stream.read().decode(errors="replace")


def refused(text):
    """Whether verifier/check.py failed on the solution, and not on the project.

    A command that the system killed, for lack of memory, has refused nothing.
    """
    failed = [line for line in text.splitlines() if "CalledProcessError: Command " in line]
    return bool(failed) and SUBMITTED in failed[-1] and KILLED not in failed[-1]


def reason(text):
    """The line in which a tool says what it refused, if it wrote one."""
    if "Constant submission not found" in text:
        return (
            "the solution has no public theorem `submission`: in a file that begins with "
            "`module` it must say `public theorem submission`"
        )
    for mark in ("uncaught exception: ", "error: "):
        for line in text.splitlines():
            if mark in line:
                return line.split(mark, 1)[1].strip()
    if refused(text) and "leanchecker" in text:
        return "leanchecker does not accept the proof"
    return None


def load_listing(environment):
    """The list of an environment.  Raises Unjudged if this is none."""
    listing = environment / "problems.json"
    if not listing.exists():
        raise Unjudged(f"{environment} holds no problems.json: build it with build.py")
    if not (environment / "lakefile.toml").exists():
        # build.py writes the list beside the environment too.
        raise Unjudged(f"{environment} is not an environment: take {environment / 'environment'}")
    return json.loads(listing.read_text())


def problem_of(environment, target):
    for problem in load_listing(environment)["problems"]:
        if problem["id"] == target:
            return problem
    raise Unjudged(f"{target} is not a problem of {environment}")


def check_environment(environment, problem):
    """The environment must state the problem as this checkout of the project has verified it.

    The verifier would reject a proof of a changed statement anyway.  This says why
    before the solution is compiled.
    """
    receipt = build.receipt_of(problem["id"], PROJECT)
    if not receipt or receipt["challenge_sha256"] != problem["statement_sha256"]:
        raise Unjudged(
            f"the statement of {problem['id']} in {environment} is not the one verified in "
            f"{PROJECT}: rebuild the environment with build.py"
        )


def ready(environment, problems):
    """Raise Unjudged unless the environment and the project are built for these problems."""
    for problem in problems:
        check_environment(environment, problem)
    # They may share their packages, and Lake would check out there what either asks for.
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (environment / name).read_bytes() != (PROJECT / name).read_bytes():
            raise Unjudged(
                f"{name} of {environment} is not that of {PROJECT}: rebuild the environment with build.py"
            )
    modules = sorted({problem["module"] for problem in problems})
    # In the environment, what all problems share.
    for where, what in ((environment, []), (PROJECT, modules)):
        why = sources.uncached(where)
        if why:
            raise Unjudged(why)
        built = subprocess.run(
            [sources.lake(), "build", *what], cwd=where, check=False,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if built.returncode:
            raise Unjudged(f"{where} does not build:\n{tail(built.stdout.decode(errors='replace'))}")


def preflight(environment, problems, *, sandboxed=True, timeout=STEP_TIMEOUT):
    """Raise Unjudged if solutions to these problems could not be judged now.

    For whoever starts provers: what is wrong is said before their time is spent.
    """
    ready(environment, problems)
    checked = subprocess.run(
        [sys.executable, str(PROJECT / "tasks/generate.py"), "--check"], cwd=PROJECT, check=False,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if checked.returncode:
        raise Unjudged(
            f"the verifier would refuse to work in {PROJECT}:\n{tail(checked.stdout.decode(errors='replace'))}"
        )
    rehearse(environment, problems[0], sandboxed=sandboxed, timeout=timeout)


def rehearse(environment, problem, **how):
    """Judge an untouched problem.  Raise Unjudged unless it is rejected for its `sorry`.

    Otherwise a machine on which nothing compiles would count every solution as wrong.
    """
    untouched = environment / build.PROBLEMS / problem["id"]
    verdict = judge(problem["id"], untouched, environment, **how)
    if "sorryAx" not in (verdict.get("reason") or ""):
        raise Unjudged(
            f"{problem['id']} with its `sorry` should be rejected for that, and here it is "
            f"{verdict['verdict']} by `{verdict.get('stage')}`:\n{verdict.get('detail')}"
        )


def solution_files(solution):
    """{path in the workspace: file}: `Submission.lean` and the Lean files under `Submission/`.

    A single Lean file is taken as `Submission.lean`.  Nothing else of a solution
    is read, and a symbolic link is not followed.
    """
    if solution.is_file():
        return {Path(f"{SOLUTION}.lean"): solution}
    files = {}
    main = solution / f"{SOLUTION}.lean"
    if main.is_file() and not main.is_symlink():
        files[Path(f"{SOLUTION}.lean")] = main
    modules = solution / SOLUTION
    if modules.is_dir() and not modules.is_symlink():
        for path in sorted(modules.rglob("*.lean")):
            inside = path.relative_to(solution)
            linked = any((solution / parent).is_symlink() for parent in inside.parents)
            if path.is_file() and not path.is_symlink() and not linked:
                files[inside] = path
    return files


def solution_digest(files):
    """One hash of a solution: of the names and the contents of its files."""
    lines = [f"{name} {build.digest(path.read_bytes())}" for name, path in sorted(files.items())]
    return build.digest("\n".join(lines).encode())


def programs():
    """The directories of the programs that judge: Lean with its tools, elan and this Python."""
    # Python loads what is installed for the user before any script.
    packages = Path(site.getusersitepackages())
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    # A toolchain that was linked into elan lies elsewhere.
    found = [
        home, *sorted((home / "toolchains").glob("*")), Path(sys.prefix), Path(sys.base_prefix), packages,
    ]
    lake = shutil.which("lake")
    if lake:
        # Of a Lean without elan only this, not all of the directory it was unpacked in.
        tools = Path(os.path.realpath(lake)).parent
        found += [tools, tools.parent / "lib/lean"]
    return found


def concealed(run=None):
    """{directory: HIDDEN} for what holds proofs or solutions: neither a prover nor a solution sees it.

    These are the checkouts of the project, which hold the reference proofs, the problems
    and the runs under `local/`, and the run that this is about.  They are hidden even
    inside a directory that is opened.
    """
    held = [*build.checkouts(PROJECT), settings.BUILD, settings.RUNS, *([run] if run else [])]
    return dict.fromkeys(held, sandbox.HIDDEN)


def access(environment, work, run=None):
    """What a solution may read and write while it is compiled and exported.

    It reads the system, Lean and the packages, and writes to `work` alone.  Nothing else
    is there for it.  Beside `work` the judge keeps its own files.  They are no secret,
    and what a command prints goes there: on macOS some programs refuse to print to a file
    that is hidden from them.
    """
    return {
        **dict.fromkeys(programs(), sandbox.READ),
        **concealed(run),
        build.packages(environment): sandbox.READ,
        work.parent: sandbox.READ,
        work: sandbox.WRITE,
    }


def judge(
    target, solution, environment, *, run=None, sandboxed=True, self_test=False, timeout=STEP_TIMEOUT
):
    """The verdict on a solution.

    `run` is the directory of the run that the solution belongs to.  The solution does
    not see it, and the judge works in it: the sandbox of a prover hides the run too, so
    no prover that is still at work reaches what is being judged.
    """
    problem = problem_of(environment, target)
    files = solution_files(solution)
    verdict = {
        "target": target,
        "statement_sha256": problem["statement_sha256"],
        "solution_sha256": solution_digest(files),
        "sandboxed": sandboxed,
    }

    def rejected(stage, detail):
        return {
            **verdict,
            "verdict": "rejected",
            "stage": stage,
            "reason": reason(detail),
            "detail": tail(detail),
        }

    if Path(f"{SOLUTION}.lean") not in files:
        return rejected("no_submission", f"the solution holds no {SOLUTION}.lean")
    if sandboxed and not sandbox.works():
        raise Unjudged(
            f"a solution is compiled in a sandbox. {sandbox.fault()}. --no-sandbox compiles "
            "without one; use it only for solutions you trust"
        )
    ready(environment, [problem])
    lake = sources.lake()
    with tempfile.TemporaryDirectory(
        prefix="qintegrability-judge-", dir=run, ignore_cleanup_errors=True
    ) as directory:
        # A solution writes to `work`, even a link where the judge would write next.  So
        # whatever the judge and the verifier write or go by is in `own`.
        work, own = (Path(os.path.realpath(directory)) / name for name in ("solution", "judge"))
        workspace = work / "workspace"
        try:
            build.write_workspace(workspace, environment, problem)
            # The configuration is the judge's own, whatever the environment has become.
            (workspace / "lakefile.toml").write_text(build.lakefile())
            # Compiling a solution runs its code, which may write anything into the workspace,
            # for instance another configuration of Lake or another library of that name.  So
            # what the judge asks the workspace is asked before the solution is in it, and
            # after that only commands in the sandbox run there or load anything from it.
            programs, names, search = build.prepare(workspace, problem)
        except ValueError as fault:
            raise Unjudged(str(fault)) from None
        (work / "tmp").mkdir()
        (own / "verifier").mkdir(parents=True)
        env = dict(os.environ, TMPDIR=str(work / "tmp"), LEAN_ABORT_ON_PANIC="1", **sandbox.ENVIRONMENT)
        # What runs on the solution runs with this: without network, writing only to `work`.
        try:
            allowed = access(environment, work, run) if sandboxed else None
        except ValueError as fault:
            raise Unjudged(str(fault)) from None
        for inside, path in files.items():
            (workspace / inside).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, workspace / inside)

        def step(stage, args, access=None, *, stdout=None, **options):
            """Run one step on the solution.  Returns its status and what it said.

            The status is 0 if the step passed, and None if its time was over.
            """
            log = own / f"{stage}.log"
            try:
                with log.open("wb") as said:
                    status = sandbox.run(
                        args, access, timeout=timeout, stdout=stdout or said, stderr=said, **options
                    )
            except sandbox.NotStarted as fault:
                raise Unjudged(f"{fault}:\n{tail(output(log))}") from None
            if status is None:
                return None, f"error: the solution was not through `{stage}` within {timeout} seconds"
            return status, output(log)

        status, said = step("compile", [lake, "build", SOLUTION], allowed, cwd=workspace, env=env)
        if status != 0:
            return rejected("compile", said)
        export = own / f"{SOLUTION}.ndjson"
        loading = dict(env, LEAN_PATH=search, PATH=f"{programs}{os.pathsep}{env.get('PATH', '')}")
        with export.open("wb") as stream:
            status, said = step(
                "export", [programs / "leanexport", SOLUTION, "--", *names], allowed,
                stdout=stream, cwd=work, env=loading,
            )
        if status != 0:
            return rejected("export", said)
        receipt = own / "receipt.json"
        # `ready` built the statement here, so that the time of this step is the solution's.
        check = [
            sys.executable, PROJECT / "verifier/check.py", target, "--skip-build",
            "--submission-export", export, "--receipt", receipt,
        ]
        if self_test:
            check.append("--self-test")
        status, said = step(
            "verify", check, cwd=PROJECT, env=dict(os.environ, TMPDIR=str(own / "verifier"))
        )
        if status == 0:
            return {**verdict, "verdict": "verified", "receipt": json.loads(receipt.read_text())}
        if status is None or refused(said):
            return rejected("verify", said)
        why = "was killed, most likely for lack of memory" if KILLED in said else "failed, and not on the solution"
        raise Unjudged(f"the verifier {why}:\n{tail(said)}")


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("target", help="the id of the problem")
    cli.add_argument(
        "solution", type=Path,
        help="a directory with Submission.lean and optionally Submission/, or one Lean file",
    )
    cli.add_argument(
        "--environment", type=Path, default=settings.BUILD / "environment",
        help="the environment written by build.py (default: local/build/environment)",
    )
    cli.add_argument(
        "--no-sandbox", action="store_true",
        help="compile the solution without a sandbox: only for a solution you trust",
    )
    cli.add_argument(
        "--self-test", action="store_true",
        help="also have the verifier reject a placeholder, an unreviewed axiom and a changed target",
    )
    cli.add_argument(
        "--timeout", type=float, default=STEP_TIMEOUT,
        help="seconds the solution may take to compile, to export and to verify, each "
        f"(default: {STEP_TIMEOUT})",
    )
    cli.add_argument("--output", type=Path, help="write the verdict as JSON")
    options = cli.parse_args()
    settings.need_project()
    if not options.solution.exists():
        cli.error(f"there is no {options.solution}")
    sandbox.end_with_this_script()
    try:
        verdict = judge(
            options.target,
            options.solution.resolve(),
            options.environment.resolve(),
            sandboxed=not options.no_sandbox,
            self_test=options.self_test,
            timeout=options.timeout,
        )
    except Unjudged as fault:
        print(fault, file=sys.stderr)
        sys.exit(2)
    except Exception:
        # Python exits with 1 on an exception, which here would say `rejected`.
        traceback.print_exc()
        sys.exit(2)
    report = json.dumps(verdict, indent=2) + "\n"
    if options.output:
        options.output.parent.mkdir(parents=True, exist_ok=True)
        options.output.write_text(report)
    print(report, end="")
    sys.exit(0 if verdict["verdict"] == "verified" else 1)


if __name__ == "__main__":
    main()

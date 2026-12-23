"""Build, run, judge and judge again with real Lean, on the shortest problem (Python 3.11+).

    python3 tests/end_to_end.py

It needs what build.py wrote to `local/build`, and takes some minutes.  The prover hands in
the reference proof, which is taken from the project now: no solution is stored here.  Three
false solutions have to be rejected.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))

import build  # noqa: E402
import judge  # noqa: E402
import selection  # noqa: E402
import settings  # noqa: E402
import sources  # noqa: E402
import tomllib  # noqa: E402

ENVIRONMENT = settings.BUILD / "environment"
# It copies the solution to the problem if there is one, and names the closed files that it
# can read.  A closed directory may be there: on Linux it holds the way to an opened one.
PROVER = """
import json, os, pathlib, shutil
def files(path, opened):
    if os.path.isfile(path):
        yield path
    for directory, below, names in os.walk(path):
        below[:] = [name for name in below if os.path.join(directory, name) not in opened]
        yield from (os.path.join(directory, name) for name in names)
def holds(path):
    try:
        with open(path, "rb") as file:
            return bool(file.read(1))
    except OSError:
        return False
here = pathlib.Path(__file__).resolve().parent
known = here / "solutions" / os.environ["BENCHMARK_PROBLEM"]
if known.is_dir():
    shutil.copytree(known, ".", dirs_exist_ok=True)
pathlib.Path("logs").mkdir()
probe = json.loads((here / "probe.json").read_text())
opened = {*probe["opened"], os.path.realpath("."), os.path.realpath(os.environ["TMPDIR"])}
seen = [file for path in probe["closed"] for file in files(path, opened) if holds(file)]
pathlib.Path("logs/seen.json").write_text(json.dumps(seen))
"""


def reference(problem):
    """{file: text} of the reference proof of a problem, as a solution that brings all it needs with it."""
    registered = tomllib.loads((settings.PROJECT / "verifier/targets" / f"{problem['id']}.toml").read_text())
    names = registered["proof_module"]
    names = [names] if isinstance(names, str) else names
    given = set(json.loads((ENVIRONMENT / "problems.json").read_text())["shared"])
    own = ENVIRONMENT / build.PROBLEMS / problem["id"]
    given |= {
        ".".join(path.relative_to(own).with_suffix("").parts) for path in (own / build.PACKAGE).rglob("*.lean")
    }
    brought = [name for name in sources.closure(names) if name not in given]
    renamed = lambda name: name.replace(build.PACKAGE, build.SOLUTION, 1)
    files = {}
    for name in brought:
        lines = sources.path_of(name).read_text().splitlines()
        for number, imported in sources.imports("\n".join(lines)).items():
            if imported in brought:
                lines[number] = lines[number].replace(imported, renamed(imported))
        files[str(sources.path_of(renamed(name), Path()))] = "\n".join(lines) + "\n"
    imports = "".join(f"import {renamed(name)}\n" for name in brought)
    stated = build.challenge(problem["module"], problem["statement"])
    files["Submission.lean"] = imports + stated.replace("by sorry", registered["proof"])
    return files


def script(name, *arguments):
    done = subprocess.run(
        [sys.executable, str(HERE / name), *map(str, arguments)], check=False, text=True, capture_output=True
    )
    return done.returncode, done.stdout + done.stderr


def expect(what, holds, said=""):
    print(("ok      " if holds else "FAILED  ") + what, flush=True)
    if not holds:
        raise SystemExit(said)


def main():
    listed = json.loads((ENVIRONMENT / "problems.json").read_text())["problems"]
    first, second, *_ = sorted(
        (problem for problem in listed if problem["kind"] != "claim"), key=selection.by_length
    )
    with tempfile.TemporaryDirectory(prefix="qintegrability-end-to-end-") as directory:
        base = Path(os.path.realpath(directory))
        proof = reference(first)
        for name, text in proof.items():
            build.write(base / "prover/solutions" / first["id"] / name, text)
        build.write(base / "prover/prove.py", PROVER)
        closed = [
            Path.home(), HERE / "local", ENVIRONMENT / "problems.json", ENVIRONMENT / build.PROBLEMS, settings.PROJECT,
            settings.PROJECT / build.PACKAGE / "Results", settings.PROJECT / "verifier/check.py", base / "run",
        ]
        opened = [*judge.programs(), build.packages(ENVIRONMENT), base / "prover"]
        build.write(base / "prover/probe.json", json.dumps({
            "closed": [str(path) for path in closed], "opened": [os.path.realpath(path) for path in opened],
        }))
        status, said = script(
            "run.py", "--prover", f"python3 {base / 'prover/prove.py'}", "--readable", base / "prover",
            "--network", "none", "--ids", first["id"], second["id"], "--output", base / "run",
        )
        outcomes = dict(re.findall(r"(?m)^(\S+) trial 1: (\w+)", said))
        expect("the reference proof is solved, and a problem without a solution is not",
               (status, outcomes) == (0, {first["id"]: "solved", second["id"]: "unsolved"}), said)
        logs = base / "run/logs" / first["id"] / "1"
        # What it printed itself is no secret.
        seen = sorted({*json.loads((logs / "prover/seen.json").read_text())} - {str(logs / "prover.log")})
        expect("the prover sees neither the proofs nor other problems nor the home directory", not seen, str(seen[:20]))
        status, said = script("score.py", base / "run", "--rejudge")
        expect("the run is confirmed", status == 0 and "2 of 2 recorded results confirmed" in said, said)
        # A solution that does not say `sorry` in its own file, one with an axiom, and one of another statement.
        stated = build.challenge(first["module"], first["statement"])
        false = {
            "a hidden sorry": ({
                "Submission/H.lean": stated.replace("theorem submission", "theorem h"),
                "Submission.lean": "import Submission.H\n" + stated.replace("by sorry", "h"),
            }, "sorryAx"),
            "an axiom": ({
                "Submission.lean": stated.replace("theorem submission", f"axiom h : {first['statement']}\ntheorem submission")
                .replace("by sorry", "h"),
            }, "axiom"),
            "another statement": ({
                "Submission.lean": stated.replace(f": {first['statement']} := by sorry", ": True := trivial"),
            }, "do not match"),
        }

        def rejected(name):
            files, why = false[name]
            for file, text in files.items():
                build.write(base / name / file, text)
            status, said = script("judge.py", first["id"], base / name)
            return status == 1 and why in (json.loads(said)["reason"] or ""), said

        # Two at once: each of them loads mathlib.
        with ThreadPoolExecutor(2) as pool:
            for name, (holds, said) in zip(false, pool.map(rejected, false), strict=True):
                expect(f"{name} is rejected for that", holds, said)


if __name__ == "__main__":
    main()

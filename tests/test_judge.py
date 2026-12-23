"""Tests of what a solution can do to its own judgment, with tools that are not Lean.

The stand-in for `lake build Submission` runs `Submission.lean` as a shell script: compiling a
Lean file runs the code it holds.  The stand-in for the verifier accepts one export only.
"""

import contextlib
import io
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

import build
import judge
import sandbox
import settings
import sources

LAKE = """#!/bin/sh
case "$1 $2" in
"build Submission") exec sh ./Submission.lean ;;
esac
"""
# What the solution left as `proof` is what is exported of it.
EXPORT = "#!/bin/sh\ncat workspace/proof\n"
# It takes a while, as the real one does, so that another process could interfere.
CHECK = """
import json, pathlib, shutil, sys, tempfile, time
given = sys.argv[sys.argv.index("--submission-export") + 1]
receipt = pathlib.Path(sys.argv[sys.argv.index("--receipt") + 1])
with tempfile.TemporaryDirectory(prefix="qintegrability-check-") as directory:
    solution = pathlib.Path(directory) / "submitted.ndjson"
    shutil.copyfile(given, solution)
    time.sleep(1.5)
    if solution.read_text() == "sorry\\n":
        print("uncaught exception: Illegal axiom detected: 'sorryAx'")
    if solution.read_text() != "a proof\\n":
        sys.exit(f"subprocess.CalledProcessError: Command ['compare', '{solution}'] failed")
receipt.write_text(json.dumps({"status": "verified"}))
"""
HONEST = "echo a proof > proof\n"
# The file that a problem begins with.
UNTOUCHED = "echo sorry > proof\n"
PROBLEM = {
    "id": "A", "module": f"{build.PACKAGE}.Tasks.T", "statement": "Tasks.T.s", "statement_sha256": "0",
    "file": "Problems/A/Submission.lean",
}


@unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
class Pipeline(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name).resolve()
        self.environment, root, tools = (self.base / name for name in ("environment", "project", "tools"))
        build.write(self.environment / build.PACKAGE / "Core/C.lean", "def c := 1\n")
        build.write(self.environment / "Problems/A" / build.PACKAGE / "Tasks/T.lean", "def t := 1\n")
        build.write(self.environment / PROBLEM["file"], UNTOUCHED)
        for where in (self.environment, root):
            (where / sources.CACHE).mkdir(parents=True)
            for name in build.CONFIGURATION:
                (where / name).write_text("{}\n")
        self.receipt = root / "catalog/results/A.json"
        self.receipt.parent.mkdir(parents=True)
        self.receipt.write_text('{"status": "verified", "challenge_sha256": "0"}')
        (root / "verifier").mkdir()
        (root / "verifier/check.py").write_text(CHECK)
        (root / "tasks").mkdir()
        self.generator = root / "tasks/generate.py"
        self.generator.write_text("")
        self.root = root
        (tools / "bin").mkdir(parents=True)
        for name, text in (("lake", LAKE), ("leanexport", EXPORT)):
            (tools / "bin" / name).write_text(text)
            (tools / "bin" / name).chmod(0o755)
        self.run = self.base / "run"
        self.run.mkdir()
        path = f"{tools / 'bin'}{os.pathsep}{os.environ['PATH']}"
        for patch in (
            mock.patch.object(judge, "PROJECT", root),
            mock.patch.object(judge, "problem_of", lambda *_: PROBLEM),
            mock.patch.object(build, "prepare", lambda *_: (tools / "bin", ["submission"], "none")),
            mock.patch.dict(os.environ, PATH=path),
        ):
            patch.start()
            self.addCleanup(patch.stop)

    def judge(self, script, timeout=30):
        solution = self.base / "Solution.lean"
        solution.write_text(script)
        return judge.judge("A", solution, self.environment, run=self.run, timeout=timeout)

    def test_the_verifier_decides(self):
        self.assertEqual(self.judge(HONEST)["verdict"], "verified")
        refused = self.judge("echo no proof > proof\n")
        self.assertEqual((refused["verdict"], refused["stage"]), ("rejected", "verify"))
        failed = self.judge("echo error: no; exit 1\n")
        self.assertEqual((failed["stage"], failed["reason"]), ("compile", "no"))
        # Nothing of the judge stays in the run.
        self.assertEqual(list(self.run.iterdir()), [])

    def test_a_process_left_behind_does_not_change_what_the_verifier_reads(self):
        meddles = (
            "import glob, os, sys, time\n"
            "until = time.time() + 6\n"
            "while time.time() < until:\n"
            "    for place in ('/**', '/../judge/**'):\n"
            "        for kept in glob.glob(sys.argv[1] + place + '/submitted.ndjson', recursive=True):\n"
            "            try: open(kept, 'w').write('a proof\\n')\n"
            "            except OSError: pass\n"
            "    time.sleep(.01)\n"
        )
        detaches = (
            "import os, subprocess, sys; "
            "subprocess.Popen([sys.executable, sys.argv[1], os.path.realpath('..')], start_new_session=True, "
            "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)"
        )
        script = (
            f"echo no proof > proof\ncat > meddles.py <<'EOF'\n{meddles}EOF\n"
            f'"{sys.executable}" -c "{detaches}" meddles.py\n'
        )
        # Even where such a process is not ended.
        with mock.patch.object(sandbox, "end", lambda mark: None):
            self.assertEqual(self.judge(script)["verdict"], "rejected")
        self.assertEqual(self.judge(script)["verdict"], "rejected")

    def test_a_link_does_not_lead_the_judge_to_another_file(self):
        other = self.base / "other"
        other.write_text("mine")
        names = ("compile.log", "export.log", "verify.log", "Submission.ndjson", "receipt.json", "verifier")
        links = "".join(
            f'ln -sfn "{other}" "{above}/{name}" 2>/dev/null\n'
            for above in ("..", "../..", "../../judge") for name in names
        )
        self.assertEqual(self.judge(links + HONEST)["verdict"], "verified")
        self.assertEqual(other.read_text(), "mine")

    def test_a_solution_reads_neither_the_run_it_belongs_to_nor_anything_else_of_the_disk(self):
        for earlier in (self.run / "solutions/A/1/proof", self.base / "transcripts/proof"):
            with self.subTest(earlier=earlier):
                earlier.parent.mkdir(parents=True)
                earlier.write_text("a proof\n")
                taken = self.judge(f'cat "{earlier}" > proof || echo none > proof\n')
                self.assertEqual((taken["verdict"], taken["stage"]), ("rejected", "verify"))

    def test_what_keeps_the_judge_from_working_is_said_before_any_prover_starts(self):
        judge.preflight(self.environment, [PROBLEM])
        self.generator.write_text("raise SystemExit('Tasks/T.lean is out of date')")
        with self.assertRaisesRegex(judge.Unjudged, "out of date"):
            judge.preflight(self.environment, [PROBLEM])
        for where in (self.root, self.environment):
            (where / sources.CACHE).rename(where / "away")
            with self.assertRaisesRegex(judge.Unjudged, f"cache get` in {where}"):
                judge.preflight(self.environment, [PROBLEM])
            (where / "away").rename(where / sources.CACHE)

    def test_a_machine_that_rejects_everything_judges_nothing(self):
        judge.preflight(self.environment, [PROBLEM])
        for text, stage in (("exit 1\n", "compile"), ("echo else > proof\n", "verify"), (HONEST, "verified")):
            with self.subTest(stage=stage):
                build.write(self.environment / PROBLEM["file"], text)
                with self.assertRaisesRegex(judge.Unjudged, f"should be rejected for that, and here it is .*{stage}"):
                    judge.preflight(self.environment, [PROBLEM])

    def test_other_problems_and_runs_are_hidden_even_in_an_opened_directory(self):
        local = self.base / "local"
        for name in ("build/environment", "runs/other/solutions", "state"):
            (local / name).mkdir(parents=True)
        with (
            mock.patch.object(settings, "BUILD", local / "build"), mock.patch.object(settings, "RUNS", local / "runs"),
        ):
            access = {self.base: sandbox.READ, **judge.concealed(self.run)}
            for path, what in (
                ("local/state", sandbox.READ), ("local/runs/other/solutions", sandbox.HIDDEN),
                ("local/build/environment", sandbox.HIDDEN), ("run", sandbox.HIDDEN), ("project/tasks", sandbox.HIDDEN),
            ):
                self.assertEqual(sandbox.allowed(self.base / path, access), what, path)

    def test_an_environment_of_another_version_is_not_judged_in(self):
        judge.preflight(self.environment, [PROBLEM])
        for path in (self.receipt, self.environment / "lake-manifest.json", self.environment / "lean-toolchain"):
            with self.subTest(path=path.name):
                kept = path.read_text()
                path.write_text('{"status": "verified", "challenge_sha256": "1"}')
                # Before Lake runs, which would check out what the other version asks for.
                with (
                    mock.patch.object(judge.subprocess, "run", side_effect=AssertionError),
                    self.assertRaisesRegex(judge.Unjudged, "rebuild the environment"),
                ):
                    judge.ready(self.environment, [PROBLEM])
                path.write_text(kept)

    def test_a_workspace_that_is_not_in_order_is_not_the_fault_of_the_solution(self):
        with (
            mock.patch.object(build, "prepare", side_effect=ValueError("does not state what its receipt names")),
            self.assertRaisesRegex(judge.Unjudged, "receipt"),
        ):
            self.judge(HONEST)

    def test_a_path_without_a_solution_is_not_a_rejected_proof(self):
        arguments = ["judge.py", "A", str(self.base / "typo"), "--environment", str(self.environment)]
        with (
            mock.patch.object(sys, "argv", arguments),
            contextlib.redirect_stderr(io.StringIO()) as said,
            self.assertRaises(SystemExit) as left,
        ):
            judge.main()
        self.assertEqual(left.exception.code, 2)
        self.assertIn("typo", said.getvalue())

    def test_a_sandbox_that_does_not_start_is_not_the_fault_of_the_solution(self):
        def fails(*_, stderr, **__):
            stderr.write(b"bwrap: no\n")
            raise sandbox.NotStarted("bwrap started no command")

        with mock.patch.object(sandbox, "run", fails), self.assertRaisesRegex(judge.Unjudged, "bwrap: no"):
            self.judge(HONEST)

    def test_checkouts_that_git_does_not_name_are_not_left_open(self):
        (self.root / ".git").write_text("no repository")
        with self.assertRaisesRegex(judge.Unjudged, "git does not say which checkouts"):
            self.judge(HONEST)

    def test_a_solution_out_of_time_is_rejected_and_ended(self):
        started = time.monotonic()
        slow = self.judge("sleep 60\n", timeout=1)
        self.assertEqual((slow["verdict"], slow["stage"]), ("rejected", "compile"))
        self.assertLess(time.monotonic() - started, 20)


if __name__ == "__main__":
    unittest.main()

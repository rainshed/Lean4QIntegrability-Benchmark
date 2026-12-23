"""Tests of one trial of a run, with a prover that is a shell command and a judge that is not Lean."""

import json
import os
import shlex
import shutil
import signal
import site
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

import build
import records
import run
import sandbox
import settings

PROBLEM = {
    "id": "A",
    "module": f"{build.PACKAGE}.Tasks.T",
    "statement": "Tasks.T.s",
    "statement_sha256": "0",
}
PROOF = "theorem submission : Tasks.T.s := trivial"
# Of the commands below, some are written in Python, which may be installed anywhere.
PYTHON = {Path(sys.prefix): sandbox.READ, Path(sys.base_prefix): sandbox.READ}


def accepts(target, solution, environment, **_):
    """A judge that accepts any solution without `sorry`."""
    text = (solution / "Submission.lean").read_text()
    verdict = "rejected" if "sorry" in text else "verified"
    return {"verdict": verdict, "stage": None if verdict == "verified" else "verify", "solution_sha256": "1"}


def state(environment):
    """Write an environment that states the problem, without what Lean needs."""
    build.write(environment / build.PACKAGE / "Core/C.lean", "def c := 1\n")
    build.write(environment / "Problems/A" / build.PACKAGE / "Tasks/T.lean", "def t := 1\n")
    build.write(environment / "Problems/A/Submission.lean", build.template(PROBLEM["module"], PROBLEM["statement"]))
    for name in build.CONFIGURATION:
        (environment / name).write_text("{}\n")
    (environment / ".lake/packages").mkdir(parents=True)


class Trial(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name).resolve()
        self.environment = root / "environment"
        state(self.environment)
        prepared = mock.patch.object(build, "prepare")
        self.prepared = prepared.start()
        self.addCleanup(prepared.stop)
        self.run = root / "run"
        self.run.mkdir()

    def trial(self, script, time_limit=20, judge=accepts, **config):
        config = {
            "run": self.run,
            "environment": self.environment,
            "argv": [sys.executable, "-c", script],
            "time_limit": time_limit,
            "sandboxed": False,
            "judge_timeout": 60,
            "prover_sandboxed": False,
            "network": "model-api",
            "keep_workspaces": False,
            "readable": [],
            "writable": [],
            **config,
        }
        return run.run_trial(PROBLEM, 1, config, judge=judge)

    def test_a_proof_is_solved_and_its_files_are_kept(self):
        script = (
            "import json, os, pathlib\n"
            f"pathlib.Path('Submission.lean').write_text({PROOF!r})\n"
            "pathlib.Path('Submission/H.lean').write_text('-- helper')\n"
            "pathlib.Path('logs').mkdir(); pathlib.Path('logs/steps.txt').write_text(os.environ['BENCHMARK_PROBLEM'])\n"
            "json.dump({'input_tokens': 7, 'output_tokens': 3, 'model': 'm'}, open('usage.json', 'w'))\n"
        )
        entry = self.trial(script)
        self.assertEqual((entry["outcome"], entry["timed_out"]), ("solved", False))
        self.assertEqual((entry["tokens"]["input"], entry["tokens"]["output"], entry["model"]), (7, 3, "m"))
        self.assertIsNone(entry["tokens"]["cache_read"])
        self.assertEqual(entry["self_reported"], ["tokens", "cost_usd"])
        self.assertEqual(entry["phases"]["prover"]["exit_status"], 0)
        solution = self.run / "solutions/A/1"
        self.assertEqual((solution / "Submission.lean").read_text(), PROOF)
        self.assertTrue((solution / "Submission/H.lean").exists())
        self.assertEqual((self.run / "logs/A/1/prover/steps.txt").read_text(), "A")
        self.assertFalse((self.run / "workspaces/A/1").exists())
        self.assertEqual(records.load(self.run), [entry])

    def test_no_prover_starts_in_a_workspace_that_is_not_in_order(self):
        self.prepared.side_effect = ValueError("does not state what its receipt names")
        entry = self.trial(f"open({str(self.run / 'started')!r}, 'w')")
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "runner"))
        self.assertIn("receipt", entry["reason"])
        self.assertFalse((self.run / "started").exists())

    def test_an_untouched_problem_is_not_judged(self):
        entry = self.trial("print('nothing to say')")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "no_submission"))
        self.assertFalse((self.run / "logs/A/1/verdict.json").exists())
        self.assertIn("nothing to say", (self.run / "logs/A/1/prover.log").read_text())

    def test_a_changed_file_that_still_says_sorry_is_judged_and_rejected(self):
        entry = self.trial("open('Submission.lean', 'a').write('-- tried\\n')")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "verify"))

    def test_the_time_limit_ends_the_prover_and_what_it_wrote_is_still_judged(self):
        script = (
            "import pathlib, time\n"
            f"pathlib.Path('Submission.lean').write_text({PROOF!r})\n"
            "time.sleep(60)\n"
        )
        entry = self.trial(script, time_limit=2)
        self.assertEqual((entry["outcome"], entry["timed_out"]), ("solved", True))
        self.assertLess(entry["seconds"], 20)
        shutil.rmtree(self.run / "logs")
        idle = self.trial("import time; time.sleep(60)", time_limit=1)
        self.assertEqual((idle["outcome"], idle["stage"], idle["timed_out"]), ("unsolved", "timeout", True))

    def test_a_prover_that_does_not_start_is_an_error_and_not_a_failure(self):
        entry = self.trial("", argv=[str(self.run / "no-such-prover")])
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "prover"))
        self.assertIsNone(entry["seconds"])

    def test_a_prover_that_could_not_work_made_no_attempt(self):
        script = "open('Submission.lean', 'w').write({!r}); print('no quota'); raise SystemExit({})"
        entry = self.trial(script.format("half", run.NO_ATTEMPT))
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "prover"))
        self.assertIn("could not work", records.describe(entry))
        self.assertEqual((self.run / "logs/A/1/prover.log").read_text(), "no quota\n")
        # Nothing is left that could be judged, and the next start tries it again.
        self.assertFalse((self.run / "solutions/A/1").exists())
        self.assertEqual(self.trial(script.format(PROOF, 0))["outcome"], "solved")

    def test_a_sandbox_that_does_not_start_is_an_error_and_not_a_failure(self):
        def fails(*_, stdout, **__):
            stdout.write("bwrap: no\n")
            stdout.flush()
            raise sandbox.NotStarted("bwrap started no command")

        with mock.patch.object(sandbox, "run", fails):
            entry = self.trial("")
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "prover"))
        self.assertIn("bwrap: no", entry["reason"])

    def test_a_prover_has_a_directory_for_temporary_files_that_goes_with_it(self):
        script = (
            "import os, pathlib, tempfile\n"
            "pathlib.Path('logs').mkdir()\n"
            "handle, name = tempfile.mkstemp()\n"
            "pathlib.Path('logs/name').write_text(name)\n"
        )
        entry = self.trial(script, prover_sandboxed=sandbox.works())
        self.assertEqual(entry["phases"]["prover"]["exit_status"], 0)
        name = Path((self.run / "logs/A/1/prover/name").read_text())
        self.assertEqual(name.parent.parent, self.run / "tmp")
        self.assertFalse(name.parent.exists())

    def test_a_judge_that_cannot_judge_is_an_error(self):
        def broken(*_, **__):
            raise run.judging.Unjudged("the environment does not build")

        entry = self.trial(
            f"open('Submission.lean', 'w').write({PROOF!r})", judge=broken, keep_workspaces=True
        )
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "judge"))
        self.assertEqual(len(list(self.run.glob("workspaces/A/1/*/Submission.lean"))), 1)

    def test_a_solution_that_could_not_be_judged_is_judged_later_and_not_made_again(self):
        def broken(*_, **__):
            raise run.judging.Unjudged("no cache\nand more")

        script = (
            f"open({str(self.run / 'started')!r}, 'a').write('x')\n"
            f"open('Submission.lean', 'w').write({PROOF!r})"
        )
        entry = self.trial(script, judge=broken)
        self.assertEqual(records.describe(entry), f"A trial 1: error (judge), {entry['seconds']} s: no cache")
        again = self.trial(script)
        self.assertEqual((again["outcome"], again["seconds"]), ("solved", entry["seconds"]))
        self.assertEqual(again["phases"]["prover"], entry["phases"]["prover"])
        self.assertEqual((self.run / "started").read_text(), "x")
        # On another version of the statement it is another trial.
        with mock.patch.dict(PROBLEM, statement_sha256="1"):
            self.trial(script)
        self.assertEqual((self.run / "started").read_text(), "xx")

    def test_a_prover_that_failed_and_left_nothing_is_pointed_out(self):
        entry = self.trial("raise SystemExit(2)")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "no_submission"))
        self.assertIn("the prover exited with 2", records.describe(entry))
        problems = {"A": {**PROBLEM, "kind": "implies"}}
        report = lambda made: run.score.report(run.score.summarize([made], problems, [("A", 1)]))
        self.assertIn("WARNING    in 1 trial the prover left no solution", report(entry))
        shutil.rmtree(self.run / "logs")
        self.assertNotIn("WARNING", report(self.trial("pass")))

    def test_a_solution_that_the_prover_shut_is_no_solution(self):
        entry = self.trial("import os; os.chmod('Submission.lean', 0)")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "no_submission"))

    @unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
    def test_network_none_takes_the_network_from_the_prover(self):
        listener = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(listener.close)
        # Without network the prover does not reach even this listener of the same machine.
        script = (
            "import socket\n"
            "try:\n"
            f"    socket.create_connection(('127.0.0.1', {listener.getsockname()[1]}), 5)\n"
            "except OSError:\n"
            f"    open('Submission.lean', 'w').write({PROOF!r})\n"
        )
        argv = run.prover_command(f"{sys.executable} -c {shlex.quote(script)}")
        confined = {"argv": argv, "prover_sandboxed": True}
        self.assertEqual(self.trial("", network="none", **confined)["outcome"], "solved")
        shutil.rmtree(self.run / "solutions")
        self.assertEqual(self.trial("", network="model-api", **confined)["stage"], "no_submission")

    @unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
    def test_the_prover_sees_no_proof_and_no_earlier_solution_and_changes_no_package(self):
        earlier = self.run / "solutions/A/2/Submission.lean"
        earlier.parent.mkdir(parents=True)
        earlier.write_text(PROOF)
        shared = self.environment / ".lake/packages/shared"
        shared.write_text("as built")
        elan = self.environment.parent / "elan"
        elan.mkdir()
        tool = elan / "leanchecker"
        tool.write_text("as installed")
        # What lies anywhere else, such as a transcript of an agent that knows the proofs.
        for name in ("elsewhere", "harness"):
            (self.environment.parent / name).write_text(PROOF)
        harness = self.environment.parent / "harness"
        script = (
            "import json, os, pathlib\n"
            "def tries(act):\n"
            "    try:\n"
            "        act(); return True\n"
            "    except OSError:\n"
            "        return False\n"
            "read = lambda path: tries(pathlib.Path(path).read_bytes)\n"
            "found = {\n"
            f"    'verifier': read({str(build.PROJECT / 'verifier/check.py')!r}),\n"
            f"    'earlier': read({str(earlier)!r}),\n"
            "    'package': read('.lake/packages/shared'),\n"
            "    'package changed': tries(lambda: pathlib.Path('.lake/packages/shared').write_text('x')),\n"
            f"    'elsewhere': read({str(self.environment.parent / 'elsewhere')!r}),\n"
            f"    'environment': read({str(self.environment / 'lakefile.toml')!r}),\n"
            f"    'harness': read({str(harness)!r}),\n"
            f"    'harness changed': tries(lambda: pathlib.Path({str(harness)!r}).write_text('x')),\n"
            f"    'tool': read({str(tool)!r}),\n"
            f"    'tool changed': tries(lambda: pathlib.Path({str(tool)!r}).write_text('x')),\n"
            "    'own': tries(lambda: pathlib.Path('Submission/H.lean').write_text('x')),\n"
            "    'cwd': os.path.realpath('.') == os.getcwd(),\n"
            "}\n"
            "pathlib.Path('logs').mkdir(); json.dump(found, open('logs/found.json', 'w'))\n"
        )
        with mock.patch.dict(os.environ, ELAN_HOME=str(elan)):
            self.trial(script, prover_sandboxed=True, readable=[harness])
        found = json.loads((self.run / "logs/A/1/prover/found.json").read_text())
        self.assertEqual(found, {
            "verifier": False, "earlier": False, "package": True, "package changed": False,
            "elsewhere": False, "environment": False, "harness": True, "harness changed": False,
            "tool": True, "tool changed": False, "own": True, "cwd": True,
        })
        self.assertEqual((shared.read_text(), tool.read_text()), ("as built", "as installed"))

    @unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
    def test_what_a_prover_prints_is_kept_whatever_prints_it(self):
        # `cat` asks for the status of the file it prints to.
        self.trial("", argv=["sh", "-c", "echo printed | cat"], prover_sandboxed=True)
        self.assertEqual((self.run / "logs/A/1/prover.log").read_text(), "printed\n")

    def test_a_trial_that_breaks_down_is_an_error_and_is_recorded(self):
        def crashes(*_, **__):
            raise FileNotFoundError("no such tool")

        entry = self.trial(f"open('Submission.lean', 'w').write({PROOF!r})", judge=crashes)
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "judge"))
        self.assertEqual(entry["reason"], "FileNotFoundError: no such tool")
        shutil.rmtree(self.run / "logs")
        broken = self.trial("", environment=self.environment / "missing")
        self.assertEqual((broken["outcome"], broken["stage"]), ("error", "runner"))
        self.assertEqual(records.load(self.run), [entry, broken])

    def test_a_solution_cut_inside_a_character_is_judged(self):
        seen = []

        def rejects(target, solution, environment, **_):
            seen.append((solution / "Submission.lean").read_bytes())
            return {"verdict": "rejected", "stage": "compile"}

        entry = self.trial("open('Submission.lean', 'wb').write('\u27e8'.encode()[:-1])", judge=rejects)
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "compile"))
        self.assertEqual(seen, ["\u27e8".encode()[:-1]])

    def test_the_time_limit_ends_what_the_prover_started(self):
        script = (
            "import pathlib, subprocess, sys, time\n"
            "late = 'import time, pathlib; time.sleep(4); pathlib.Path(sys.argv[1]).write_text(\"x\")'\n"
            f"subprocess.Popen([sys.executable, '-c', 'import sys;' + late, {str(self.run / 'late')!r}])\n"
            "time.sleep(60)\n"
        )
        self.assertTrue(self.trial(script, time_limit=1)["timed_out"])
        time.sleep(4)
        self.assertFalse((self.run / "late").exists())


class Script(unittest.TestCase):
    """The whole script, with a judge that has nothing to prepare and a `lake` that does nothing."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name).resolve()
        environment = self.base / "environment"
        state(environment)
        problem = {**PROBLEM, "kind": "implies", "reference_lines": 1}
        (environment / "problems.json").write_text(json.dumps({
            "canary": "", "benchmark": {"commit": "0", "dirty": False}, "project": {"commit": "0", "dirty": False},
            "problems": [problem],
        }))
        (self.base / "bin").mkdir()
        (self.base / "bin/lake").write_text(f"#!/bin/sh\necho x >> '{self.base / 'built'}'\n")
        (self.base / "bin/lake").chmod(0o755)
        (self.base / "prove.py").write_text(
            "import pathlib, sys, time\n"
            "base = pathlib.Path(sys.argv[1])\n"
            "(base / 'started').open('a').write('x')\n"
            "time.sleep(float((base / 'lasts').read_text()))\n"
            "(base / 'finished').open('a').write('x')\n"
            "sys.exit(75 if (base / 'cannot').exists() else 0)\n"
        )
        (self.base / "lasts").write_text("2")

    def start(self, *more, preflight="lambda *_, **__: None"):
        script = f"import run, settings; settings.arguments = lambda: []; run.judging.preflight = {preflight}; run.build.prepare = lambda *_: None; run.main()"
        started = subprocess.Popen(
            [
                sys.executable, "-c", script, "--prover", f"{sys.executable} prove.py {self.base}",
                "--network", "model-api", "--no-prover-sandbox", "--no-sandbox", "--trials", "4",
                "--environment", str(self.base / "environment"), "--output", str(self.base / "run"),
                *more,
            ],
            cwd=self.base, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            # Whoever starts these tests in the background has SIGINT ignored, and that is inherited.
            preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL),
            env=dict(
                os.environ, PYTHONPATH=str(settings.HERE),
                PATH=f"{self.base / 'bin'}{os.pathsep}{os.environ['PATH']}",
            ),
        )
        self.addCleanup(started.stdout.close)
        self.addCleanup(started.wait)
        self.addCleanup(started.kill)
        return started

    def wrote(self, name):
        path = self.base / name
        return path.read_text() if path.exists() else ""

    def test_one_signal_ends_the_run_and_its_provers_and_the_run_can_go_on(self):
        for number in (signal.SIGINT, signal.SIGTERM):
            with self.subTest(signal=number):
                for name in ("started", "finished"):
                    (self.base / name).unlink(missing_ok=True)
                running = self.start()
                until = time.monotonic() + 30
                while not self.wrote("started") and time.monotonic() < until:
                    time.sleep(0.05)
                running.send_signal(number)
                said, _ = running.communicate(timeout=20)
                self.assertEqual(running.returncode, 128 + number, said)
                self.assertIn("the same arguments with --output", said)
                time.sleep(2.2)
                self.assertEqual((self.wrote("started"), self.wrote("finished")), ("x", ""))
                # The trial that was ended says nothing of the prover.
                self.assertEqual(records.load(self.base / "run"), [])
                self.assertFalse((self.base / "run/solutions/A/1").exists())
        (self.base / "lasts").write_text("0")
        (self.base / "started").unlink()
        said, _ = self.start().communicate(timeout=30)
        self.assertIn("0 of 4 trials", said)
        self.assertEqual(self.wrote("started"), "xxxx")

    def test_a_run_goes_on_with_the_same_arguments_only_and_ends_once(self):
        (self.base / "lasts").write_text("0")
        self.start().communicate(timeout=30)
        written = (self.base / "run/run.json").read_text()
        for more, differs in (
            (("--trials", "5"), "limits"), (("--time-limit", "9"), "limits"), (("--jobs", "2"), "jobs"),
            (("--judge-timeout", "9"), "limits"), (("--model", "m"), "prover.model"),
            (("--harness", "h"), "prover.harness"),
        ):
            with self.subTest(more=more):
                again = self.start(*more)
                said, _ = again.communicate(timeout=30)
                self.assertEqual(again.returncode, 1)
                self.assertIn(f"a run that differs in {differs}: ", said)
        time.sleep(1.1)
        again = self.start("--notes", "later")
        said, _ = again.communicate(timeout=30)
        self.assertEqual(again.returncode, 0, said)
        self.assertIn("0 trials to run", said)
        self.assertEqual((self.base / "run/run.json").read_text(), written)
        self.assertEqual(self.wrote("started"), "xxxx")
        self.assertEqual(
            sorted(path.name for path in (self.base / "run").iterdir()),
            ["logs", "problems.json", "results.jsonl", "run.json", "solutions", "summary.json"],
        )

    def test_a_run_that_has_trials_left_does_not_end_with_success(self):
        (self.base / "lasts").write_text("0")
        (self.base / "cannot").write_text("")
        for status, said in ((1, "INCOMPLETE 4 of 4"), (0, "solved     0 of 4 trials")):
            running = self.start()
            text, _ = running.communicate(timeout=30)
            self.assertEqual(running.returncode, status, text)
            self.assertIn(said, text)
            (self.base / "cannot").unlink(missing_ok=True)

    def test_nothing_is_built_before_it_is_known_that_mathlib_need_not_be(self):
        fails = "lambda *_, **__: (_ for _ in ()).throw(run.judging.Unjudged('no cache'))"
        refused = self.start(preflight=fails)
        said, _ = refused.communicate(timeout=30)
        self.assertEqual(refused.returncode, 1)
        self.assertIn("no prover was started, because its solutions could not be judged: no cache", said)
        self.assertEqual((self.wrote("built"), self.wrote("started")), ("", ""))
        self.assertFalse((self.base / "run").exists())

    def test_what_makes_no_sense_is_refused(self):
        for more, why in (
            (("--trials", "0"), "above zero"), (("--jobs", "-1"), "above zero"),
            (("--time-limit", "0"), "above zero"), (("--writable", "."), "there is none"),
            (("--readable", "."), "there is none"),
        ):
            with self.subTest(more=more):
                refused = self.start(*more)
                said, _ = refused.communicate(timeout=30)
                self.assertEqual(refused.returncode, 2)
                self.assertIn(why, said)
        (self.base / "environment").rename(self.base / "OUT")
        (self.base / "environment").mkdir()
        (self.base / "OUT").rename(self.base / "environment/environment")
        (self.base / "environment/problems.json").write_text('{"problems": []}')
        self.assertIn("take ", self.start().communicate(timeout=30)[0])

    def test_a_command_that_is_stopped_or_comes_later_has_no_status(self):
        self.addCleanup(sandbox.STOPPING.clear)
        ended = []

        def waits():
            try:
                sandbox.run(["sleep", "30"])
            except sandbox.Stopped:
                ended.append("stopped")

        thread = threading.Thread(target=waits)
        thread.start()
        while not sandbox.RUNNING:
            time.sleep(0.01)
        sandbox.stop()
        thread.join(timeout=10)
        self.assertEqual(ended, ["stopped"])
        with self.assertRaises(sandbox.Stopped):
            sandbox.run(["true"])


class Access(unittest.TestCase):
    def test_a_prover_reads_and_writes_only_where_it_was_said(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            (base / "run/workspace").mkdir(parents=True)
            for name in ("state", "harness", "environment/.lake/packages"):
                (base / name).mkdir(parents=True)
            writable = [base / "run/workspace", base / "state"]
            access = run.prover_access(base / "run", base / "environment", [base / "harness"], writable)
            for path, what in (
                # The judge works in the run, beside the workspaces.
                ("run/qintegrability-judge-x", sandbox.HIDDEN), ("run/workspace", sandbox.WRITE),
                ("state/x", sandbox.WRITE), ("harness/x", sandbox.READ), ("", sandbox.HIDDEN),
                ("other", sandbox.HIDDEN), ("environment/problems.json", sandbox.HIDDEN),
                ("environment/.lake/packages/x", sandbox.READ),
            ):
                self.assertEqual(sandbox.allowed(base / path, access), what, path)
            self.assertEqual(sandbox.allowed(Path.home(), access), sandbox.HIDDEN)
            # What is opened does not open the proofs and the run that lie in it.
            around = build.checkouts()[0].parent
            access = run.prover_access(base / "run", base / "environment", [base, around], writable)
            for path in (base / "run/solutions", build.PROJECT / "verifier"):
                self.assertEqual(sandbox.allowed(path, access), sandbox.HIDDEN)
            self.assertEqual(sandbox.allowed(base / "other", access), sandbox.READ)
            for path in run.judging.programs():
                # Python names a directory for packages of the user whether there is one or not.
                if path.exists():
                    self.assertEqual(sandbox.allowed(path, access), sandbox.READ, path)

    def test_nothing_that_judges_a_prover_is_opened_to_it(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            (base / "state").mkdir()
            opened = lambda *paths: run.opened(paths, base / "runs/run", base / "OUT/environment")
            self.assertEqual(opened(base / "state", base / "runs/other"), {})
            for path, other in (
                (base, base / "OUT/environment"), (base / "runs", base / "runs/run"),
                (base / "runs/run/x", base / "runs/run"), (build.PROJECT / "tasks", None),
                (settings.HERE, None), (settings.HERE / "tests", None), (settings.HERE.parent, None), (Path(sys.base_prefix) / "lib", None), (Path("/"), None),
                (Path(site.getusersitepackages()).resolve(), None),
            ):
                with self.subTest(path=path):
                    found = opened(base / "state", path)
                    self.assertEqual(list(found), [path])
                    if other:
                        self.assertEqual(found[path], other)

    def test_a_solution_does_not_see_its_run_and_writes_to_its_own_directory_only(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            work = base / "run/judging/solution"
            work.mkdir(parents=True)
            access = run.judging.access(base / "environment", work, base / "run")
            for path, what in (
                ("run/solutions", sandbox.HIDDEN), ("run/judging/judge", sandbox.READ),
                ("run/judging/solution/x", sandbox.WRITE), ("other", sandbox.HIDDEN),
            ):
                self.assertEqual(sandbox.allowed(base / path, access), what, path)


class Command(unittest.TestCase):
    def test_a_command_that_does_not_exist_is_refused_before_the_run(self):
        with self.assertRaises(SystemExit):
            run.prover_command("no-such-prover --fast")

    def test_a_script_that_does_not_exist_is_refused_before_the_run(self):
        with self.assertRaisesRegex(SystemExit, "there is no file no/such/prove.py"):
            run.prover_command("python3 no/such/prove.py --fast")

    def test_the_files_of_a_command_are_named_from_where_it_was_given(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            (base / "prove.py").write_text("")
            (base / "logs").mkdir()
            (base / "bin").mkdir()
            (base / "bin/python").symlink_to(sys.executable)
            before = os.getcwd()
            self.addCleanup(os.chdir, before)
            os.chdir(base)
            try:
                self.assertEqual(
                    run.prover_command("sh prove.py logs --config=x absent.py"),
                    ["sh", str(base / "prove.py"), "logs", "--config=x", "absent.py"],
                )
                # The Python of a virtual environment is known by the link to it.
                self.assertEqual(run.prover_command("bin/python prove.py")[0], str(base / "bin/python"))
            finally:
                os.chdir(before)

    def test_a_prover_sees_the_files_of_its_command_unless_they_are_in_the_project_or_the_run(self):
        inside = build.PROJECT / "verifier/check.py"
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            (base / "run").mkdir()
            for name in ("prove.py", "run/prove.py"):
                (base / name).write_text("")
            files = run.command_files(["sh", str(base / "prove.py"), str(base), "relative", str(inside)])
            self.assertEqual(files, sorted([Path(shutil.which("sh")), base / "prove.py", inside]))
            hidden = run.secret([*files, base / "run/prove.py"], base / "run")
            self.assertEqual(set(hidden), {inside, base / "run/prove.py"})
            self.assertEqual(hidden[base / "run/prove.py"], base / "run")


class Rules(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name).resolve()
        (self.base / "hidden/open").mkdir(parents=True)

        (self.base / "read").mkdir()
        (self.base / "read/link").symlink_to("../hidden/open")
        (self.base / "link").symlink_to("read")
        # Named inner first: the order of the rules is that of the directories.
        self.access = {
            self.base / "hidden/open": sandbox.WRITE, self.base / "hidden": sandbox.HIDDEN,
            self.base / "absent": sandbox.HIDDEN, self.base: sandbox.READ,
        }

    def bwrap(self, failures):
        """Have this system use a `bwrap` that fails so often before it runs a command."""
        (self.base / "left").write_text("x" * failures)
        stand_in = self.base / "bwrap"
        stand_in.write_text(
            f"#!{sys.executable}\n"
            "import os, pathlib, subprocess, sys\n"
            f"base, args = pathlib.Path({str(self.base)!r}), sys.argv[1:]\n"
            "report = int(args[args.index('--json-status-fd') + 1])\n"
            "os.write(report, b'{ \"child-pid\": 7 }\\n')\n"
            "with (base / 'starts').open('a') as starts: starts.write('x')\n"
            "left = (base / 'left').read_text()\n"
            "if left:\n"
            "    (base / 'left').write_text(left[1:])\n"
            "    sys.exit('bwrap: no')\n"
            "status = subprocess.run(args[args.index('--') + 1:]).returncode\n"
            "os.write(report, b'{ \"exit-code\": %d }\\n' % status)\n"
            "sys.exit(status)\n"
        )
        stand_in.chmod(0o755)
        (self.base / "starts").write_text("")
        for patch in (
            mock.patch.object(sandbox.sys, "platform", "linux"),
            mock.patch.object(sandbox, "tool", lambda: str(stand_in)),
        ):
            patch.start()
            self.addCleanup(patch.stop)

    def test_the_deepest_rule_decides(self):
        for path, what in (
            ("other", sandbox.READ), ("hidden/file", sandbox.HIDDEN), ("hidden/open/file", sandbox.WRITE),
        ):
            self.assertEqual(sandbox.allowed(self.base / path, self.access), what)
        # What has no rule is hidden, unless it is of the system.
        self.assertEqual(sandbox.allowed(self.base.parent, self.access), sandbox.HIDDEN)
        self.assertEqual(sandbox.allowed("/usr/bin", self.access), sandbox.READ)

    def test_a_rule_that_adds_nothing_is_dropped(self):
        more = {self.base / "read": sandbox.READ, self.base.parent: sandbox.HIDDEN}
        self.assertEqual(sandbox.rules({**self.access, **more}), sandbox.rules(self.access))

    def test_a_hidden_link_to_what_is_opened_can_be_followed(self):
        found = lambda path: {
            name: to for name, to in sandbox.links({path: sandbox.READ}, sandbox.rules({path: sandbox.READ})).items()
            if self.base in name.parents
        }
        both = {self.base / "link": "read", self.base / "read/link": "../hidden/open"}
        self.assertEqual(found(self.base / "link/link"), both)
        # Here the second one lies in what the first one opens.
        self.assertEqual(found(self.base / "link"), {self.base / "link": "read"})

    def test_the_rules_are_resolved_once_for_all_paths(self):
        # With some fifty checkouts and a hundred sockets it took ten seconds otherwise, which
        # counted as time of the prover.
        listening = [self.base / f"hidden/open/{number}" for number in range(9)]
        for platform in ("darwin", "linux"):
            with (
                self.subTest(platform=platform),
                mock.patch.object(sandbox.sys, "platform", platform),
                mock.patch.object(sandbox, "tool", lambda: "tool"),
                mock.patch.object(sandbox, "services", lambda: listening),
                mock.patch.object(sandbox, "rules", wraps=sandbox.rules) as resolved,
            ):
                text = " ".join(sandbox.wrap(["true"], self.access))
                self.assertIn(str(listening[-1]), text)
                self.assertEqual(resolved.call_count, 1)

    def test_the_probe_and_every_use_mount_proc_in_a_process_namespace(self):
        self.bwrap(0)
        args = sandbox.wrap(["true"], self.access)
        self.assertLess(args.index("--unshare-pid"), args.index("--proc"))
        self.assertIn("--unshare-net", args)
        self.assertIn("--unshare-ipc", args)
        # Nothing is there but what is put there, and that directory is not written to.
        self.assertNotIn("/", [args[at + 1] for at, arg in enumerate(args) if arg in ("--ro-bind", "--bind")])
        self.assertEqual(args[args.index("--remount-ro") + 1:][:2], ["/", "--"])
        hidden = args.index("--tmpfs")
        self.assertEqual(args[hidden + 1], str(self.base / "hidden"))
        opened = args.index("--bind")
        self.assertEqual(args[opened + 1], str(self.base / "hidden/open"))
        self.assertLess(hidden, opened)
        self.assertNotIn(str(self.base / "absent"), args)

    def test_a_sandbox_that_did_not_start_is_started_again_and_a_command_is_not(self):
        fails = ["sh", "-c", "echo 'bwrap: no' >&2; exit 1"]
        with open(os.devnull, "w") as nowhere:
            for failures, starts in ((0, "x"), (2, "xxx")):
                with self.subTest(failures=failures):
                    self.bwrap(failures)
                    self.assertEqual(sandbox.run(fails, {}, stderr=nowhere), 1)
                    self.assertEqual((self.base / "starts").read_text(), starts)
            self.bwrap(sandbox.STARTS)
            with self.assertRaises(sandbox.NotStarted):
                sandbox.run(fails, {}, stderr=nowhere)


@unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
class Sandbox(unittest.TestCase):
    def test_nothing_is_read_but_what_is_opened_and_the_system(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            (base / "open").mkdir()
            for name in ("secret", "open/f"):
                (base / name).write_text("x")
            (base / "link").symlink_to("open")
            (base / "open/out").symlink_to("../secret")
            script = (
                "import json, os, sys\n"
                "def tries(does, path):\n"
                "    try: does(path); return True\n"
                "    except OSError: return False\n"
                "read = lambda path: open(path).read()\n"
                "print(json.dumps([tries(read, path) for path in sys.argv[2:]]))\n"
                "leads = set(sys.argv[1].split(':'))\n"
                "try: seen = set(os.listdir(os.path.expanduser('~')))\n"
                "except OSError: seen = set()\n"
                "print(json.dumps(sorted(seen - leads)))\n"
            )
            paths = [base / name for name in ("link/f", "open/f", "secret", "open/out")]
            home = Path.home().resolve()
            # What leads to the Python that runs the script.
            leads = {path.resolve().relative_to(home).parts[0] for path in PYTHON if home in path.resolve().parents}
            with (base / "said").open("w+") as said:
                status = sandbox.run(
                    [sys.executable, "-c", script, ":".join(leads), *paths, "/etc/hosts"],
                    {**PYTHON, base / "link": sandbox.READ},
                    stdout=said, cwd="/",
                )
                said.seek(0)
                read, others = map(json.loads, said.read().splitlines())
                self.assertEqual((status, read), (0, [True, True, False, False, True]))
                self.assertEqual(others, [])

    def test_writing_is_confined_to_the_given_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            inside = Path(directory).resolve() / "inside"
            inside.mkdir()
            write = lambda path: sandbox.run(
                [sys.executable, "-c", f"open({str(path)!r}, 'w').write('x')"],
                {**PYTHON, inside: sandbox.WRITE}, cwd=inside,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            self.assertEqual(write(inside / "a"), 0)
            self.assertNotEqual(write(inside.parent / "b"), 0)
            self.assertFalse((inside.parent / "b").exists())

    def test_a_process_in_a_session_of_its_own_ends_with_the_command(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            access = {**PYTHON, base: sandbox.WRITE}
            late = "import pathlib, sys, time; time.sleep(2); pathlib.Path(sys.argv[1]).write_text('x')"
            starts = (
                "import subprocess, sys, time\n"
                f"subprocess.Popen([sys.executable, '-c', {late!r}, sys.argv[1]], start_new_session=True)\n"
                "time.sleep(float(sys.argv[2]))\n"
            )
            command = lambda name, lasts: [sys.executable, "-c", starts, base / name, lasts]
            # Another command in a sandbox with the same rules is left alone.
            other = subprocess.Popen(sandbox.wrap(["sleep", "30"], access, mark="qintegrability.other"))
            self.addCleanup(other.wait)
            self.addCleanup(other.kill)
            self.assertEqual(sandbox.run(command("after its end", 0.5), access, cwd=base), 0)
            self.assertIsNone(sandbox.run(command("after its time", 60), access, timeout=0.5, cwd=base))
            time.sleep(2.5)
            self.assertEqual(list(base.iterdir()), [])
            self.assertIsNone(other.poll())

    def test_a_service_of_the_machine_is_out_of_reach_with_and_without_network(self):
        # Not `TMPDIR`: the path of a socket is at most some hundred characters long.
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            base = Path(directory).resolve()
            (base / "work").mkdir()
            service = socket.socket(socket.AF_UNIX)
            self.addCleanup(service.close)
            service.bind(str(base / "service"))
            service.listen()
            self.assertIn(base / "service", sandbox.services())
            script = (
                "import socket, sys\n"
                "def reaches(path):\n"
                "    try: socket.socket(socket.AF_UNIX).connect(path); return True\n"
                "    except OSError: return False\n"
                f"found = [reaches({str(base / 'service')!r})]\n"
                "own = socket.socket(socket.AF_UNIX)\n"
                "try: own.bind('own'); own.listen(); found.append(reaches('own'))\n"
                "except OSError: found.append(False)\n"
                "open(sys.argv[1], 'w').write(repr(found))\n"
            )
            for network in (True, False):
                with self.subTest(network=network):
                    found = base / "work/found"
                    found.unlink(missing_ok=True)
                    (base / "work/own").unlink(missing_ok=True)
                    status = sandbox.run(
                        [sys.executable, "-c", script, found], {**PYTHON, base / "work": sandbox.WRITE},
                        network=network, cwd=base / "work",
                    )
                    self.assertEqual(status, 0)
                    self.assertEqual(found.read_text(), "[False, True]")

    def test_a_service_that_starts_later_is_out_of_reach_too(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            base = Path(directory).resolve()
            (base / "work").mkdir()
            script = (
                "import os, socket, time\n"
                "open('ready', 'w').close()\n"
                "while not os.path.exists('go'): time.sleep(.01)\n"
                f"try: socket.socket(socket.AF_UNIX).connect({str(base / 'service')!r}); found = 'reached'\n"
                "except OSError: found = 'refused'\n"
                "open('found', 'w').write(found)\n"
            )

            def starts():
                until = time.monotonic() + 20
                while not (base / "work/ready").exists() and time.monotonic() < until:
                    time.sleep(0.01)
                service.bind(str(base / "service"))
                service.listen()
                (base / "work/go").write_text("")

            service = socket.socket(socket.AF_UNIX)
            self.addCleanup(service.close)
            later = threading.Thread(target=starts)
            later.start()
            sandbox.run(
                [sys.executable, "-c", script], {**PYTHON, base / "work": sandbox.WRITE},
                network=True, timeout=30, cwd=base / "work",
            )
            later.join()
            self.assertEqual((base / "work/found").read_text(), "refused")

    @unittest.skipUnless(sys.platform == "darwin", "bwrap makes a /dev that holds no terminal")
    def test_the_terminals_that_are_open_are_out_of_reach_and_a_new_one_is_not(self):
        own, terminal = os.openpty()
        self.addCleanup(os.close, own)
        self.addCleanup(os.close, terminal)
        opens = f"import os; os.open({os.ttyname(terminal)!r}, os.O_RDWR | os.O_NOCTTY)"
        for script, starts in ((opens, False), ("import os; os.write(os.openpty()[0], b'x')", True)):
            with self.subTest(script=script):
                status = sandbox.run([sys.executable, "-c", script], PYTHON, stderr=subprocess.DEVNULL, cwd="/")
                self.assertEqual(status == 0, starts)

    def test_a_rule_holds_under_any_other_name(self):
        """What is protected inside a writable directory is not renamed or linked out of its rule."""
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            base = Path(directory).resolve()
            for name in ("open/in/hidden", "open/in/read", "beside"):
                (base / name).mkdir(parents=True)
                (base / name / "f").write_text("as it was")
            service = socket.socket(socket.AF_UNIX)
            self.addCleanup(service.close)
            service.bind(str(base / "open/in/service"))
            service.listen()
            script = (
                "import os, socket, sys\n"
                "def tries(does, *names):\n"
                "    try: does(*names); return True\n"
                "    except OSError: return False\n"
                "def reaches(path): socket.socket(socket.AF_UNIX).connect(path)\n"
                "def writes(path): open(path, 'w').write('changed')\n"
                "found = []\n"
                # Every name that each of them could get, and then every use of that name.
                "tries(os.rename, 'in', 'moved')\n"
                "for at in ('in', 'moved'):\n"
                "    tries(os.rename, at + '/service', 'service')\n"
                "    for number, name in enumerate((at + '/hidden/f', at + '/read/f', at + '/service', '../beside/f')):\n"
                "        tries(os.link, name, f'link{number}')\n"
                "for name in ('in/hidden/f', 'moved/hidden/f', 'link0'):\n"
                "    if tries(open, name): found.append('read ' + name)\n"
                "for name in ('in/hidden/f', 'in/read/f', 'moved/hidden/f', 'moved/read/f', '../beside/f',\n"
                "             'link0', 'link1', 'link3'):\n"
                "    if os.path.lexists(name) and tries(writes, name): found.append('wrote ' + name)\n"
                "for name in ('in/service', 'moved/service', 'service', 'link2'):\n"
                "    if tries(reaches, name): found.append('reached ' + name)\n"
                # macOS refuses the new name.  On Linux what is protected moves with its rule.
                "at = 'in' if os.path.isdir('in') else 'moved'\n"
                "writes(at + '/own'); os.rename(at + '/own', 'own')\n"
                "writes('found'); open('found', 'w').write(repr(found))\n"
            )
            status = sandbox.run(
                [sys.executable, "-c", script],
                {
                    **PYTHON, base / "open": sandbox.WRITE, base / "open/in/hidden": sandbox.HIDDEN,
                    base / "open/in/read": sandbox.READ,
                },
                network=True, cwd=base / "open",
            )
            self.assertEqual(status, 0)
            self.assertEqual((base / "open/found").read_text(), "[]")
            at = "open/in" if (base / "open/in").exists() else "open/moved"
            for name in (f"{at}/hidden", f"{at}/read", "beside"):
                self.assertEqual((base / name / "f").read_text(), "as it was")

    def test_a_command_ends_only_what_it_started(self):
        with tempfile.TemporaryDirectory() as directory:
            other = subprocess.Popen(["sleep", "30"])
            self.addCleanup(other.wait)
            self.addCleanup(other.kill)
            script = f"kill -9 {other.pid} 2>/dev/null; sleep 30 & kill $! && wait $!; test $? -gt 128"
            self.assertEqual(sandbox.run(["sh", "-c", script], {}, cwd=directory), 0)
            time.sleep(0.2)
            self.assertIsNone(other.poll())

    @unittest.skipUnless(sys.platform.startswith("linux"), "only bwrap covers a socket by a mount")
    def test_a_sandbox_that_cannot_be_set_up_is_no_status_of_the_command(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            # A socket that has just gone, where nothing can be made in its place.
            with (
                mock.patch.object(sandbox, "services", lambda: [base / "gone"]),
                self.assertRaises(sandbox.NotStarted),
            ):
                sandbox.run(["true"], {base: sandbox.READ}, stderr=subprocess.DEVNULL)

    @unittest.skipUnless(sys.platform == "darwin", "only macOS keeps settings by a service")
    def test_the_settings_of_an_application_are_not_written(self):
        name = f"qintegrability.test{os.getpid()}"

        def forget():
            # Only if the sandbox failed there is something, and `delete` leaves an empty file.
            if not subprocess.run(["defaults", "delete", name], capture_output=True).returncode:
                Path(f"~/Library/Preferences/{name}.plist").expanduser().unlink(missing_ok=True)

        self.addCleanup(forget)
        quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
        sandbox.run(["defaults", "write", name, "x", "1"], {}, **quiet)
        self.assertNotEqual(subprocess.run(["defaults", "read", name, "x"], **quiet).returncode, 0)

    @unittest.skipUnless(sys.platform == "darwin", "elsewhere the clipboard is a socket")
    def test_the_clipboard_is_out_of_reach(self):
        # Its status alone is looked at: what the user has copied is nobody's business.
        quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
        if subprocess.run(["pbpaste"], **quiet).returncode:
            self.skipTest("this session has no clipboard")
        self.assertNotEqual(sandbox.run(["pbpaste"], {}, cwd="/", **quiet), 0)

    @unittest.skipUnless(sys.platform == "darwin", "only macOS starts programs for others")
    def test_a_program_is_not_started_outside_the_sandbox(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            program = base / "P.app/Contents/MacOS/p"
            program.parent.mkdir(parents=True)
            program.write_text(f"#!/bin/sh\necho x > '{base / 'started'}'\n")
            program.chmod(0o755)
            (base / "P.app/Contents/Info.plist").write_text(
                '<plist version="1.0"><dict><key>CFBundleExecutable</key><string>p</string>'
                "<key>CFBundlePackageType</key><string>APPL</string>"
                "<key>LSBackgroundOnly</key><true/></dict></plist>"
            )
            status = sandbox.run(
                ["/usr/bin/open", "-g", "-n", base / "P.app"], {},
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            self.assertNotEqual(status, 0)
            time.sleep(1)
            self.assertFalse((base / "started").exists())


if __name__ == "__main__":
    unittest.main()

"""Tests of build.py that need no Lean.  Some read the project."""

import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import build
import judge
import sources
import tomllib
from test_sources import tree


class Environment(unittest.TestCase):
    def test_the_lakefile_keeps_options_and_requirements(self):
        written = tomllib.loads(build.lakefile())
        original = tomllib.loads((build.PROJECT / "lakefile.toml").read_text())
        self.assertEqual(written["name"], original["name"])
        self.assertEqual(written.get("leanOptions"), original.get("leanOptions"))
        self.assertEqual(written.get("require"), original.get("require"))
        self.assertEqual(
            [library["globs"] for library in written["lean_lib"]],
            [[f"{build.PACKAGE}.+"], ["Submission"]],
        )

    def test_the_challenge_is_the_one_the_verifier_builds(self):
        # verifier/check.py: the imports, `open Lean4QIntegrability`, then the theorem.  A
        # comment would move `sorry`, whose place is in the export.
        text = "import Lean4QIntegrability.Tasks.T\nopen Lean4QIntegrability\ntheorem submission : Tasks.T.s := by sorry\n"
        self.assertEqual(build.challenge("Lean4QIntegrability.Tasks.T", "Tasks.T.s"), text)
        given = build.template("Lean4QIntegrability.Tasks.T", "Tasks.T.s")
        self.assertTrue(given.endswith(text))
        self.assertIn(build.CANARY, given)

    def test_writing_drops_what_an_earlier_build_wrote_and_keeps_the_packages(self):
        p = build.PACKAGE
        directory, root = tree({f"{p}.Core.C": "def c := 1\n"})
        self.addCleanup(directory.cleanup)
        for name in ("lean-toolchain", "lake-manifest.json"):
            (root / name).write_text("{}\n")
        (root / "lakefile.toml").write_text(f'name = "{p}"\n')
        listing = {"project": {"commit": "0"}, "benchmark": {"commit": None}, "problems": [
            {"id": "A", "module": f"{p}.Tasks.T", "statement": "Tasks.T.s", "file": "Problems/A/Submission.lean"}
        ]}
        shared, own = sources.closure([f"{p}.Core.C"], root), {"A": {f"{p}.Tasks.T": "def t := 1\n"}}
        out = root / "out"
        for stale in ("Problems/Stale/Submission.lean", f"{p}/Core/Old.lean", ".lake/build/old", ".lake/packages/kept"):
            (out / stale).parent.mkdir(parents=True, exist_ok=True)
            (out / stale).write_text("")
        build.write_environment(out, listing, shared, own, root)
        self.assertEqual(
            sorted(str(path.relative_to(out)) for path in out.rglob("*") if path.is_file()),
            [
                ".lake/packages/kept", f"{p}/Core/C.lean", f"Problems/A/{p}/Tasks/T.lean",
                "Problems/A/Submission.lean", "README.md", "lake-manifest.json", "lakefile.toml",
                "lean-toolchain", "problems.json",
            ],
        )
        # Without packages of its own it takes those of the project, also in the place of a dead link.
        (root / ".lake/packages/mathlib").mkdir(parents=True)
        for before in (None, "gone"):
            fresh = root / f"fresh-{before}"
            if before:
                (fresh / ".lake").mkdir(parents=True)
                (fresh / ".lake/packages").symlink_to(root / before)
            build.write_environment(fresh, listing, shared, own, root)
            self.assertTrue((fresh / ".lake/packages/mathlib").is_dir())


class Prepared(unittest.TestCase):
    """With programs that are not Lean: what is exported is the file that states the problem."""

    def prepare(self, digest, lake="exit 0"):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            for name, text in {
                "lake": f'case "$1" in env) echo search ;; build) {lake} ;; esac', "lean": "touch $2",
                "leanexport": 'case "$LEAN_PATH" in /*:search) cat Challenge.lean ;; *) exit 1 ;; esac',
            }.items():
                build.write(base / "bin" / name, f"#!/bin/sh\n{text}\n")
                (base / "bin" / name).chmod(0o755)
            problem = {"id": "A", "module": "M", "statement": "s", "statement_sha256": digest}
            with (
                mock.patch.object(build, "exported", lambda: (base / "bin", ["submission"])),
                mock.patch.object(build, "lake", lambda: base / "bin/lake"),
            ):
                return build.prepare(base, problem)

    def test_a_workspace_must_state_what_was_verified(self):
        stated = sources.digest(build.challenge("M", "s").encode())
        self.assertEqual(self.prepare(stated)[1:], (["submission"], "search"))
        with self.assertRaisesRegex(ValueError, "does not state what its receipt names"):
            self.prepare("another")

    def test_a_workspace_that_does_not_build_is_an_error_that_says_why(self):
        with self.assertRaisesRegex(ValueError, "A is not in order: lake says\nno such module"):
            self.prepare("0", lake="echo no such module; exit 1")


class LeftOut(unittest.TestCase):
    targets = [
        {"id": "a", "kind": "claim", "model": "M", "condition": "free"},
        {"id": "b", "kind": "claim", "model": "M", "condition": "general"},
        {"id": "c", "kind": "claim", "model": "N", "condition": "free"},
        {"id": "d", "kind": "covers"},
    ]

    def read(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "excluded.toml"
            path.write_text(text)
            return build.left_out(self.targets, path)

    def test_an_entry_leaves_out_what_agrees_with_all_its_fields(self):
        found = self.read(
            '[[exclude]]\nmodel = "M"\ncondition = "free"\nreason = "trivial"\n'
            '[[exclude]]\nkind = ["covers"]\nreason = "no model"\n'
        )
        self.assertEqual(found, {"a": "trivial", "d": "no model"})
        self.assertEqual(self.read(""), {})

    def test_an_entry_that_leaves_out_nothing_or_says_no_reason_is_an_error(self):
        for text, why in (
            ('[[exclude]]\nkind = "cover"\nreason = "r"', "no generated proposition has kind = 'cover'"),
            ('[[exclude]]\nkind = ["covers", "typo"]\nreason = "r"', "'typo'"),
            ('[[exclude]]\nmodle = "M"\nreason = "r"', "modle"),
            ('[[exclude]]\nmodel = "N"\ncondition = "general"\nreason = "r"', "agrees with no"),
            ('[[exclude]]\nkind = "covers"', "needs a reason"), ('[[exclude]]\nreason = "r"', "a field to choose by"),
            ('[[exclud]]\nkind = "covers"', "unknown table"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, why):
                self.read(text)

    def test_the_entries_of_this_repository_agree_with_the_targets_of_the_project(self):
        targets = [build.described(name, entry) for name, entry in build.generated().items()]
        out = build.left_out(targets)
        kinds = {target["kind"] for target in targets if target["id"] not in out}
        self.assertEqual(kinds, {"claim", "implies", "excludes"})


class Checkouts(unittest.TestCase):
    def test_every_worktree_and_the_history_are_found_once(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory).resolve()
            git = lambda *args, cwd: subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                cwd=cwd, check=True, capture_output=True,
            )
            main, inner, outer = base / "main", base / "main/trees/inner", base / "outer"
            main.mkdir()
            git("init", cwd=main)
            git("commit", "--allow-empty", "-m", "first", cwd=main)
            git("worktree", "add", "--detach", str(inner), cwd=main)
            git("worktree", "add", "--detach", str(outer), cwd=main)
            # The inner worktree and the history lie in the main one and are hidden with it.
            for root in (main, inner, outer):
                with self.subTest(root=root.name):
                    self.assertEqual(build.checkouts(root), [main, outer])

    def test_a_git_that_fails_is_not_taken_for_an_answer(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / ".git").mkdir()
            with self.assertRaisesRegex(ValueError, "git does not say which checkouts"):
                build.checkouts(root)

    def test_a_directory_without_history_is_its_own_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            self.assertEqual(build.checkouts(root), [root])


class Dates(unittest.TestCase):
    def test_a_proof_is_dated_by_its_merge_into_main_and_not_into_a_branch(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()

            def git(*args, day="2026-01-01"):
                stamp = f"{day}T12:00:00+0000"
                subprocess.run(
                    ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=root,
                    check=True, capture_output=True,
                    env=dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp),
                )

            def receipt(name, day):
                (root / "catalog/results").mkdir(parents=True, exist_ok=True)
                (root / f"catalog/results/{name}.json").write_text("{}")
                git("add", ".")
                git("commit", "-m", name, day=day)

            git("init", "-b", "main")
            receipt("first", "2026-01-01")
            git("checkout", "-b", "branch")
            receipt("own", "2026-01-02")
            git("checkout", "main")
            receipt("second", "2026-01-03")
            git("checkout", "branch")
            git("merge", "--no-ff", "-m", "merge main", "main", day="2026-02-01")
            self.assertEqual(
                build.first_verified(root),
                {"first": "2026-01-01", "second": "2026-01-03", "own": "2026-01-02"},
            )


    def test_a_record_that_was_renamed_keeps_its_day(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            results = root / "catalog/results"
            results.mkdir(parents=True)

            def commit(day):
                stamp = f"{day}T12:00:00+0000"
                for args in (("add", "-A"), ("commit", "-m", "c")):
                    subprocess.run(
                        ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=root,
                        check=True, capture_output=True,
                        env=dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp),
                    )

            subprocess.run(["git", "init", "-b", "main"], cwd=root, check=True, capture_output=True)
            (results / "before.json").write_text("one\ntwo\nthree\nfour\n")
            commit("2026-01-01")
            (results / "before.json").rename(results / "after.json")
            (results / "after.json").write_text("one\ntwo\nthree\nfive\n")
            commit("2026-02-01")
            (results / "new.json").write_text("something else\n")
            commit("2026-03-01")
            days = build.first_verified(root)
            self.assertEqual((days["after"], days["new"]), ("2026-01-01", "2026-03-01"))


class Workspace(unittest.TestCase):
    def setUp(self):
        p = build.PACKAGE
        self.directory, root = tree({f"{p}.Core.C": "def c := 1\n"})
        self.addCleanup(self.directory.cleanup)
        self.environment = root
        for name in build.CONFIGURATION:
            (root / name).write_text("{}\n")
        self.problem = {"id": "A", "module": f"{p}.Tasks.T", "statement": "Tasks.T.s"}
        for path, text in {
            f"Problems/A/{p}/Tasks/T.lean": "def t := 1\n", f"Problems/B/{p}/Tasks/Other.lean": "def o := 1\n",
            "Problems/A/Submission.lean": build.template(f"{p}.Tasks.T", "Tasks.T.s"),
            "Problems/B/Submission.lean": "", "problems.json": "{}", ".lake/packages/mathlib/x": "",
            f".lake/build/lib/lean/{p}/Core/C.olean": "built",
        }.items():
            build.write(root / path, text)

    def test_a_workspace_holds_one_problem_and_shares_only_the_packages(self):
        p, workspace = build.PACKAGE, self.environment / "w"
        build.write_workspace(workspace, self.environment, self.problem)
        self.assertEqual(
            sorted(str(path.relative_to(workspace)) for path in workspace.rglob("*") if path.is_file()),
            [
                f".lake/build/lib/lean/{p}/Core/C.olean", f"{p}/Core/C.lean", f"{p}/Tasks/T.lean",
                "README.md", "Submission.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
            ],
        )
        self.assertIn("theorem submission : Tasks.T.s := by sorry", (workspace / "Submission.lean").read_text())
        self.assertIn(f"which is defined in `{p}/Tasks/T.lean`", (workspace / "README.md").read_text())
        self.assertTrue((workspace / "Submission").is_dir())
        self.assertTrue((workspace / ".lake/packages").is_symlink())
        self.assertFalse((workspace / ".lake/build").is_symlink())

    def test_a_problem_that_passed_is_checked_again_only_after_a_change(self):
        listed = [{**self.problem, "id": name, "statement_sha256": "0"} for name in "AB"]
        said = io.StringIO()

        def check(passed=(), broken=""):
            tried = []

            def prepare(workspace, problem):
                tried.append(problem["id"])
                if problem["id"] == broken:
                    raise ValueError("cut wrongly")

            with (
                mock.patch.object(build, "prepare", prepare), mock.patch.object(build, "lake", lambda: "true"),
                contextlib.redirect_stdout(said),
            ):
                return tried, *build.check(self.environment, listed, 1, passed)

        tried, passed, faults = check(broken="B")
        self.assertEqual((tried, len(passed), faults), (["A", "B"], 1, {"B": "cut wrongly"}))
        tried, passed, faults = check(passed)
        self.assertEqual((tried, len(passed), faults), (["B"], 2, {}))
        self.assertEqual(check(passed)[0], [])
        # A definition of one of them, and one that both of them get.
        p = build.PACKAGE
        for path, again in ((f"Problems/A/{p}/Tasks/T.lean", ["A"]), (f"{p}/Core/C.lean", ["A", "B"])):
            (self.environment / path).write_text("def changed := 1\n")
            self.assertEqual(check(passed)[0], again)
            passed = check(passed)[1]
        # Nothing of the check stays.
        self.assertEqual(sorted(path.name for path in (self.environment / ".lake").iterdir()), ["build", "packages"])

    def problems(self, targets, files, used):
        """What the build lists for these generated targets, whose statements use these declarations."""
        directory, root = tree(files)
        self.addCleanup(directory.cleanup)
        for name, receipt in used.items():
            build.write(root / f"catalog/results/{name}.json", '{"status": "verified", "challenge_sha256": "%s"}' % name)
        declared = frozenset(place for places in used.values() for place in places)
        found = sources.Uses(declared, {name: frozenset(places) for name, places in used.items()})
        routes = {"T": [["U"], ["Unproved", "U"]], "U": [["Unproved"]]}
        with (
            mock.patch.object(build, "generated", lambda _: targets),
            mock.patch.object(build, "implications", lambda _: routes),
            mock.patch.object(build, "left_out", lambda _: {"Trivial": "r"}),
            mock.patch.object(sources, "uses", lambda *_: found),
        ):
            return build.problems(root)

    def test_a_problem_is_a_verified_target_that_is_not_left_out(self):
        p = build.PACKAGE
        targets = {
            name: {"module": f"{p}.Tasks.{name}", "statement": "s", "proof_modules": [f"{p}.Results.R"]}
            for name in ("Trivial", "T", "U", "Unproved")
        }
        core = (f"{p}.Core.C", 1, 1)
        listed, shared, own = self.problems(
            targets,
            {
                f"{p}.Tasks.T": "def t := 1\n", f"{p}.Tasks.U": f"import {p}.Core.C\ndef u := 1\n",
                f"{p}.Core.C": "def c := 1\ntheorem used : True := trivial\n", f"{p}.Core.Beyond": "-- a lemma\n",
                f"{p}.Results.R": f"import {p}.Tasks.T\nimport {p}.Core.C\nimport {p}.Core.Beyond\n",
            },
            {"T": [(f"{p}.Tasks.T", 1, 1), core], "U": [(f"{p}.Tasks.U", 2, 2), core], "Trivial": [core]},
        )
        self.assertEqual([problem["id"] for problem in listed], ["T", "U"])
        self.assertEqual(list(shared), [f"{p}.Core.C"])
        self.assertEqual({name: list(files) for name, files in own.items()}, {"T": [f"{p}.Tasks.T"], "U": [f"{p}.Tasks.U"]})
        # Only what follows from verified targets is said to follow.
        self.assertEqual([problem.get("implied_by") for problem in listed], [[["U"]], None])
        self.assertEqual([problem["statement_sha256"] for problem in listed], ["T", "U"])
        # `Core.C` is given.  `Core.Beyond` and the result are not, and U lacks `Tasks.T` too.
        self.assertEqual([problem["reference_lines"] for problem in listed], [3 + 1, 3 + 1 + 1])

    def test_the_judge_reads_only_the_lean_files_of_a_solution(self):
        solution = self.environment / "s"
        (solution / "Submission/Deep").mkdir(parents=True)
        (solution / "Submission.lean").write_text("theorem submission : True := trivial\n")
        (solution / "Submission/Deep/H.lean").write_text("-- helper\n")
        (solution / "Submission/notes.txt").write_text("not Lean\n")
        (solution / "lakefile.toml").write_text("# not the judge's\n")
        (solution / "Submission/Linked.lean").symlink_to(self.environment / "lakefile.toml")
        files = judge.solution_files(solution)
        self.assertEqual(
            sorted(map(str, files)), ["Submission.lean", "Submission/Deep/H.lean"]
        )
        single = judge.solution_files(solution / "Submission/Deep/H.lean")
        self.assertEqual(list(map(str, single)), ["Submission.lean"])
        self.assertNotEqual(judge.solution_digest(files), judge.solution_digest(single))


class Refusal(unittest.TestCase):
    """The verifier exits with 1 whether the solution or the project is at fault."""

    failed = "Traceback\nsubprocess.CalledProcessError: Command '{}' returned non-zero exit status 1.\n"

    def test_a_command_that_read_the_solution_refused_it(self):
        for command in (
            "['lean', '--run', 'Compare.lean', '/t/Challenge.ndjson', '/t/submitted.ndjson']",
            "[PosixPath('/bin/leanchecker'), '--from-export', PosixPath('/t/submitted.ndjson')]",
        ):
            self.assertTrue(judge.refused(self.failed.format(command)))

    def test_any_other_failure_is_not_the_solution_s(self):
        for text in (
            self.failed.format("['python3', 'tasks/generate.py', '--check']"),
            self.failed.format("['lean', '-o', 'Challenge.olean', 'Challenge.lean']"),
            "ValueError: verifier/targets.toml is no longer read\n",
            "",
        ):
            self.assertFalse(judge.refused(text))

    def test_a_verifier_that_was_killed_refused_nothing(self):
        died = "subprocess.CalledProcessError: Command '['leanchecker', '/t/submitted.ndjson']' died with {}.\n"
        with self.assertRaises(subprocess.CalledProcessError) as killed:
            subprocess.run(["sh", "-c", "kill -9 $$"], check=True)
        self.assertIn(judge.KILLED, str(killed.exception))
        self.assertFalse(judge.refused(died.format("<Signals.SIGKILL: 9>")))
        # A proof on which the checker breaks down is not accepted.
        self.assertTrue(judge.refused(died.format("<Signals.SIGABRT: 6>")))

    def test_the_verifier_still_keeps_the_export_under_this_name(self):
        text = (build.PROJECT / "verifier/check.py").read_text()
        self.assertIn(f'solution = work / "{judge.SUBMITTED}"', text)
        self.assertIn('run([*compare, challenge, solution]', text)
        self.assertIn('"--from-export", solution]', text)


class Asked(unittest.TestCase):
    """What the project is asked for may change with any commit of it, and no one there looks here."""

    def test_a_script_of_the_project_that_changed_is_named_and_not_a_traceback(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            build.write(root / "tasks/generate.py", "raise SystemExit('no such option: --list')\n")
            with self.assertRaisesRegex(ValueError, "(?s)which propositions it states: no such option.*has to follow"):
                build.generated(root)
            build.write(root / "tasks/generate.py", "")
            with self.assertRaisesRegex(ValueError, "follow from others: .*no attribute 'proof_search'"):
                build.implications(root)


class Output(unittest.TestCase):
    def test_what_a_tool_wrote_is_read_whatever_its_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "log"
            log.write_bytes(b"x" * judge.READ_LIMIT + "error: \u27e8".encode()[:-1])
            text = judge.output(log)
        self.assertLessEqual(len(text), judge.READ_LIMIT)
        self.assertIn("error: ", text)


class Reason(unittest.TestCase):
    def test_the_verifier_is_quoted_before_a_compiler(self):
        text = "Challenge.lean:3:8: warning: uses sorry\nuncaught exception: Illegal axiom detected: 'sorryAx'\nTraceback\n"
        self.assertEqual(judge.reason(text), "Illegal axiom detected: 'sorryAx'")
        self.assertEqual(judge.reason("S.lean:1:0: error: unknown module\n"), "unknown module")
        self.assertIsNone(judge.reason("nothing to say\n"))

    def test_a_proof_that_only_the_kernel_refuses_has_a_reason_too(self):
        text = "subprocess.CalledProcessError: Command '['leanchecker', '--from-export', '/t/submitted.ndjson']' returned 1.\n"
        self.assertEqual(judge.reason(text), "leanchecker does not accept the proof")

    def test_a_theorem_that_is_not_public_is_named_as_the_reason(self):
        text = "PANIC at LeanExport.dumpConstant: Constant submission not found in environment.\nbacktrace:\n"
        self.assertIn("public theorem submission", judge.reason(text))
        for told in (build.README, build.WORKSPACE_README):
            self.assertIn("`public theorem submission`", told)


if __name__ == "__main__":
    unittest.main()

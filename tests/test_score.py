"""Tests of the records of a run and of their totals."""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import judge
import records
import sandbox
import score

PROBLEMS = {
    "a": {"id": "a", "kind": "specialization", "first_verified": "2026-12-09"},
    "b": {
        "id": "b", "kind": "claim", "expectation": "holds", "first_verified": "2026-12-15",
        "model": "M", "criterion": "C", "implied_by": [["a", "c"]],
    },
    "c": {
        "id": "c", "kind": "claim", "expectation": "fails", "first_verified": None, "model": "M", "criterion": "D",
    },
}


def totals(entries, planned=None, **options):
    """The summary of a run that planned the trials of these records, unless it is said which."""
    planned = planned or [(made["id"], made["trial"]) for made in entries]
    return score.summarize(entries, PROBLEMS, planned, **options)


def entry(problem, trial, outcome, seconds=10.0, tokens=(100, 10), **more):
    usage = {"tokens": dict.fromkeys(records.TOKENS), "cost_usd": None, "model": None}
    if tokens:
        usage["tokens"].update(input=tokens[0], output=tokens[1])
    fields = {"outcome": outcome, "stage": None, "reason": None}
    made = records.record(
        {"id": problem, "statement_sha256": "0"}, trial, fields, usage, seconds=seconds, timed_out=False
    )
    made.update(more)
    return made


class Usage(unittest.TestCase):
    def read(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "usage.json"
            if text is not None:
                path.write_text(text)
            return records.read_usage(path)

    def test_a_missing_or_broken_report_is_unknown_not_zero(self):
        for text in (None, "not json", "[1, 2]"):
            with self.subTest(text=text):
                usage = self.read(text)
                self.assertEqual(set(usage["tokens"].values()), {None})
                self.assertIsNone(usage["cost_usd"])

    def test_only_counts_are_taken(self):
        usage = self.read(json.dumps({
            "model": "m", "input_tokens": 5, "output_tokens": "many", "cache_read_tokens": -1,
            "reasoning_tokens": True, "cost_usd": 0.5, "seconds": 12,
        }))
        self.assertEqual(usage["tokens"], {
            "input": 5, "output": None, "cache_read": None, "cache_write": None, "reasoning": None,
        })
        self.assertEqual((usage["cost_usd"], usage["model"], usage["seconds"]), (0.5, "m", 12.0))

    def test_what_json_reads_and_is_no_number_is_unknown(self):
        for value in ("NaN", "Infinity", "-Infinity", "1e999"):
            with self.subTest(value=value):
                usage = self.read(f'{{"input_tokens": {value}, "cost_usd": {value}}}')
                self.assertIsNone(usage["tokens"]["input"])
                self.assertIsNone(usage["cost_usd"])
        self.assertIsNone(self.read("[" * 200000)["model"])


class Records(unittest.TestCase):
    def test_a_record_that_was_cut_off_is_none_and_spoils_no_later_one(self):
        with tempfile.TemporaryDirectory() as directory:
            run = Path(directory)
            records.append(run, entry("a", 1, "solved"))
            whole = (run / "results.jsonl").read_text()
            (run / "results.jsonl").write_text(whole + whole[:40])
            records.append(run, entry("b", 1, "solved"))
            with contextlib.redirect_stderr(io.StringIO()) as said:
                self.assertEqual([made["id"] for made in records.load(run)], ["a", "b"])
            self.assertIn("line 2 is no record", said.getvalue())
            # What is JSON and no record of a trial is left out too.
            with (run / "results.jsonl").open("a") as results:
                results.write('{"id": "c"}\n7\n')
            with contextlib.redirect_stderr(io.StringIO()) as said:
                self.assertEqual([made["id"] for made in records.load(run)], ["a", "b"])
            self.assertIn("line 5 is no record", said.getvalue())


class Summary(unittest.TestCase):
    def test_a_problem_counts_one_or_zero_and_an_error_neither(self):
        summary = totals(
            [entry("a", 1, "solved", 30.0), entry("b", 1, "unsolved", 50.0), entry("c", 1, "error", None)]
        )
        self.assertEqual((summary["solved"], summary["trials"], summary["errors"]), (1, 2, 1))
        # The error is still to be run again, so there is no share yet.
        self.assertEqual((summary["unfinished"], summary["solved_share"]), (1, None))
        again = totals([entry("a", 1, "solved"), entry("b", 1, "unsolved")])
        self.assertEqual((again["unfinished"], again["solved_share"]), (0, 0.5))
        self.assertEqual(summary["seconds"], {"total": 80.0, "median_solved": 30.0, "trials_without": 0, "self_reported": False})
        self.assertEqual(summary["by_type"]["specialization"], {"trials": 1, "solved": 1})

    def test_a_later_record_of_a_trial_replaces_the_earlier_one(self):
        summary = totals([entry("a", 1, "error"), entry("a", 1, "solved")])
        self.assertEqual((summary["solved"], summary["errors"]), (1, 0))

    def test_the_totals_are_also_given_by_model_criterion_and_origin(self):
        summary = totals([entry("a", 1, "solved"), entry("b", 1, "solved"), entry("c", 1, "unsolved")])
        of = lambda solved, trials: {"trials": trials, "solved": solved}
        # A relation between criteria is about no one model and no one criterion.
        self.assertEqual(summary["by_model"], {"M": of(1, 2)})
        self.assertEqual(summary["by_criterion"], {"C": of(1, 1), "D": of(0, 1)})
        self.assertEqual(summary["by_origin"], {"a route from others is known": of(1, 1), "no route is known": of(1, 2)})
        self.assertRegex(score.report(summary), r"(?m)^  model +M +1 of 2$")

    def test_a_record_that_was_replaced_is_counted_as_such(self):
        summary = totals([entry("a", 1, "unsolved"), entry("a", 1, "solved"), entry("b", 1, "solved")])
        self.assertEqual(summary["replaced"], 1)
        self.assertIn("1 earlier record of these trials replaced", score.report(summary))
        self.assertNotIn("again", score.report(totals([entry("a", 1, "solved")])))

    def test_a_part_of_a_run_has_no_share_and_says_so(self):
        planned = records.planned(PROBLEMS, 1)
        summary = totals([entry("a", 1, "solved")], planned)
        self.assertEqual((summary["planned"], summary["unfinished"], summary["solved"]), (3, 2, 1))
        self.assertIsNone(summary["solved_share"])
        report = score.report(summary)
        self.assertIn("INCOMPLETE 2 of 3 planned trials", report)
        self.assertNotIn("%", report)

    def test_a_trial_that_was_not_planned_does_not_count(self):
        summary = totals([entry("a", 1, "unsolved"), entry("a", 2, "solved")], [("a", 1)])
        self.assertEqual((summary["trials"], summary["solved"], summary["solved_share"]), (1, 0, 0.0))

    def test_trials_give_a_mean_and_never_a_best_of(self):
        entries = [
            entry("a", 1, "solved"), entry("b", 1, "unsolved"),
            entry("a", 2, "unsolved"), entry("b", 2, "unsolved"),
        ]
        summary = totals(entries)
        self.assertEqual(summary["solved_share"], 0.25)
        self.assertAlmostEqual(summary["solved_share_sem"], 0.25)
        self.assertEqual(summary["solved_in_any_trial"], 1)

    def test_tokens_that_were_not_reported_are_counted_as_missing(self):
        entries = [entry("a", 1, "solved", tokens=(100, 10)), entry("b", 1, "unsolved", tokens=None)]
        tokens = totals(entries)["tokens"]
        self.assertEqual((tokens["total"], tokens["median_solved"], tokens["trials_without"]), (110, 110, 1))
        none = totals([entry("b", 1, "unsolved", tokens=None)])["tokens"]
        self.assertIsNone(none["total"])

    def test_a_time_that_was_not_reported_is_unknown_and_not_zero(self):
        summary = totals([entry("a", 1, "solved", seconds=None, self_reported=["seconds"])])
        self.assertEqual((summary["seconds"]["total"], summary["seconds"]["trials_without"]), (None, 1))
        self.assertIn("time       unknown in all", score.report(summary))

    def test_since_takes_a_day_and_nothing_else(self):
        self.assertEqual(score.day("2026-12-09"), "2026-12-09")
        self.assertEqual(score.day("20261209"), "2026-12-09")
        for text in ("2026-12-9", "01-01-2030", "12/01/2026", "tomorrow", ""):
            with self.subTest(text=text), self.assertRaises(ValueError):
                score.day(text)

    def test_since_drops_older_and_undated_problems(self):
        entries = [entry("a", 1, "solved"), entry("b", 1, "solved"), entry("c", 1, "solved")]
        summary = totals(entries, since="2026-12-10")
        self.assertEqual((summary["problems"], summary["solved"]), (1, 1))
        self.assertEqual((summary["planned"], summary["solved_share"]), (1, 1.0))

    def test_the_report_of_an_empty_run_can_be_written(self):
        self.assertIn("0 of 0 trials", score.report(totals([])))


class Elsewhere(unittest.TestCase):
    """Solutions that run.py did not make, judged and judged again by a judge that is not Lean."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        base = Path(directory.name).resolve()
        self.run, self.environment = base / "run", base / "environment"
        self.environment.mkdir()
        self.run.mkdir()
        self.listing = {"canary": "", "benchmark": {"commit": "b", "dirty": False}, "project": {"commit": "c", "dirty": False}, "problems": [
            {**problem, "module": "M", "statement": "s", "statement_sha256": "0", "reference_lines": 1}
            for problem in PROBLEMS.values()
        ]}
        self.list()
        for patch in (
            mock.patch.object(judge, "judge", self.judge),
            mock.patch.object(judge, "preflight", lambda *_, **__: None),
            mock.patch.object(sandbox, "end_with_this_script", lambda: None),
        ):
            patch.start()
            self.addCleanup(patch.stop)

        (self.environment / "lakefile.toml").write_text("")

    def list(self):
        (self.environment / "problems.json").write_text(json.dumps(self.listing))

    def judge(self, target, solution, environment, **_):
        text = (solution / "Submission.lean").read_text()
        return {
            "verdict": "verified" if text.startswith("good") else "rejected", "stage": None,
            "solution_sha256": text,
        }

    def solution(self, name, text="good"):
        (self.run / "solutions" / name).mkdir(parents=True, exist_ok=True)
        if text:
            (self.run / "solutions" / name / "Submission.lean").write_text(text)

    def score(self, *arguments, run=None):
        """The exit status of score.py, and what it prints."""
        said, status = io.StringIO(), 0
        arguments = ["score.py", str(run or self.run), *arguments, "--no-sandbox", "--environment", str(self.environment)]
        with (
            mock.patch.object(sys, "argv", arguments), contextlib.redirect_stdout(said),
            contextlib.redirect_stderr(said),
        ):
            try:
                score.main()
            except SystemExit as left:
                status = left.code
                if isinstance(status, str):
                    said.write(status)
                    status = 1
        return status, said.getvalue()

    def outcomes(self):
        return {(made["id"], made["trial"]): made["outcome"] for made in records.load(self.run)}

    def test_only_planned_trials_are_judged(self):
        for name in ("a/1", "a/2", "a/01", "b/1", "nowhere/1"):
            self.solution(name)
        self.solution("b/1", "bad")
        _, said = self.score("--judge", "--network", "model-api")
        self.assertEqual(self.outcomes(), {("a", 1): "solved", ("b", 1): "unsolved"})
        self.assertEqual(len(records.load(self.run)), 2)
        for skipped in ("a/2", "a/01", "nowhere/1"):
            self.assertIn(f"{skipped}: not a trial that this run plans", said)
        # No solution to `c` was handed in, and the run says it was tried.
        self.assertIn("INCOMPLETE 1 of 3 planned trials", said)
        self.assertIn("problems   3 of 3\n", said)

    def test_the_commit_that_judged_is_told_from_that_of_the_problems(self):
        self.solution("a/1")
        with mock.patch.object(records, "commits", lambda: {"benchmark": "b", "project": "later"}):
            said = self.score("--judge", "--network", "none", "--ids", "a")[1]
        self.assertRegex(said, r"(?m)^benchmark  b.*\nproject    c.*\n           judged at later$")
        self.assertIn("problems   1 of 3, chosen by name", said)
        self.assertEqual(records.load(self.run)[0]["phases"]["judge"]["project"], "later")

    def test_an_empty_directory_is_an_attempt_that_found_nothing(self):
        self.solution("a/1", None)
        self.score("--judge", "--network", "none", "--ids", "a")
        made, = records.load(self.run)
        self.assertEqual((made["outcome"], made["stage"], made["seconds"]), ("unsolved", "no_submission", None))

    def test_what_run_py_measured_is_kept(self):
        self.solution("a/1")
        problem = self.listing["problems"][0]
        measured = {"seconds": 7.0, "timed_out": True, "prover": {"exit_status": None}}
        records.keep_measured(self.run / "logs/a/1", problem, measured)
        self.score("--judge", "--network", "none", "--ids", "a")
        made, = records.load(self.run)
        self.assertEqual((made["seconds"], made["timed_out"]), (7.0, True))
        self.assertNotIn("seconds", made["self_reported"])

    def test_a_later_judge_does_not_change_what_the_run_says_of_itself(self):
        self.solution("a/1")
        first = ("--judge", "--network", "model-api", "--model", "m", "--ids", "a")
        self.assertEqual(self.score(*first)[0], 0)
        written = (self.run / "run.json").read_text()
        # The same again, or nothing of it, is no contradiction.
        for repeated in (first, ("--judge",)):
            self.assertEqual(self.score(*repeated)[0], 0)
        for option, said in (
            (("--network", "none"), "--network"), (("--trials", "2"), "--trials"),
            (("--model", "other"), "--model"), (("--harness", "h"), "--harness"),
            (("--timeout", "5"), "--timeout"), (("--ids", "b"), "the chosen problems"),
        ):
            with self.subTest(option=option):
                status, text = self.score("--judge", *option)
                self.assertEqual(status, 1)
                self.assertIn(f"says otherwise of {said}", text)
        self.listing["project"]["commit"] = "another"
        self.list()
        self.assertIn("the commit of the project, which must be c", self.score("--judge")[1])
        self.listing["project"]["commit"] = "c"
        self.listing["problems"][0]["statement_sha256"] = "1"
        self.list()
        self.assertIn("the statement of a", self.score("--judge")[1])
        self.assertEqual((self.run / "run.json").read_text(), written)

    def test_a_run_is_confirmed_only_if_every_result_was_checked(self):
        self.solution("a/1")
        self.solution("b/1", "bad")
        self.solution("c/1", None)
        self.score("--judge", "--network", "none")
        status, said = self.score("--rejudge")
        self.assertEqual(status, 0, said)
        self.assertIn("3 of 3 recorded results confirmed", said)
        # Another solution, though it is a good one too.
        self.solution("a/1", "good as well")
        status, said = self.score("--rejudge")
        self.assertEqual(status, 1)
        self.assertIn("a trial 1: recorded solved, the solution is not the one that was judged", said)
        self.assertIn("2 of 3 recorded results confirmed", said)
        self.solution("a/1", "good")
        self.solution("b/1", "good")
        self.assertIn("b trial 1: recorded unsolved, now solved", self.score("--rejudge")[1])
        self.solution("b/1", "bad")
        self.listing["problems"][0]["statement_sha256"] = "1"
        del self.listing["problems"][1]
        self.list()
        status, said = self.score("--rejudge")
        self.assertEqual(status, 1)
        self.assertIn("a trial 1: recorded solved, the environment states the problem in another version", said)
        self.assertIn("b trial 1: recorded unsolved, the environment lacks the problem", said)

    def test_an_option_that_would_be_ignored_is_refused(self):
        self.solution("a/1")
        self.score("--judge", "--network", "none", "--ids", "a")
        for more, why in (
            (("--rejudge", "--judge"), "not allowed with"), (("--rejudge", "--trials", "2"), "--trials does nothing here"),
            (("--model", "m"), "--environment, --model, --no-sandbox does nothing here"),
        ):
            with self.subTest(more=more):
                status, said = self.score(*more)
                self.assertEqual(status, 2)
                self.assertIn(why, said)

    def test_a_run_that_this_script_cannot_read_is_said_to_be_one(self):
        self.solution("a/1")
        self.score("--judge", "--network", "none", "--ids", "a")
        path = self.run / "run.json"
        info = json.loads(path.read_text())
        self.assertIsNone(info["prover_readable"])
        for text, why in (("{", "cannot be read"), (json.dumps({**info, "schema_version": 9}), "has the format 9")):
            path.write_text(text)
            status, said = self.score("--rejudge")
            self.assertEqual(status, 1)
            self.assertIn(why, said)

    def test_a_run_without_a_sandbox_is_judged_on_without_one(self):
        self.solution("a/1")
        self.score("--judge", "--network", "none", "--ids", "a")
        info = json.loads((self.run / "run.json").read_text())
        (self.run / "run.json").write_text(json.dumps({**info, "judge_sandboxed": True}))
        self.assertIn("says otherwise of --no-sandbox. ", self.score("--judge")[1])

    def test_a_directory_that_is_no_run_is_not_confirmed(self):
        self.assertEqual(self.score("--rejudge", run=self.run / "typo")[0], 2)
        status, said = self.score("--rejudge")
        self.assertEqual(status, 1)
        self.assertIn("holds no run.json", said)


if __name__ == "__main__":
    unittest.main()

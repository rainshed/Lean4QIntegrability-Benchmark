"""Tests of how the problems of a run are chosen."""

import argparse
import unittest

import selection


def problem(name, kind, lines, expectation=None):
    entry = {"id": name, "kind": kind, "reference_lines": lines}
    if expectation:
        entry["expectation"] = expectation
    return entry


PROBLEMS = [
    problem("holds-long", "claim", 900, "holds"),
    problem("holds-short", "claim", 400, "holds"),
    problem("fails", "claim", 800, "fails"),
    problem("outside", "claim", 90, "not_applicable"),
    problem("special-b", "specialization", 23),
    problem("special-a", "specialization", 23),
    problem("covers", "covers", 29000),
]


def chosen(*args):
    cli = argparse.ArgumentParser()
    selection.add_arguments(cli)
    return selection.criteria(cli.parse_args(args))


class Selection(unittest.TestCase):
    def test_smoke_takes_the_shortest_of_each_type_and_no_long_one(self):
        ids = [entry["id"] for entry in selection.select(PROBLEMS, chosen("--smoke"))]
        self.assertEqual(ids, ["special-a", "outside", "holds-short", "fails"])

    def test_a_range_of_lengths_includes_both_ends(self):
        ids = [
            entry["id"]
            for entry in selection.select(PROBLEMS, chosen("--min-lines", "90", "--max-lines", "800"))
        ]
        self.assertEqual(ids, ["outside", "holds-short", "fails"])

    def test_ids_and_a_range_combine(self):
        picked = chosen("--ids", "fails", "covers", "--max-lines", "1000")
        self.assertEqual([entry["id"] for entry in selection.select(PROBLEMS, picked)], ["fails"])

    def test_without_a_criterion_every_problem_is_chosen(self):
        self.assertEqual(len(selection.select(PROBLEMS, chosen())), len(PROBLEMS))

    def test_an_unknown_id_is_refused(self):
        with self.assertRaises(ValueError):
            selection.select(PROBLEMS, chosen("--ids", "nowhere"))

    def test_a_list_of_ids_that_cannot_be_read_is_refused(self):
        with self.assertRaisesRegex(ValueError, "--ids-file cannot be read"):
            chosen("--ids-file", "/no/such/file")

    def test_a_part_of_the_problems_is_called_one(self):
        for chosen, words in (
            ({}, "2 of 9"), ({"smoke": True}, "2 of 9, the smoke set"),
            ({"ids": ["a", "b"], "max_lines": 7}, "2 of 9, chosen by name, of at most 7 lines"),
        ):
            selected = {**selection.NONE_CHOSEN, **chosen, "problems": ["a", "b"]}
            self.assertEqual(selection.describe(selected, 9), words)

    def test_smoke_stands_alone(self):
        with self.assertRaises(ValueError):
            chosen("--smoke", "--max-lines", "100")


if __name__ == "__main__":
    unittest.main()

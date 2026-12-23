"""Tests of how the sources of a problem are read and cut, without Lean."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import sources

P = sources.PACKAGE


def tree(files):
    """A temporary package: {module: source}."""
    directory = tempfile.TemporaryDirectory()
    root = Path(directory.name).resolve()
    for module, text in files.items():
        path = sources.path_of(module, root)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    return directory, root


def lines(text, *marks):
    """The lines, from 1, between the two that begin with these marks."""
    numbered = list(enumerate(text.splitlines(), 1))
    first, last = (next(number for number, line in numbered if line.startswith(mark)) for mark in marks)
    return first, last


class Imports(unittest.TestCase):
    def read(self, text):
        return list(sources.imports(text).values())

    def test_reads_every_form_of_import(self):
        text = (
            "module\n\n-- Generated.\npublic import A.B\nimport C\n"
            "public meta import D\nimport all E\n/- a\ncomment -/\nmeta import F\n\n"
            "namespace X\nimport NotAnImport\n"
        )
        self.assertEqual(sources.imports(text), {3: "A.B", 4: "C", 5: "D", 6: "E", 9: "F"})

    def test_a_comment_behind_an_import_hides_nothing(self):
        text = "module -- why\npublic import A.B -- why\n-- import X\nimport C\n"
        self.assertEqual(self.read(text), ["A.B", "C"])

    def test_an_import_that_it_cannot_read_is_an_error(self):
        for line in ("import A import B", "public import", "import A /- why -/"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                sources.imports(f"module\n{line}\n")

    def test_stops_at_the_first_declaration(self):
        self.assertEqual(self.read("theorem t : True := trivial\nimport A\n"), [])


class Closure(unittest.TestCase):
    def setUp(self):
        self.directory, self.root = tree({
            f"{P}.Tasks.T": f"module\npublic import {P}.Models.M\npublic import Mathlib.X\n",
            f"{P}.Models.M": f"import {P}.Core.C\n",
            f"{P}.Core.C": "def c := 1\n",
            f"{P}.Results.R": f"import {P}.Tasks.T\n",
        })
        self.addCleanup(self.directory.cleanup)

    def test_follows_the_package_and_leaves_the_rest(self):
        reached = sources.closure([f"{P}.Tasks.T"], self.root)
        self.assertEqual(list(reached), [f"{P}.Core.C", f"{P}.Models.M", f"{P}.Tasks.T"])

    def test_a_missing_module_is_an_error(self):
        sources.path_of(f"{P}.Core.C", self.root).unlink()
        with self.assertRaises(ValueError):
            sources.closure([f"{P}.Tasks.T"], self.root)


CONDITIONS = f"""module

public import {P}.Models.M
public import {P}.Models.Extra

@[expose] public section

namespace {P}.M

variable {{n : ℕ}}

/-- The one that is used. -/
def zero (p : Parameters) : Prop :=
  p.h = 0

/-- Another one, which names a result. -/
def other (p : Parameters) : Prop :=
  p.h = 1

section

/-! Lemmas of `other`. -/

open Finset

theorem other_iff (p : Parameters) : other p ↔ p.h = 1 := Iff.rfl

end

end {P}.M
"""
CUT = f"""module

public import {P}.Models.M
public import Mathlib.Deep
public import {P}.Core.C

@[expose] public section

namespace {P}.M

variable {{n : ℕ}}

/-- The one that is used. -/
def zero (p : Parameters) : Prop :=
  p.h = 0

end {P}.M
"""


class Cut(unittest.TestCase):
    def setUp(self):
        self.directory, self.root = tree({
            f"{P}.Core.C": f"import {P}.Core.Deeper\ndef c := 1\n",
            f"{P}.Core.Deeper": "def d := 1\n",
            f"{P}.Core.Unused": "theorem u : True := trivial\n",
            f"{P}.Models.M": f"public import {P}.Core.C\nstructure Parameters where\n  h : ℕ\n",
            f"{P}.Models.Extra": f"public import Mathlib.Deep\npublic import {P}.Core.C\ndef extra := 1\n",
            f"{P}.Models.Conditions": CONDITIONS,
        })
        self.addCleanup(self.directory.cleanup)
        zero = (f"{P}.Models.Conditions", *lines(CONDITIONS, "/-- The one", "  p.h = 0"))
        other = (f"{P}.Models.Conditions", *lines(CONDITIONS, "/-- Another", "  p.h = 1"))
        lemma = (f"{P}.Models.Conditions", *lines(CONDITIONS, "theorem", "theorem"))
        # A constructor or a field is written inside the structure that it belongs to.
        structure, field = (f"{P}.Models.M", 2, 3), (f"{P}.Models.M", 3, 3)
        core = (f"{P}.Core.C", 2, 2)
        extra = (f"{P}.Models.Extra", 3, 3)
        self.found = sources.Uses(
            frozenset({zero, other, lemma, structure, field, core, extra}),
            {"zero": frozenset({zero, structure, core}), "other": frozenset({other, structure, extra})},
        )
        self.shared = sources.shared(self.found, self.root)

    def test_all_problems_get_the_core_modules_that_some_statement_uses_and_what_these_import(self):
        self.assertEqual(list(self.shared), [f"{P}.Core.C", f"{P}.Core.Deeper"])

    def test_a_problem_gets_only_the_declarations_that_its_statement_uses(self):
        own = sources.own_files({"id": "zero"}, self.found, self.shared, self.root)
        self.assertEqual(list(own), [f"{P}.Models.Conditions", f"{P}.Models.M"])
        self.assertEqual(own[f"{P}.Models.Conditions"], CUT)
        # What is written inside a used declaration stays with it.
        self.assertEqual(own[f"{P}.Models.M"], sources.path_of(f"{P}.Models.M", self.root).read_text())
        # Another problem gets others.
        other = sources.own_files({"id": "other"}, self.found, self.shared, self.root)
        self.assertIn(f"{P}.Models.Extra", other)
        self.assertNotIn("def zero", other[f"{P}.Models.Conditions"])
        self.assertIn(f"import {P}.Models.Extra", other[f"{P}.Models.Conditions"])

    def test_a_statement_that_uses_a_result_is_refused(self):
        for directory in sources.WITHHELD:
            used = frozenset({(f"{P}.{directory}.R", 1, 1)})
            with self.subTest(directory=directory), self.assertRaisesRegex(ValueError, "must not get"):
                sources.shared(sources.Uses(used, {"a": used}), self.root)

    def test_core_that_imports_something_else_is_refused(self):
        sources.path_of(f"{P}.Core.Deeper", self.root).write_text(f"import {P}.Models.Extra\n")
        with self.assertRaisesRegex(ValueError, "given to every problem"):
            sources.shared(self.found, self.root)


class Forms(unittest.TestCase):
    """What stands around a declaration that a problem does not get."""

    def cut(self, text, *dropped, kept=("def used",)):
        """The cut of a module, given the first and the last line of each declaration by how they begin."""
        module = f"{P}.Models.X"
        directory, root = tree({module: text})
        self.addCleanup(directory.cleanup)
        place = lambda marks: (module, *lines(text, *(marks if isinstance(marks, tuple) else (marks, marks))))
        used = frozenset(map(place, kept))
        found = sources.Uses(used | frozenset(map(place, dropped)), {"a": used})
        return sources.cut(module, used, found, set(), root)

    def test_what_belongs_to_a_dropped_declaration_goes_with_it(self):
        for before in (
            "open Finset in\n", "set_option maxHeartbeats 0 in\n-- why\n", "omit [A] in\n/-! x -/\n\n",
            "open Finset\n  Nat in\nset_option x 1 in\n", "attribute [local simp] y in\n",
        ):
            with self.subTest(before=before):
                text = f"def used := 1\n\n{before}theorem gone : True := trivial\n\ndef used' := 2\n"
                cut = self.cut(text, "theorem gone", kept=("def used :", "def used'"))
                self.assertNotRegex(cut, r"\bin$")
                self.assertEqual([line for line in cut.splitlines() if "def" in line], ["def used := 1", "def used' := 2"])
        # One that stands before a declaration that is kept is kept.
        self.assertEqual(self.cut("open Nat in\ndef used := 1\n"), "open Nat in\ndef used := 1\n")

    def test_a_command_that_changes_the_syntax_stays(self):
        for command in (
            "notation \"x\" => 1", "local notation3 \"x\" => 1", "scoped infixl:65 \" + \" => f",
            "@[simp] local macro \"x\" : term => `(1)",
        ):
            with self.subTest(command=command):
                text = f"{command}\ndef used := x\n"
                self.assertEqual(self.cut(text, command[:8]), text)

    def test_an_attribute_is_not_given_to_what_is_gone(self):
        text = "theorem gone : a := b\ndef used := 1\nattribute [simp] X.gone used\nattribute [local simp] gone\n"
        self.assertEqual(self.cut(text, "theorem gone"), "def used := 1\nattribute [simp] used\n")

    def test_a_scope_with_indented_declarations_is_not_empty(self):
        text = "mutual\n  def used := 1\n  def used' := 2\nend\n"
        self.assertEqual(self.cut(text, kept=(("  def used :", "  def used'"),)), text)
        self.assertEqual(self.cut(f"{text}def other := 1\n", ("  def used :", "  def used'"), kept=("def other",)), "def other := 1\n")

    def test_a_comment_is_not_read_as_code(self):
        text = "section A\ndef used := 1 /- which is the\nend of it -/\n\nvariable {n : Nat}\nend A\n"
        self.assertEqual(self.cut(text), text)
        read = sources.code('a /- b /- c -/ "\nend -/ d -- e\n"-- no /- comment" f\nx\' /-- it\'s -/ g')
        self.assertEqual([line.split() for line in read], [["a"], ["d"], ['"--', "no", "/-", 'comment"', "f"], ["x\'", "g"]])


class Agreed(unittest.TestCase):
    def test_a_module_that_all_problems_would_get_unnoticed_is_an_error(self):
        directory, root = tree({f"{P}.Core.C": "a\n", f"{P}.Core.Proofs": "a\nb\n"})
        self.addCleanup(directory.cleanup)
        listed = root / "shared.toml"
        listed.write_text('modules = ["Core.C"]\n')
        given = sources.closure([f"{P}.Core.C"], root)
        sources.agreed(given, listed)
        with self.assertRaisesRegex(ValueError, f"now also get {P}.Core.Proofs, 2 lines"):
            sources.agreed({**given, **sources.closure([f"{P}.Core.Proofs"], root)}, listed)
        with self.assertRaisesRegex(ValueError, "no statement uses"):
            sources.agreed({}, listed)


class Cache(unittest.TestCase):
    def test_a_cache_of_another_mathlib_is_none(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            mathlib = root / ".lake/packages/mathlib"
            manifest = lambda rev: (root / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "mathlib", "rev": rev}]})
            )
            manifest("0")
            self.assertIn("there is no cache", sources.uncached(root))
            (root / sources.CACHE).mkdir(parents=True)
            git = lambda *args: subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                cwd=mathlib, check=True, capture_output=True, text=True,
            ).stdout.strip()
            git("init")
            git("commit", "--allow-empty", "-m", "first")
            self.assertIn("not the one of lake-manifest.json", sources.uncached(root))
            manifest(git("rev-parse", "HEAD"))
            self.assertIsNone(sources.uncached(root))


if __name__ == "__main__":
    unittest.main()

"""Tests of the settings of one machine."""

import tempfile
import unittest
from pathlib import Path

import run
import settings


class Settings(unittest.TestCase):
    def file(self, text):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / "settings.toml"
        if text is not None:
            path.write_text(text)
        return path

    def test_a_machine_needs_none(self):
        self.assertEqual((settings.read(self.file(None)), settings.arguments(self.file(None))), ({}, []))

    def test_the_options_of_a_run_come_before_those_of_the_command_line(self):
        path = self.file('[run]\nprover = "a b"\nreadable = ["x", "y"]\ntime_limit = 5\nsmoke = true\nno-sandbox = false\n')
        self.assertEqual(
            settings.arguments(path), ["--prover", "a b", "--readable", "x", "y", "--time-limit", "5", "--smoke"]
        )

    def test_what_is_no_setting_is_an_error(self):
        for text, why in (("projekt = 1", "no setting projekt"), ("project =", "settings.toml")):
            with self.subTest(text=text), self.assertRaisesRegex(SystemExit, why):
                settings.read(self.file(text))

    def test_the_example_can_be_read_with_all_that_it_shows(self):
        text = (settings.HERE / "settings.example.toml").read_text()
        shown = "\n".join(line.removeprefix("# ") for line in text.splitlines() if " = " in line or line == "# [run]")
        found = self.file(shown)
        self.assertEqual(set(settings.read(found)), {"project", "run"})
        script = Path(run.__file__).read_text()
        for option in settings.arguments(found):
            if option.startswith("--"):
                self.assertTrue(f'"{option}"' in script or f'"{option}"' in (settings.HERE / "records.py").read_text(), option)


if __name__ == "__main__":
    unittest.main()

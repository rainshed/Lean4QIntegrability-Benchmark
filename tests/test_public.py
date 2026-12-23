"""What this repository makes public: nothing of the machine it is worked on, and no problem.

Run it before every push.  It reads every file that git tracks or would add.
"""

import re
import subprocess
import unittest
from pathlib import Path

from settings import HERE, SUBMODULE

# What a file here must not hold.
PRIVATE = {
    "a path of someone's machine": r"/Users/\w|/home/(?!runner\b)\w|/private/(?:tmp|var/folders)/|[A-Z]:\\Users\\",
    "a key or a token": (
        r"-----BEGIN [A-Z ]*PRIVATE KEY|\bsk-[\w-]{16,}|\bgh[pousr]_\w{20,}|\bgithub_pat_\w{20,}|\bAKIA[0-9A-Z]{16}\b"
        r"|\bxox[abprs]-[\w-]{10,}|\bAIza[\w-]{30,}|\bhf_\w{20,}"
    ),
    "an e-mail address": r"[\w.+-]+@(?!example\.com\b|users\.noreply\.github\.com\b)[\w-]+\.[a-z]{2,}\b",
}
# What build.py makes and a prover hands in.
MADE = ("problems.json", "Submission.lean", "results.jsonl", "run.json", "usage.json")


def git(*args):
    return subprocess.run(["git", *args], cwd=HERE, check=False, text=True, capture_output=True).stdout


def faults(text, more=()):
    """What a text holds that it must not: [(the line, what it is)]."""
    found = []
    for number, line in enumerate(text.splitlines(), 1):
        found += [(number, what) for what, pattern in PRIVATE.items() if re.search(pattern, line)]
        found += [(number, "something of this machine") for word in more if word in line]
    return found


class Public(unittest.TestCase):
    def setUp(self):
        self.files = [
            HERE / name for name in git("ls-files", "-z", "--cached", "--others", "--exclude-standard").split("\0")
            if name and name != SUBMODULE
        ]
        if not self.files:
            self.skipTest("this is a copy without history")

    def own(self):
        """The private addresses that git has for whoever works here."""
        named = git("config", "--get-all", "user.email").split()
        return [address for address in named if not re.search(r"noreply|@example\.com$", address)]

    def test_no_file_holds_anything_of_a_machine_or_of_a_person(self):
        here = [str(Path.home()), *self.own()]
        for path in self.files:
            if path.is_file() and path != Path(__file__).resolve():
                with self.subTest(path=path.name):
                    self.assertEqual(faults(path.read_text(), here), [])

    def test_no_commit_names_its_author_by_a_private_address(self):
        named = set(git("log", "--format=%ae%n%ce").split())
        self.assertEqual(sorted(named & set(self.own())), [])

    def test_no_problem_no_solution_and_no_run_is_stored(self):
        self.assertEqual([str(path) for path in self.files if path.name in MADE], [])
        self.assertEqual([str(path) for path in self.files if HERE / "local" in path.parents], [])


class Faults(unittest.TestCase):
    def test_each_kind_is_seen(self):
        for text in (
            "/Users/someone/x", "see /home/someone", "/private/tmp/x", "C:\\Users\\x", "-----BEGIN OPENSSH PRIVATE KEY-----",
            "sk-ant-" + "a" * 20, "ghp_" + "a" * 36, "name@university.edu",
        ):
            with self.subTest(text=text):
                self.assertEqual(len(faults(f"first\n{text}\n")), 1)
        for text in ("~/my_agent", "/home/runner/work", "t@example.com", "actions/checkout@v4", "--network"):
            with self.subTest(text=text):
                self.assertEqual(faults(text), [])
        self.assertEqual(faults("a\nmine", ["mine"]), [(2, "something of this machine")])


class Languages(unittest.TestCase):
    """Each page is there in English and in Chinese, with the same sections, tables and commands."""

    def shape(self, text):
        blocks = re.findall(r"^```.*?^```", text, re.DOTALL | re.MULTILINE)
        prose = re.sub(r"^```.*?^```", "", text, flags=re.DOTALL | re.MULTILINE)
        return {
            "sections": [line.split(" ")[0] for line in prose.splitlines() if line.startswith("#")],
            "rows": [line.count(" | ") for line in prose.splitlines() if line.startswith("|")],
            "points": sum(line.startswith(("- ", "1. ")) for line in prose.splitlines()),
            "commands": [re.sub(r"#.*", "", block) for block in blocks],
        }

    def test_both_languages_say_the_same_in_the_same_order(self):
        pages = [path for path in (HERE / "README.md", *sorted((HERE / "docs").glob("*.md"))) if ".zh" not in path.name]
        for page in pages:
            with self.subTest(page=page.name):
                other = page.with_name(f"{page.stem}.zh.md")
                self.assertEqual(self.shape(page.read_text()), self.shape(other.read_text()))


class Links(unittest.TestCase):
    def test_every_link_to_a_file_here_leads_somewhere(self):
        for page in (*HERE.glob("*.md"), *(HERE / "docs").glob("*.md")):
            for target in re.findall(r"\]\(([^)#:]+)(?:#[^)]*)?\)", page.read_text()):
                with self.subTest(page=page.name, target=target):
                    self.assertTrue((page.parent / target).exists())


if __name__ == "__main__":
    unittest.main()

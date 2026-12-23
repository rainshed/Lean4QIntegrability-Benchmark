"""Read the Lean sources of the project, and cut those of a problem to what its statement uses (Python 3.11+).

The declarations that a statement is made of are found by Lean, not by reading the text:
Statements.lean names them and the lines they are written in.  The modules of `Core/` that
hold one of them are given to every problem as they are, with their lemmas.  Of any other
module a problem gets only the declarations that its own statement uses.  The modules keep
their names, so that Lean gives every constant the name it has in the project, and
build.prepare checks that the statement is still the same.
"""

import hashlib
import json
import re
import shutil
import subprocess
import tomllib
from pathlib import Path
from typing import NamedTuple

from settings import HERE, PROJECT

PACKAGE = "Lean4QIntegrability"
# The directory of the package that every problem gets whole, as far as statements use it.
SHARED = "Core"
# The directories whose declarations a problem never gets: if a statement came to use one,
# there would be no benchmark, and an error says so.
WITHHELD = ("Results", "Knowledge")
# The modules of SHARED that every problem gets, as someone has agreed to.
LISTED = HERE / "shared.toml"

# Where the mathlib cache lies once it was fetched.
CACHE = ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib"

IMPORT = re.compile(r"(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")
# A line that begins like an import.
IMPORTING = re.compile(r"(?:(?:public|private)\s+)?(?:meta\s+)?import\b")
# What may stand before and between the imports of a Lean file.
HEADER = re.compile(r"module|prelude")
# A line that opens or closes a scope, and one that declares nothing by itself.
OPENS = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable|meta)\s+)*(?:section|namespace|mutual)\b")
CLOSES = re.compile(r"end\b")
SETS = re.compile(r"(?:variable|open|universe|set_option|local)\b(?!.*\bin\s*$)")
# A command that ends with `in` and belongs to the declaration after it.
PREFIX = re.compile(r"(?:open|set_option|omit|include|variable|universe|(?:local\s+|scoped\s+)?attribute)\b")
# A command that changes how later lines are read.  Lean does not say which declaration needs it.
SYNTAX = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|public|private|meta)\s+)*"
    r"(?:notation3?|infix[lr]?|prefix|postfix|macro(?:_rules)?|syntax|elab(?:_rules)?|declare_syntax_cat|binder_predicate)\b"
)
ATTRIBUTE = re.compile(r"((?:(?:local|scoped)\s+)?attribute\s*\[[^\]]*\])((?:\s+[^\s\[\]]+)+)\s*")
NAMED = re.compile(r"\b(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[]+)")
# Of a Lean source: a string, a character, the rest of a line behind `--`, and the ends of a comment.
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\[^\']+|[^\\\'])\'|--[^\n]*|/-|-/', re.DOTALL)
COMMENT = re.compile(r"/-|-/")


class Uses(NamedTuple):
    """Where the declarations of the package are written, and which of them each statement uses.

    A place is `(module, first line, last line)`.
    """

    declared: frozenset
    used: dict


def digest(data):
    return hashlib.sha256(data).hexdigest()


def path_of(module, root=PROJECT):
    return root / (module.replace(".", "/") + ".lean")


def directory_of(module):
    """The directory of the package that a module lies in, such as `Core`."""
    return module.split(".")[1]


def imports(text):
    """{number of a line, from 0: the module that it imports}, read from the header of a Lean source."""
    found = {}
    comment = False
    for number, line in enumerate(text.splitlines()):
        if comment:
            comment = "-/" not in line
            continue
        line = line.split("--")[0].strip()
        if not line or HEADER.fullmatch(line):
            continue
        if line.startswith("/-"):
            comment = "-/" not in line
            continue
        read = IMPORT.fullmatch(line)
        if not read:
            if IMPORTING.match(line):
                raise ValueError(f"this script does not read the import `{line}`: write one on a line")
            break
        found[number] = read.group(1)
    return found


def closure(modules, root=PROJECT):
    """{module: file} for the modules of this package that the given ones import, themselves included."""
    reached = {}
    waiting = list(modules)
    while waiting:
        module = waiting.pop()
        if module in reached or module.split(".")[0] != PACKAGE:
            continue
        path = path_of(module, root)
        if not path.exists():
            raise ValueError(f"{module} is imported but {path} does not exist")
        reached[module] = path
        waiting.extend(imports(path.read_text()).values())
    return dict(sorted(reached.items()))


def lake():
    return shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def uncached(directory):
    """Why Lake would fetch and compile mathlib here, for hours and without a word, or None."""
    fetch = f"run `lake exe cache get` in {directory} first"
    if not (directory / CACHE).is_dir():
        return f"{fetch}: there is no cache of mathlib"
    # What the manifest asks for.  Lake checks out another revision by itself.
    wanted = {
        package["name"]: package.get("rev")
        for package in json.loads((directory / "lake-manifest.json").read_text()).get("packages", [])
    }.get("mathlib")
    found = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=directory / ".lake/packages/mathlib",
        check=False, text=True, capture_output=True,
    )
    if wanted and found.returncode == 0 and found.stdout.strip() != wanted:
        return f"{fetch}: its mathlib is not the one of lake-manifest.json"
    return None


def uses(problems, root=PROJECT):
    """What the statements of these problems use.  Lean says it, so their modules are built first."""
    why = uncached(root)
    if why:
        raise ValueError(why)
    modules = sorted({problem["module"] for problem in problems})
    for command, given in (
        ([lake(), "build", *modules], None),
        (
            [lake(), "env", "lean", "--run", str(HERE / "Statements.lean")],
            "\n".join(f"{problem['module']} {PACKAGE}.{problem['statement']}" for problem in problems),
        ),
    ):
        done = subprocess.run(command, cwd=root, check=False, text=True, input=given, capture_output=True)
        if done.returncode:
            raise ValueError(f"`{' '.join(command[1:4])} …` failed in {root}:\n{(done.stdout + done.stderr)[-4000:]}")
    said = json.loads(done.stdout)
    places = [tuple(place) for place in said["declarations"]]
    return Uses(
        frozenset(places),
        {problem["id"]: frozenset(places[at] for at in used) for problem, used in zip(problems, said["uses"], strict=True)},
    )


def shared(found, root=PROJECT):
    """{module: file} for the modules of `Core/` that some statement uses, and what these import."""
    held = {module for used in found.used.values() for module, _, _ in used}
    for module in sorted(held):
        if directory_of(module) in WITHHELD:
            raise ValueError(f"a statement uses {module}, which a problem must not get")
    given = closure([module for module in held if directory_of(module) == SHARED], root)
    for module in given:
        if directory_of(module) != SHARED:
            raise ValueError(f"{module} is imported in {SHARED}/ and would be given to every problem")
    return given


def agreed(given, path=LISTED):
    """Raise ValueError unless the modules that every problem would get are those of shared.toml."""
    listed = {f"{PACKAGE}.{module}" for module in tomllib.loads(path.read_text())["modules"]}
    new, gone = sorted(set(given) - listed), sorted(listed - set(given))
    if new:
        length = sum(len(given[module].read_text().splitlines()) for module in new)
        raise ValueError(
            f"every problem would now also get {', '.join(new)}, {length} lines. Look at what they "
            f"hold: if it is no part of a proof, add them to {path.name}"
        )
    if gone:
        raise ValueError(f"no statement uses {', '.join(gone)} any more: take them out of {path.name}")


def code(text):
    """The lines of a Lean source with blanks for its comments, so that no comment is read as code."""
    read, depth, at = [], 0, 0
    blank = lambda part: re.sub(r"[^\n]", " ", part)
    while token := (COMMENT if depth else TOKEN).search(text, at):
        between, mark = text[at:token.start()], token.group()
        read.append(blank(between) if depth else between)
        depth += {"/-": 1, "-/": -1 if depth else 0}.get(mark, 0)
        read.append(blank(mark) if mark in ("/-", "-/") or mark.startswith("--") else mark)
        at = token.end()
    read.append(blank(text[at:]) if depth else text[at:])
    return "".join(read).split("\n")


def tidy(lines):
    """Remove the scopes that declare nothing any more, and all but one of the blank lines in a row."""
    # Of each open scope: the line it begins at, and whether something is declared in it.
    scopes, dropped, setting = [], set(), False
    for number, line in enumerate(code("\n".join(lines))):
        if not line.strip():
            continue
        if OPENS.match(line):
            scopes.append([number, False])
            setting = False
        elif CLOSES.match(line) and scopes:
            begin, holds = scopes.pop()
            if holds and scopes:
                scopes[-1][1] = True
            if not holds:
                dropped.update(range(begin, number + 1))
            setting = False
        else:
            if not line[0].isspace():
                # An indented line goes on with the command before it.
                setting = bool(SETS.match(line))
            if scopes and not setting:
                scopes[-1][1] = True
    kept = []
    for number, line in enumerate(lines):
        if number not in dropped and (line.strip() or (kept and kept[-1])):
            kept.append(line.rstrip())
    while kept and not kept[-1]:
        kept.pop()
    return kept


def instead(module, present, root=PROJECT):
    """What to import in place of a module that is not there: the nearest that are there of all it imports."""
    found, seen, waiting = [], set(), [module]
    while waiting:
        for name in imports(path_of(waiting.pop(0), root).read_text()).values():
            if name in seen:
                continue
            seen.add(name)
            there = name in present or name.split(".")[0] != PACKAGE
            (found if there else waiting).append(name)
    return found


def beginning(read, at):
    """The line at which a declaration begins with what stands before it, such as `open … in`."""
    while True:
        above = at - 1
        while above >= 0 and not read[above].strip():
            above -= 1
        if above < 0 or not re.search(r"\bin$", read[above].rstrip()):
            return at
        while above > 0 and read[above][:1].isspace():
            above -= 1
        if not PREFIX.match(read[above]):
            return at
        at = above


def without(line, gone):
    """An `attribute` command without the names that are `gone`, or None if it has no other."""
    command = ATTRIBUTE.fullmatch(line)
    if not command or command.group(2).split()[-1] == "in":
        return line
    names = command.group(2).split()
    left = [name for name in names if name.split(".")[-1] not in gone]
    if left == names:
        return line
    return f"{command.group(1)} {' '.join(left)}" if left else None


def cut(module, used, found, present, root=PROJECT):
    """The source of a module with only the declarations in `used`, importing only what is `present`."""
    text = path_of(module, root).read_text()
    read = code(text)
    named = lambda first, last: {
        name.split(".")[-1] for name in NAMED.findall("\n".join(read[first - 1:last]))
    }
    kept = [(first, last) for name, first, last in used if name == module]
    dropped, gone = set(), set()
    for name, first, last in found.declared:
        # One that lies in a kept one, or holds it, is a part of the same declaration.
        if name != module or any(first <= end and begin <= last for begin, end in kept):
            continue
        if SYNTAX.match("\n".join(read[first - 1:last])):
            continue
        dropped.update(range(beginning(read, first - 1), last))
        gone |= named(first, last)
    gone -= {name for first, last in kept for name in named(first, last)}
    lines, imported = [], imports(text)
    for number, line in enumerate(text.splitlines()):
        if number in dropped:
            continue
        name = imported.get(number)
        if name is None:
            line = without(line, gone)
            if line is not None:
                lines.append(line)
        elif name in present or name.split(".")[0] != PACKAGE:
            lines.append(line)
        else:
            lines += [line.replace(name, other) for other in instead(name, present, root)]
    # An import that stands twice is read twice and means the same.
    lines = [line for at, line in enumerate(lines) if not IMPORT.fullmatch(line.strip()) or line not in lines[:at]]
    return "\n".join(tidy(lines)) + "\n"


def own_files(problem, found, given, root=PROJECT):
    """{module: source} for the modules of a problem besides the `given` ones that all problems get."""
    used = found.used[problem["id"]]
    held = {module for module, _, _ in used} - set(given)
    present = held | set(given)
    return {module: cut(module, used, found, present, root) for module in sorted(held)}

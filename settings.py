"""Where things are: this repository, the project that the problems come from, and the files of this machine.

What belongs to this machine alone lies under `local/`, which git ignores: the problems that
were built, the runs, and optionally `local/settings.toml`.  See settings.example.toml.
"""

import os
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOCAL = HERE / "local"
FILE = LOCAL / "settings.toml"
# Where build.py writes and run.py makes runs, unless they are told otherwise.
BUILD = LOCAL / "build"
RUNS = LOCAL / "runs"
# The path of the project in this repository, whose commit git records.
SUBMODULE = "project"


def read(path=None):
    """The settings of this machine, {} if it has none."""
    path = path or FILE
    if not path.exists():
        return {}
    try:
        found = tomllib.loads(path.read_text())
    except ValueError as fault:
        raise SystemExit(f"{path}: {fault}") from None
    unknown = sorted(set(found) - {"project", "run"})
    if unknown:
        raise SystemExit(f"{path}: there is no setting {', '.join(unknown)}")
    return found


# The checkout of Lean4QIntegrability that the problems are built from and judged with.
PROJECT = Path(os.path.realpath(HERE / Path(read().get("project", SUBMODULE)).expanduser()))


def need_project():
    """End the script with a message if the project is not there."""
    if not (PROJECT / "tasks/generate.py").exists():
        raise SystemExit(
            f"{PROJECT} does not hold Lean4QIntegrability: run `git submodule update --init` in {HERE}"
        )


def arguments(path=None):
    """The table `run` of the settings as command-line arguments, which come before those that are given."""
    found = []
    for name, value in read(path).get("run", {}).items():
        option = f"--{name.replace('_', '-')}"
        if value is True:
            found.append(option)
        elif value is not False:
            found += [option, *map(str, value if isinstance(value, list) else [value])]
    return found

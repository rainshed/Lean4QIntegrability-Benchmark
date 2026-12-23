"""Choose the problems of a run: the smoke set, a range of lengths, or named problems.

The length of a problem is its `reference_lines`.  There are no difficulty bands:
whoever runs the benchmark chooses the range.
"""

# A type whose shortest problem is longer than this has no problem in the smoke set.
SMOKE_LIMIT = 1000


def kind_of(problem):
    """The type of a problem: its kind, and for a claim also what it expects."""
    if problem["kind"] == "claim":
        return f"claim/{problem['expectation']}"
    return problem["kind"]


def by_length(problem):
    return (problem["reference_lines"], problem["id"])


def smoke(problems):
    """The shortest problem of each type.  It checks that a prover is wired up."""
    shortest = {}
    for problem in sorted(problems, key=by_length):
        shortest.setdefault(kind_of(problem), problem)
    return sorted(
        (problem for problem in shortest.values() if problem["reference_lines"] <= SMOKE_LIMIT),
        key=by_length,
    )


def add_arguments(cli):
    cli.add_argument(
        "--smoke", action="store_true", help="the shortest problem of each type"
    )
    cli.add_argument("--min-lines", type=int, help="problems of at least this length")
    cli.add_argument("--max-lines", type=int, help="problems of at most this length")
    cli.add_argument("--ids", nargs="+", metavar="ID", help="these problems")
    cli.add_argument("--ids-file", help="the problems listed in this file, one id per line")


# What `criteria` returns if no option chooses anything: all problems.
NONE_CHOSEN = {"smoke": False, "min_lines": None, "max_lines": None, "ids": None}


def criteria(options):
    """What a run records of how its problems were chosen."""
    ids = list(options.ids or [])
    if options.ids_file:
        try:
            with open(options.ids_file) as listed:
                ids += [line.strip() for line in listed if line.strip()]
        except (OSError, ValueError) as fault:
            raise ValueError(f"--ids-file cannot be read: {fault}") from None
    chosen = {
        "smoke": bool(options.smoke),
        "min_lines": options.min_lines,
        "max_lines": options.max_lines,
        "ids": ids or None,
    }
    if chosen["smoke"] and any(chosen[key] is not None for key in ("min_lines", "max_lines", "ids")):
        raise ValueError("--smoke stands alone: it takes no range of lengths and no ids")
    return chosen


def describe(selected, listed):
    """In words, how many of the listed problems were chosen, and how.

    `selected` is what a run records: what `criteria` returned, and the `problems`.
    """
    words = f"{len(selected['problems'])} of {listed}"
    how = []
    if selected["smoke"]:
        how.append("the smoke set")
    if selected["ids"] is not None:
        how.append("chosen by name")
    if selected["min_lines"] is not None:
        how.append(f"of at least {selected['min_lines']} lines")
    if selected["max_lines"] is not None:
        how.append(f"of at most {selected['max_lines']} lines")
    return words + (f", {', '.join(how)}" if how else "")


def select(problems, chosen):
    """The chosen problems, shortest first.  Without any criterion, all of them."""
    if chosen["smoke"]:
        return smoke(problems)
    selected = problems
    if chosen["ids"] is not None:
        known = {problem["id"] for problem in problems}
        unknown = [name for name in chosen["ids"] if name not in known]
        if unknown:
            raise ValueError(f"not problems of this benchmark: {', '.join(unknown)}")
        selected = [problem for problem in selected if problem["id"] in set(chosen["ids"])]
    if chosen["min_lines"] is not None:
        selected = [p for p in selected if p["reference_lines"] >= chosen["min_lines"]]
    if chosen["max_lines"] is not None:
        selected = [p for p in selected if p["reference_lines"] <= chosen["max_lines"]]
    return sorted(selected, key=by_length)

"""A prover without a model: it tries a few general tactics (Python 3.11+).

    python3 run.py --prover "python3 examples/tactics.py" --network none --smoke

It shows what a prover does with its workspace, and a run of it shows that everything is
installed.  Do not expect it to solve a problem.
"""

import os
import subprocess
import time
from pathlib import Path

TACTICS = ("trivial", "intros; simp_all", "aesop", "intros; grind")


def main():
    # What stands in the workspace when the time is over is judged, so stop before.
    until = time.monotonic() + 0.9 * float(os.environ["BENCHMARK_TIME_LIMIT"])
    solution = Path("Submission.lean")
    stated = solution.read_text()
    # What lies in `logs` is kept with the run.
    Path("logs").mkdir()
    with open("logs/tactics.txt", "w") as log:
        for tactic in TACTICS:
            solution.write_text(stated.replace(":= by sorry", f":= by\n  {tactic}"))
            print(f"--- {tactic}", file=log, flush=True)
            try:
                built = subprocess.run(
                    ["lake", "build", "Submission"], stdout=log, stderr=log, timeout=until - time.monotonic()
                )
            except subprocess.TimeoutExpired:
                break
            if built.returncode == 0:
                return
    # Without a solution, leave the problem as it was.
    solution.write_text(stated)


if __name__ == "__main__":
    main()

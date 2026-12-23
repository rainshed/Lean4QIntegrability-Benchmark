# Lean4QIntegrability Benchmark

English | [中文](README.zh.md)

This benchmark measures how well a prover, a person or an AI, proves statements about quantum integrability in Lean 4 from their definitions alone. The statements are the verified propositions of [Lean4QIntegrability](https://github.com/rainshed/Lean4QIntegrability).

This repository stores no problem. The scripts make all of them on your machine, from the commit of Lean4QIntegrability that this repository names as its submodule `project`. At the present commit there are 202. Whether a solution counts as a proof is decided by the verifier of Lean4QIntegrability.

## Quick start

You need macOS or Linux, about 12 GB of disk, Git, Python 3.11 or later, and [elan](https://github.com/leanprover/elan), which installs the right version of Lean by itself. Windows is not supported.

```sh
git clone --recurse-submodules https://github.com/rainshed/Lean4QIntegrability-Benchmark.git
cd Lean4QIntegrability-Benchmark
(cd project && lake exe cache get)
python3 build.py
python3 run.py --prover "python3 examples/tactics.py" --network none --smoke
```

The third command fetches the compiled mathlib, which is most of the 12 GB. `build.py` makes the problems. `run.py` starts a prover on each chosen problem, judges what it wrote and prints a report. The example prover tries a few general tactics and is not expected to solve anything: when the report appears, everything is installed.

### Linux

A prover and its solutions run in a sandbox, which on Linux is `bwrap` from the package `bubblewrap`. It needs unprivileged user namespaces. Ubuntu 24.04 and later keep them from programs without an AppArmor profile that allows them. Give `bwrap` such a profile, or lift the restriction for the whole machine with `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`. macOS has its sandbox built in.

## Running your prover

A prover is a command. It is started once for each problem, in a directory of its own, has 3600 seconds, and writes its proof into `Submission.lean`.

```sh
python3 run.py --prover ~/my_agent/prove.sh --readable ~/my_agent \
    --network model-api --model MODEL --harness HARNESS --output local/runs/my-run
```

- `--network none` takes the network away. `--network model-api` is for an agent that calls the API of its model.
- The prover sees its directory, mathlib, Lean and the system, and nothing else of the disk. `--readable` opens the directory in which your agent is installed, and `--writable` one in which it keeps its state.
- Without `--smoke`, `--ids` or a range of lengths, all problems are tried. A run that was stopped continues when it is started again with the same arguments.

[examples/tactics.py](examples/tactics.py) shows what a prover does with its directory. [docs/details.md](docs/details.md) holds all options, what a prover can report about itself, how to hand in solutions that were made elsewhere, and how to check the run of someone else.

## A problem

A problem is a file that states one theorem.

```lean
import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
open Lean4QIntegrability
theorem submission : Tasks.XXZ.ReshetikhinCondition.periodic.zeroField := by sorry
```

A solution proves the same `submission`, and may add modules of its own under `Submission/`. The only axioms it may use are `propext`, `Quot.sound` and `Classical.choice`. In a file that begins with `module`, the theorem must be a `public theorem`.

| The problem says that | `kind` |
| --- | --- |
| A model satisfies a criterion of integrability, fails it, or is outside its scope | `claim` |
| Whatever satisfies one criterion satisfies another one, or fails it | `implies`, `excludes` |

The prover gets the statement, the definitions it is made of, the foundations of Lean4QIntegrability that all problems share, and mathlib. It gets no proof, no lemma that was made for a proof, and no other problem.

[excluded.toml](excluded.toml) leaves out what is no good problem, with a reason for each rule: models whose sites do not interact or whose terms all commute, and propositions that only compare scopes, name a special case or combine criteria. [shared.toml](shared.toml) lists the foundations.

## Rules

- **No network access.** The reference proofs are public. An agent may reach the API of its model and nothing else: it may not search the web, fetch a page or clone a repository.
- **One attempt.** Several trials of a problem are reported as their mean, never as the best of them.
- **The definitions alone.** The prover works from what its directory holds.

## Reporting a score

`run.py` prints the share of solved problems, the time, and the tokens that the prover reported. Report the share together with what `run.json` records: the two commits, the chosen problems, the time limit, the number of trials and of jobs, the model, the harness, the network setting, and what was opened to the prover. Two scores compare only if these agree.

- **A model may have seen a proof.** Report also the problems that were verified after the training cutoff of the model, with `python3 score.py RUN --since 2027-01-01`. Even these are not all new: about half of the later proofs use one that was public before.
- **The problems are not independent.** Many share one argument. At the present commit 136 of the 202 are about one family of spin-1/2 chains. So the score is less certain than the number of problems suggests.

## What stays on your machine

Everything that belongs to one machine lies under `local/`, which Git ignores.

| Path | Content |
| --- | --- |
| `local/build/` | The problems and the environment they are compiled in |
| `local/runs/` | The runs: solutions, logs, scores |
| `local/settings.toml` | Optional settings, such as the path of a checkout of Lean4QIntegrability that you already have, or the options of your prover. Copy [settings.example.toml](settings.example.toml) to begin |

Keep keys and sign-ins with your prover, not here. Before you publish a run, look through its logs: they hold paths of your machine and whatever the prover printed. A run also holds solutions, and whoever finds these on the web no longer solves the problems by proving them.

## Following Lean4QIntegrability

Lean4QIntegrability does not know of this benchmark, and a change there changes nothing here until the submodule is moved.

```sh
git -C project fetch origin
git -C project checkout origin/main
(cd project && lake exe cache get)
python3 build.py --check
```

`--check` builds every problem by itself and compares it with what was verified, which takes some twenty minutes the first time and later concerns only what changed. New verified propositions become problems by the same rules. `build.py` stops if a rule no longer fits or if the shared foundations have grown, so that someone looks at it. Then commit `project`. A run records the commit, so earlier scores keep their meaning.

## Changing this repository

```sh
python3 -m unittest discover -s tests
python3 tests/end_to_end.py
```

The first command needs no Lean. It also checks that no file holds a path of your machine, a key or a private address: run it before every push. The second one judges a real proof and several false ones. CI runs both, follows the quick start on an empty machine, and checks every problem. Change both languages of a page together.

The license is [Apache 2.0](LICENSE), as for Lean4QIntegrability.

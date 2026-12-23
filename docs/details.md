# Details

English | [中文](details.zh.md)

What the [README](../README.md) leaves out: how a problem is made, how a prover is run and confined, what a run records, and how a solution is judged. In the commands, `RUN` is the directory of a run, such as `local/runs/my-run`.

## How a problem is made

`build.py` lists the propositions that the generator of Lean4QIntegrability states, keeps those with a verification record in `catalog/results/`, and leaves out what [excluded.toml](../excluded.toml) names. For each of the others it writes a small Lake package.

| Content of a workspace | Which |
| --- | --- |
| `Submission.lean` | The problem |
| `Lean4QIntegrability/Core/` | The foundations: operators, chains, spins and the framework of the criteria, with their basic lemmas. They are whole files and the same for every problem |
| The other modules under `Lean4QIntegrability/` | The definitions of `Models/`, `Criteria/` and `Tasks/` that the statement of this problem is made of, and no others |
| mathlib, with its sources | All of it |
| `README.md` | The rules, and how to compile and to check a solution |

It holds nothing from `Results/`, `Knowledge/`, `catalog/` or `tasks/registry/`, where the proofs, their lemmas and their arguments are, and no other problem.

- **What a statement is made of is read from Lean.** [Statements.lean](../Statements.lean) follows the constants of a statement, and [sources.py](../sources.py) keeps the declarations they stand in and cuts the others out of the files. The modules keep their names, so that every constant is still the one that the verifier compares.
- **The foundations follow the statements.** A module of `Core/` is given to every problem as soon as one statement uses it. [shared.toml](../shared.toml) lists these modules. If they change, `build.py` stops: a module that all problems get may hold a large part of a proof, so someone has to look at it.
- **A statement that uses something from `Results/` or `Knowledge/` is an error.**

### What is left out

| Left out | Reason |
| --- | --- |
| `scope_le`, `same_scope`, `specialization`, `covers` | They only compare scopes, name a special case, or say that several criteria together decide a family of models |
| `whole`, which says that a subdomain has no condition | `fun _ => trivial` proves every one of them that is true |
| A `claim` about free spins or about the Ising chain in a longitudinal field | The sites do not interact, or all terms of the Hamiltonian commute |

To leave out more, add an entry that names the fields of a problem and the values they have. A rule that agrees with no proposition is an error. A new trivial model has to be added by hand.

### The list of problems

`local/build/problems.json` lists the problems. It records the commit of this repository and that of Lean4QIntegrability, whether either had uncommitted changes, the toolchain and the shared modules.

| Field of a problem | Meaning |
| --- | --- |
| `id` | The name of the target, as in `catalog/results/` |
| `kind`, and the fields from `model` to `criteria` | What the proposition is about, as the generator lists it |
| `module`, `statement` | The Lean module and the constant that state the proposition |
| `file` | The file of the problem in the environment |
| `statement_sha256` | The hash of the statement with everything it is made of, as the verifier exports it. When it changes, the problem is a new version of itself, and a result on the old version does not carry over. A comment, or a definition that the statement does not use, leaves it as it is |
| `first_verified` | The day the verification record was merged into `main` of Lean4QIntegrability. A record that Git sees as another one renamed keeps the day of that one. It is `null` in a checkout whose history is cut |
| `implied_by` | Present when the generator can compose a proof from other verified propositions: one list for each way. The prover is given none of them, and many are no problems. A problem without it can still have its argument in common with another |
| `reference_lines` | The length of the problem: the lines of Lean4QIntegrability that the reference proof reads and the workspace lacks. Whole files are counted, so this bounds the reference proof from above. It is no measure of difficulty: another proof may be much shorter |

### Options of `build.py`

| Option | Meaning |
| --- | --- |
| `--output` | Another directory than `local/build` |
| `--check` | Also build every problem by itself and compare the exported statement with the one that was verified. `checked.json` remembers the problems that passed until one of their files changes |
| `--jobs` | How many problems `--check` builds at once |
| `--archive` | Also pack the environment without mathlib. Whoever unpacks it runs `lake exe cache get` in it |

The environment takes mathlib from the checkout of Lean4QIntegrability by a link. `run.py` and the judge refuse an environment whose statements, toolchain or mathlib are not those of that checkout: build it again when you have moved the submodule.

## Running a prover

The prover is a command. It is started once for each trial of each problem, in a fresh workspace whose statement is already built. A file that the command names is looked for where `run.py` was started, so `--prover "python3 prove.py"` works. Keep the prover outside `project/`, `local/build/` and `local/runs/`, which are hidden from it.

| The prover gets | Content |
| --- | --- |
| `BENCHMARK_PROBLEM` | The id of the problem |
| `BENCHMARK_TRIAL` | The number of the trial, from 1 |
| `BENCHMARK_TIME_LIMIT` | The seconds it has. It is ended with everything it started when they are over, and what it has written by then is judged |

| The prover may write | Content |
| --- | --- |
| `Submission.lean`, `Submission/**.lean` | The solution. A module that `Submission.lean` does not import, and a symbolic link, count for nothing |
| `usage.json` | Any of `model`, `input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`, `reasoning_tokens` and `cost_usd`. Input tokens exclude both cache counts, and reasoning tokens are a part of the output tokens. The total of a trial is known only if both input and output are reported |
| `logs/` | Anything worth keeping, such as the transcript of the agent |

Exit status 75 says that the prover could not work, for instance because its sign-in expired or its quota was used up. The trial is then an `error`, whatever the prover left, and is tried again when the run is continued. It is not for a prover that found no proof. No other exit status decides anything. If it is not 0 and there is no solution, the report warns that the prover may never have worked.

Before the first prover starts, `run.py` checks that solutions could be judged. It compares the environment with Lean4QIntegrability, builds what is missing, and judges one untouched problem, which must be rejected for its `sorry`. Before each trial it also checks that the workspace states what was verified. The exit status is 0 only if every planned trial has a result.

### Options of `run.py`

| Option | Meaning |
| --- | --- |
| `--smoke` | The shortest problem of each type, to check that a prover is wired up. A type whose shortest problem is longer than 1000 lines has none |
| `--min-lines`, `--max-lines` | The problems whose `reference_lines` lie in this range |
| `--ids`, `--ids-file` | These problems |
| `--time-limit` | The seconds for one problem. The standard is 3600, and a run with another limit says so |
| `--trials`, `--jobs` | How often each problem is tried, and how many provers run at once. They share the machine within the same time limit |
| `--judge-timeout` | The seconds that a solution may take to compile, to export and to be verified, each. The standard is 1800 |
| `--network` | Required, see below |
| `--readable`, `--writable` | What is opened to the prover besides its workspace |
| `--no-prover-sandbox`, `--no-sandbox` | Run the prover, or compile its solutions, without a sandbox |
| `--model`, `--harness`, `--harness-version`, `--notes` | What a reader of the results should know |
| `--environment` | Another environment than `local/build/environment`. `judge.py` and `score.py` take it too |
| `--keep-workspaces` | Keep the workspace of every trial, to look into what a prover did |

Ctrl-C, `kill` and a closed terminal end the run and its provers, and the trials at work leave no record. The same arguments with the same `--output` continue it. A run is refused if its commits, problems, statements, limits, number of jobs, network setting, prover, model, harness, sandboxes or opened paths differ from what `run.json` says. `--notes` may differ, and the time limit of the judge counts as a limit.

### The network

| `--network` | Meaning |
| --- | --- |
| `none` | The prover's process has no network access. The sandbox enforces this |
| `model-api` | The harness reaches the API of its model and nothing else. This cannot be checked: it is the word of whoever runs it |

### The sandbox

With either setting the prover runs in a sandbox (`sandbox-exec` on macOS, `bwrap` on Linux) that opens to it what a proof and a program need, and nothing else.

| Files | The prover may |
| --- | --- |
| Its workspace, and a directory for temporary files that `TMPDIR` names and that is deleted after the trial | Read and write |
| What `--writable` names | Read and write |
| mathlib and the packages it needs, Lean, and the Python that runs the script | Read |
| The files that the command names, and what `--readable` names | Read |
| The directories of the system, such as `/usr`, `/etc` and `/opt`, and on macOS `/System`, `/Library` and `/Applications` | Read |
| Everything else, such as the home directory and other projects | Neither |
| The checkout of Lean4QIntegrability with its worktrees and its history, `local/build`, `local/runs` and the run, even inside an opened directory | Neither, because proofs, problems and solutions are there |

- **`--readable`** names the directory in which a harness is installed, unless that is a directory of the system. The sandbox opens the files that the command names, and not what lies beside them.
- **`--writable`** names the directories in which a harness keeps something, such as its sign-in or a cache. What a prover leaves there stays for later trials, so name no more than the harness needs. Give an agent a directory for its state that is made for the benchmark, and not the one you work with every day: that one may hold transcripts with proofs in them.
- **Local services** of the machine, such as Docker, a session bus or `tmux`, are out of reach, because they could start programs outside the sandbox. So are the clipboard of macOS, its keychain unless you open `~/Library/Keychains`, and the terminals that are open. Sockets that the prover makes itself work. It can end no process but those it started.
- **A harness that cannot run in this sandbox**, for instance because it starts one of its own, needs `--no-prover-sandbox`, which is possible only with `--network model-api`. `run.json` then says that the proofs were not hidden, and that the prover read none is the word of whoever runs it.

## What a run records

| File | Content |
| --- | --- |
| `run.json` | The commits, the chosen problems, the limits, the number of trials and of jobs, the prover's command, model and harness, the network setting, whether the proofs were hidden, what was opened to the prover, the machine |
| `problems.json` | The list of the environment that was used, with the version of every statement |
| `results.jsonl` | One record for each trial of each problem |
| `summary.json` | The totals |
| `solutions/<id>/<trial>/` | The solution |
| `logs/<id>/<trial>/` | The prover's output, its `usage.json` and `logs/`, what was measured of it, and the verdict of the judge |

| Field of a record | Meaning | From |
| --- | --- | --- |
| `outcome` | `solved`, `unsolved` or `error` | The verifier |
| `stage`, `reason` | Where an unsolved trial stopped: `no_submission`, `timeout`, `compile`, `export` or `verify` | The judge |
| `seconds`, `timed_out` | The wall-clock time from the start of the prover to its exit | Measured by the script |
| `phases` | When the prover and the judge started and finished, and the commits that judged | Measured by the script |
| `tokens`, `cost_usd`, `model` | What `usage.json` said. A value that was not reported is `null`, not 0 | Reported by the prover |

A solved trial counts 1 and an unsolved one 0. An `error` is a trial without a result, for instance because the prover did not start or the judge could not run. It counts neither way and is run again when the run is continued. If its prover had finished, only the judgment is repeated, on the same solution: another attempt would favour the trials that had something to judge.

The share of solved trials is of all the trials that `run.json` plans. As long as one of them is neither solved nor unsolved, the summary gives no share and says how many are missing: the shortest problems run first, so a part of a run would look better than the whole.

The summary also gives the time and the tokens, in all and as the median on solved problems. They stand beside the share and are never folded into it. The solved trials are counted for each type of problem, each model and each criterion, and for the problems with and without `implied_by`.

`python3 score.py RUN` prints the summary again. With `--since` and a day, written as `2027-01-01`, it counts only the problems first verified on that day or later.

## Judging

```sh
python3 judge.py TARGET SOLUTION
```

`TARGET` is the id of a problem, and `SOLUTION` a directory with `Submission.lean`, or one Lean file. The judge writes a workspace of its own, the same that a prover of the problem gets, puts only `Submission.lean` and the Lean files under `Submission/` into it, and builds and exports them there. It then runs `verifier/check.py TARGET --submission-export` of Lean4QIntegrability, which compares the export with the proposition that it generates itself, checks the axioms and replays the proof with `leanchecker`. The exit status is 0 for `verified`, 1 for `rejected`, and 2 when the solution could not be judged.

- Compiling a Lean file runs the code it holds. The judge compiles and exports a solution in a sandbox that has no network access, can write only to a temporary directory made for this solution, and can read only that directory, mathlib, Lean and the system. When a step is over, every process that the solution left in the sandbox is ended. Without a working sandbox the judge refuses, unless `--no-sandbox` is given.
- The judge's own files, the export and the files of the verifier are in a directory that the solution cannot write to. Outside the sandbox, nothing reads or writes the solution's directory once the solution is in it.
- Nothing a prover did to its workspace reaches the judgment. A solution to a changed definition is rejected, because the verifier does not read the proposition from the environment.
- A solution on which the verifier breaks down is rejected. If the system killed the verifier, most likely for lack of memory, the solution is not judged: judge it again on a machine with more.

### Solutions made elsewhere

A harness that cannot be wrapped as a local command writes its solutions to `RUN/solutions/<id>/<trial>/`, and optionally a `usage.json` to `RUN/logs/<id>/<trial>/`, which may also hold `seconds`. For a trial that found no solution, leave an empty directory. Without one the trial counts as missing, and the run has no share.

```sh
python3 score.py RUN --judge --network model-api --model MODEL --harness HARNESS
```

The first `--judge` writes `run.json`. It takes the options that choose problems, and `--trials`, to say what was tried: all problems once, unless they say otherwise. Only these trials are judged. A later `--judge` judges what was added. It may repeat these options but not change them, and it needs an environment of the same commits.

### Checking a run

A run holds its solutions, so anyone can judge them again. The exit status is 0 only if there are results and every one is confirmed: the same outcome, the same solution and the same version of the statement.

```sh
python3 score.py RUN --rejudge
```

## Limitations

- The reference proofs are public, so a score on problems older than a model's training cutoff says little. `--since` makes it less likely that a model has seen a proof, and does not exclude it: a proof can have been public before its merge, in a branch, a pull request or a paper, and about half of the later proofs use one that was merged earlier.
- The problems are not independent, and their difficulty is not measured. So far a model has tried only seven short ones, so the standard time limit is provisional too, and the rules that leave problems out will grow.
- Tokens and cost are reported by the prover. Time depends on the machine and on the speed of the model's API.
- `--network model-api` is declared, not enforced. A prover with network access can reach the reference proofs.
- What `--readable` and `--writable` open is open with all that lies in it, except for what the table above says is always hidden. A prover finds a proof that lies there, for instance in another clone of Lean4QIntegrability or in the transcripts of an agent that worked on it. It may also read the directories of the system and the environment variables of the script, so start `run.py` without keys in them that the prover does not need.
- What a prover may write to with `--writable` can carry notes to a later trial and change what other programs of the same account do. Run a prover you do not trust under an account or on a machine of its own, and judge its solutions again elsewhere with `--rejudge`.
- With `--network model-api` on Linux, a service that listens on an abstract socket, which has no file, stays in reach. So does one that starts while a prover works, if its socket lies in a directory that is open to the prover.
- On macOS the sandbox allows whatever it does not deny by name, so it is weaker than on Linux against a program written to break out of it.
- With `--no-prover-sandbox` or `--no-sandbox`, a process that detached itself is not found when its time is over, and goes on.
- Every problem file and `problems.json` carry a canary string that asks for the benchmark to be kept out of training data. It is a request and enforces nothing.

If a statement does not say what the model or the criterion means, report it to [Lean4QIntegrability](https://github.com/rainshed/Lean4QIntegrability/blob/main/CONTRIBUTING.md#reviews-and-issue-reports). A corrected definition changes `statement_sha256`, and the problem becomes a new version of itself.

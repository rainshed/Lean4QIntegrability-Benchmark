# 细节

[English](details.md) | 中文

这里写 [README](../README.zh.md) 没有写的内容：题目怎样生成，证明者怎样运行、受到哪些限制，一次运行记录什么，解答怎样判定。命令中的 `RUN` 是一次运行的目录，例如 `local/runs/my-run`。

## 题目怎样生成

`build.py` 列出 Lean4QIntegrability 的生成器陈述的命题，留下在 `catalog/results/` 中有验收记录的，再去掉 [excluded.toml](../excluded.toml) 排除的。它为余下的每条命题写出一个小的 Lake 包。

| 工作区的内容 | 包括什么 |
| --- | --- |
| `Submission.lean` | 题目 |
| `Lean4QIntegrability/Core/` | 基础部分：算符、链、自旋和判据的框架，连同它们的基础引理。这些是完整的文件，每道题目都相同 |
| `Lean4QIntegrability/` 下的其他模块 | `Models/`、`Criteria/` 和 `Tasks/` 中构成这道题目的命题的那些定义，没有别的 |
| mathlib，含源码 | 全部 |
| `README.md` | 规则，以及怎样编译和检查解答 |

其中没有 `Results/`、`Knowledge/`、`catalog/` 或 `tasks/registry/` 的任何内容，证明、证明用的引理和论证都在那里。其中也没有别的题目。

- **命题由什么构成，从 Lean 读取。** [Statements.lean](../Statements.lean) 沿着命题用到的常量往下找，[sources.py](../sources.py) 保留这些常量所在的声明，把其余的从文件中去掉。模块保留原名，所以每个常量仍是验证器所对照的那一个。
- **基础部分由命题决定。** 只要有一条命题用到 `Core/` 的某个模块，它就会给所有题目。[shared.toml](../shared.toml) 列出这些模块。如果它们变了，`build.py` 会停下来：给所有题目的模块可能包含某个证明的大部分内容，所以要有人先看一看。
- **命题用到 `Results/` 或 `Knowledge/` 的内容时，脚本报错。**

### 哪些命题不出题

| 排除 | 理由 |
| --- | --- |
| `scope_le`、`same_scope`、`specialization`、`covers` | 它们只比较适用范围、指出一个特例，或说若干判据合起来能判定一族模型 |
| `whole`，它说一个子域没有条件 | 其中凡是成立的，`fun _ => trivial` 都能证明 |
| 关于自由自旋和纵场 Ising 链的 `claim` | 格点之间没有相互作用，或哈密顿量的各项彼此对易 |

要排除更多命题，就加一条规则，写明题目的字段和它们的值。不符合任何命题的规则会报错。新的平凡模型需要手动加入。

### 题目清单

`local/build/problems.json` 列出全部题目。它记录本仓库的提交和 Lean4QIntegrability 的提交、两者当时是否有未提交的改动、工具链和共有的模块。

| 题目的字段 | 含义 |
| --- | --- |
| `id` | 目标名，与 `catalog/results/` 中相同 |
| `kind`，以及从 `model` 到 `criteria` 的各字段 | 命题说的是什么，取自生成器的清单 |
| `module`、`statement` | 陈述命题的 Lean 模块和常量 |
| `file` | 题目文件在环境中的位置 |
| `statement_sha256` | 命题连同构成它的一切由验证器导出后的哈希。它变化时，这道题目成为自己的新版本，旧版本上的结果不沿用。改动注释或命题没有用到的定义，不会改变它 |
| `first_verified` | 验收记录合并进 Lean4QIntegrability 的 `main` 的日期。Git 认为由另一条记录改名而来的记录，沿用那一条的日期。在历史被截断的检出中为 `null` |
| `implied_by` | 生成器能由其他已验收的命题拼出证明时才有，每种拼法一个列表。这些命题都不给证明者，其中许多也不是题目。没有这个字段的题目，仍可能与别的题目共用同一个论证 |
| `reference_lines` | 题目的长度：参考证明读到而工作区中没有的 Lean4QIntegrability 代码行数。按整个文件计，所以是参考证明的上限。它不衡量难度：别的证明可能短得多 |

### `build.py` 的选项

| 选项 | 含义 |
| --- | --- |
| `--output` | 不写到 `local/build`，而写到另一个目录 |
| `--check` | 还单独编译每道题目，并把导出的命题与已验收的命题对照。`checked.json` 记下已通过的题目，直到其中有文件改变 |
| `--jobs` | `--check` 同时编译几道题目 |
| `--archive` | 还把环境打包，包中没有 mathlib。解包后要在其中运行 `lake exe cache get` |

环境通过链接使用 Lean4QIntegrability 检出中的 mathlib。如果环境的命题、工具链或 mathlib 与那个检出的不同，`run.py` 和裁判脚本都会拒绝它：移动子模块之后要重新生成。

## 运行证明者

证明者是一条命令。每道题目的每次试验启动它一次，启动时位于一个全新的工作区，其中的命题已经编译好。命令中写到的文件从启动 `run.py` 的位置查找，所以 `--prover "python3 prove.py"` 可以使用。证明者要放在 `project/`、`local/build/` 和 `local/runs/` 之外，因为它们对它隐藏。

| 证明者得到 | 内容 |
| --- | --- |
| `BENCHMARK_PROBLEM` | 题目的 id |
| `BENCHMARK_TRIAL` | 试验的序号，从 1 开始 |
| `BENCHMARK_TIME_LIMIT` | 它可用的秒数。时间一到，它和它启动的一切都被终止，此时已写出的内容照常判定 |

| 证明者可以写 | 内容 |
| --- | --- |
| `Submission.lean`、`Submission/**.lean` | 解答。`Submission.lean` 没有导入的模块和符号链接都不起作用 |
| `usage.json` | `model`、`input_tokens`、`output_tokens`、`cache_read_tokens`、`cache_write_tokens`、`reasoning_tokens` 和 `cost_usd` 中的任意几项。输入 token 不含两项缓存计数，推理 token 是输出 token 的一部分。只有输入和输出都报告了，一次试验的总数才算已知 |
| `logs/` | 任何值得保留的东西，例如 agent 的对话记录 |

退出状态 75 表示证明者没能工作，例如登录过期或额度用完。此时无论证明者留下了什么，这次试验都是 `error`，继续运行时会重新尝试。它不用于没有找到证明的情形。其他退出状态都不决定任何结果。如果退出状态不是 0 又没有解答，报告会提醒：证明者可能从未真正工作过。

启动第一个证明者之前，`run.py` 先检查解答能否判定。它把环境与 Lean4QIntegrability 对照，编译还缺的部分，再判定一道没有动过的题目，它必须因为 `sorry` 而被拒绝。每次试验之前，它还检查工作区陈述的正是已验收的命题。只有计划的试验全部有了结果，退出状态才是 0。

### `run.py` 的选项

| 选项 | 含义 |
| --- | --- |
| `--smoke` | 每种类型中最短的一道，用来检查证明者是否接好。最短的题目仍超过 1000 行的类型不出题 |
| `--min-lines`、`--max-lines` | `reference_lines` 落在这个范围内的题目 |
| `--ids`、`--ids-file` | 指定的题目 |
| `--time-limit` | 每道题目的秒数。标准是 3600，用别的时限时运行会写明 |
| `--trials`、`--jobs` | 每道题目试几次，以及同时运行几个证明者。它们在同样的时限内共用一台机器 |
| `--judge-timeout` | 一份解答的编译、导出和验证各可用多少秒。标准是 1800 |
| `--network` | 必须给出，见下文 |
| `--readable`、`--writable` | 除工作区之外对证明者开放什么 |
| `--no-prover-sandbox`、`--no-sandbox` | 不用沙箱运行证明者，或不用沙箱编译它的解答 |
| `--model`、`--harness`、`--harness-version`、`--notes` | 读结果的人应当知道的信息 |
| `--environment` | 不用 `local/build/environment`，而用另一个环境。`judge.py` 和 `score.py` 也接受它 |
| `--keep-workspaces` | 保留每次试验的工作区，以便查看证明者做了什么 |

按 Ctrl-C、用 `kill` 或关闭终端都会结束这次运行和它的证明者，正在进行的试验不留记录。用相同的参数和相同的 `--output` 可以继续。如果提交、题目、命题、各项时限、同时运行的个数、网络设置、证明者、模型、harness、沙箱或开放的路径与 `run.json` 所写的不同，就会被拒绝。`--notes` 可以不同，裁判的时限也算在各项时限里。

### 网络

| `--network` | 含义 |
| --- | --- |
| `none` | 证明者的进程没有网络访问，由沙箱保证 |
| `model-api` | harness 访问它的模型的 API，除此之外什么都不访问。这一点无法检查，它是运行者的声明 |

### 沙箱

无论取哪个值，证明者都在沙箱中运行（macOS 上是 `sandbox-exec`，Linux 上是 `bwrap`），沙箱只开放证明和程序运行所需的内容。

| 文件 | 证明者可以 |
| --- | --- |
| 它的工作区，以及由 `TMPDIR` 指出、试验结束后删除的临时目录 | 读和写 |
| `--writable` 指定的路径 | 读和写 |
| mathlib 及其依赖的包、Lean，以及运行脚本的 Python | 读 |
| 命令中写到的文件，以及 `--readable` 指定的路径 | 读 |
| 系统目录，例如 `/usr`、`/etc` 和 `/opt`，在 macOS 上还有 `/System`、`/Library` 和 `/Applications` | 读 |
| 其他一切，例如主目录和其他项目 | 都不可以 |
| Lean4QIntegrability 的检出连同它的各个 worktree 和历史、`local/build`、`local/runs` 和这次运行，即使位于已开放的目录中 | 都不可以，因为其中有证明、题目和解答 |

- **`--readable`** 给出 harness 的安装目录，除非那是系统目录。沙箱只开放命令中写到的文件，不开放它们旁边的文件。
- **`--writable`** 给出 harness 存放东西的目录，例如登录信息或缓存。证明者留在那里的东西会保留到之后的试验，所以只给 harness 必需的路径。请为 agent 准备一个专供 benchmark 使用的状态目录，不要用你日常工作的那一个：那里可能有写着证明的对话记录。
- **本机的服务**，例如 Docker、会话总线或 `tmux`，证明者接触不到，因为它们可以在沙箱外启动程序。macOS 的剪贴板、钥匙串（除非你开放 `~/Library/Keychains`）和已经打开的终端也是如此。证明者自己建立的套接字可以使用。它只能终止自己启动的进程。
- **无法在这个沙箱里运行的 harness**，例如它要启动自己的沙箱，需要 `--no-prover-sandbox`，这只能与 `--network model-api` 同用。此时 `run.json` 会写明参考证明没有被隐藏，证明者没有读过它们就只是运行者的声明。

## 一次运行记录什么

| 文件 | 内容 |
| --- | --- |
| `run.json` | 各提交，所选的题目，各项时限，试验次数和同时运行的个数，证明者的命令、模型和 harness，网络设置，证明是否隐藏，对证明者开放了什么，机器 |
| `problems.json` | 所用环境的题目清单，含每条命题的版本 |
| `results.jsonl` | 每道题目的每次试验一条记录 |
| `summary.json` | 汇总 |
| `solutions/<id>/<trial>/` | 解答 |
| `logs/<id>/<trial>/` | 证明者的输出、它的 `usage.json` 和 `logs/`、对它的测量，以及裁判脚本的结论 |

| 记录的字段 | 含义 | 来源 |
| --- | --- | --- |
| `outcome` | `solved`、`unsolved` 或 `error` | 验证器 |
| `stage`、`reason` | 未解出的试验停在哪里：`no_submission`、`timeout`、`compile`、`export` 或 `verify` | 裁判脚本 |
| `seconds`、`timed_out` | 从证明者启动到它退出的墙钟时间 | 由脚本测量 |
| `phases` | 证明者和裁判脚本各自的起止时刻，以及判定时的各提交 | 由脚本测量 |
| `tokens`、`cost_usd`、`model` | `usage.json` 中所写的内容。没有报告的值是 `null`，不是 0 | 由证明者报告 |

解出的试验计 1，未解出的计 0。`error` 是没有结果的试验，例如证明者没有启动，或裁判脚本无法运行。它两边都不计，继续运行时会重新运行。如果它的证明者已经做完，则只对同一份解答重新判定：再试一次会偏向那些留下了解答的试验。

解出试验的比例以 `run.json` 计划的全部试验为准。只要其中还有一次既非解出也非未解出，汇总就不给比例，并写明缺多少次：最短的题目最先运行，所以只看一部分会比全部更好看。

汇总还给出用时和 token 的总数，以及它们在解出题目上的中位数。它们与比例并列，从不折算进比例。解出的试验按题目类型、模型和判据，以及按有无 `implied_by`，分别计数。

`python3 score.py RUN` 重新打印汇总。加上 `--since` 和一个日期（写成 `2027-01-01`）时，它只统计在那一天或之后首次验收的题目。

## 判定

```sh
python3 judge.py TARGET SOLUTION
```

`TARGET` 是题目的 id，`SOLUTION` 是一个含有 `Submission.lean` 的目录，或一份 Lean 文件。裁判脚本写出一个它自己的工作区，与这道题目的证明者得到的相同，只把 `Submission.lean` 和 `Submission/` 下的 Lean 文件放进去，在那里编译并导出。然后它运行 Lean4QIntegrability 的 `verifier/check.py TARGET --submission-export`。验证器把导出的证明与它自己生成的命题对照，检查公理，并用 `leanchecker` 重放证明。退出状态 0 表示 `verified`，1 表示 `rejected`，2 表示这份解答无法判定。

- 编译 Lean 文件会运行其中的代码。裁判脚本在沙箱中编译并导出解答，沙箱没有网络访问，只能写入为这份解答建立的临时目录，也只能读取这个目录、mathlib、Lean 和系统。每一步结束时，解答留在沙箱里的所有进程都被终止。没有可用的沙箱时裁判脚本拒绝判定，除非给出 `--no-sandbox`。
- 裁判脚本自己的文件、导出的证明和验证器的文件都放在解答无法写入的目录里。解答放入它的目录之后，沙箱外的任何东西都不再读写那个目录。
- 证明者对它的工作区所做的任何事都不会进入判定。针对被改动的定义写出的解答会被拒绝，因为验证器不从环境读取命题。
- 使验证器崩溃的解答被拒绝。如果是系统终止了验证器（多半因为内存不足），这份解答不算已判定：请换一台内存更大的机器重新判定。

### 在别处做出的解答

无法包装成本地命令的 harness 把解答写到 `RUN/solutions/<id>/<trial>/`，并可以把一份 `usage.json` 写到 `RUN/logs/<id>/<trial>/`，其中还可以有 `seconds`。没有找到解答的试验要留一个空目录，否则它算缺失，这次运行就没有比例。

```sh
python3 score.py RUN --judge --network model-api --model MODEL --harness HARNESS
```

第一次 `--judge` 写出 `run.json`。它接受选择题目的各选项和 `--trials`，用来说明试过什么：不给时表示全部题目各试一次。只有这些试验会被判定。之后再用 `--judge` 会判定新加入的解答。它可以重复这些选项，但不能改变它们，并且需要相同提交的环境。

### 复核一次运行

一次运行保存着它的解答，所以任何人都可以重新判定。只有存在结果并且每一条都得到确认时，退出状态才是 0：结论相同，解答相同，命题的版本也相同。

```sh
python3 score.py RUN --rejudge
```

## 局限

- 参考证明是公开的，所以在早于模型训练截止日期的题目上，成绩说明不了多少。`--since` 降低了模型见过证明的可能，但不能排除：证明在合并之前就可能已在分支、PR 或论文中公开，而且较晚的证明中约有一半用到了更早合并的证明。
- 题目之间不独立，难度也没有测过。到目前为止模型只试过七道较短的题目，所以标准时限也是暂定的，排除题目的规则还会增加。
- token 和花费由证明者报告。用时取决于机器和模型 API 的速度。
- `--network model-api` 是声明，没有强制手段。能联网的证明者可以接触到参考证明。
- `--readable` 和 `--writable` 开放一个目录时，其中的一切都随之开放，只有上表所说始终隐藏的内容除外。如果那里有证明，证明者就能找到，例如在 Lean4QIntegrability 的另一个克隆里，或曾为它工作的 agent 的对话记录里。它还可以读系统目录和脚本的环境变量，所以启动 `run.py` 时，环境变量里不要有证明者用不到的密钥。
- 证明者写入 `--writable` 路径的东西，可能把笔记带给之后的试验，也可能改变同一账户下其他程序的行为。不信任的证明者应当在单独的账户或机器上运行，并在别处用 `--rejudge` 重新判定它的解答。
- 在 Linux 上使用 `--network model-api` 时，监听抽象套接字（没有对应文件）的服务仍然可以接触到。证明者工作期间才启动的服务，如果它的套接字位于对证明者开放的目录里，也是如此。
- macOS 上的沙箱允许一切没有点名禁止的行为，所以对专门设法逃出它的程序，它比 Linux 上的弱。
- 使用 `--no-prover-sandbox` 或 `--no-sandbox` 时，自行脱离的进程在时限到时不会被发现，会继续运行。
- 每个题目文件和 `problems.json` 都带有一个 canary 字符串，请求不要把 benchmark 用于训练数据。它只是请求，没有任何强制力。

如果一条命题没有表达出模型或判据的原意，请向 [Lean4QIntegrability](https://github.com/rainshed/Lean4QIntegrability/blob/main/CONTRIBUTING.zh.md#审核和报错) 报告。定义修正后 `statement_sha256` 随之变化，这道题目成为自己的新版本。

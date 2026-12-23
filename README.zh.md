# Lean4QIntegrability Benchmark

[English](README.md) | 中文

本 benchmark 衡量证明者（人或 AI）只凭定义、用 Lean 4 证明量子可积性命题的能力。这些命题就是 [Lean4QIntegrability](https://github.com/rainshed/Lean4QIntegrability) 中已验收的命题。

本仓库不存放任何题目。所有题目都由脚本在你的机器上生成，来源是本仓库以子模块 `project` 指定的 Lean4QIntegrability 提交。按目前的提交共有 202 题。一份解答算不算证明，由 Lean4QIntegrability 的验证器判定。

## 快速开始

需要 macOS 或 Linux、约 12 GB 磁盘空间、Git、Python 3.11 或更高版本，以及 [elan](https://github.com/leanprover/elan)，它会自动装好对应版本的 Lean。不支持 Windows。

```sh
git clone --recurse-submodules https://github.com/rainshed/Lean4QIntegrability-Benchmark.git
cd Lean4QIntegrability-Benchmark
(cd project && lake exe cache get)
python3 build.py
python3 run.py --prover "python3 examples/tactics.py" --network none --smoke
```

第三条命令下载编译好的 mathlib，那 12 GB 大部分是它。`build.py` 生成题目。`run.py` 对每道选中的题目启动一次证明者，判定它写下的内容，并打印报告。示例证明者只试几个通用的策略，并不指望它解出题目：报告出现，就说明一切都装好了。

### Linux

证明者和它的解答都在沙箱中运行。在 Linux 上，沙箱是软件包 `bubblewrap` 提供的 `bwrap`，它需要非特权用户命名空间。Ubuntu 24.04 及更高版本只对有相应 AppArmor 配置的程序开放它。请为 `bwrap` 加上这样的配置，或用 `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` 对整台机器解除限制。macOS 自带沙箱。

## 运行你的证明者

证明者是一条命令。每道题目启动它一次，启动时位于这道题目自己的目录，有 3600 秒，它把证明写进 `Submission.lean`。

```sh
python3 run.py --prover ~/my_agent/prove.sh --readable ~/my_agent \
    --network model-api --model MODEL --harness HARNESS --output local/runs/my-run
```

- `--network none` 切断网络。`--network model-api` 用于要调用模型 API 的 agent。
- 证明者只看得到自己的目录、mathlib、Lean 和系统，看不到磁盘上的其他内容。`--readable` 开放 agent 的安装目录，`--writable` 开放它存放状态的目录。
- 不给 `--smoke`、`--ids` 或长度范围时，尝试全部题目。停下的运行用相同的参数再次启动即可继续。

[examples/tactics.py](examples/tactics.py) 示范证明者怎样使用它的目录。[docs/details.zh.md](docs/details.zh.md) 写有全部选项、证明者可以报告什么、怎样提交在别处做出的解答，以及怎样复核别人的运行。

## 一道题目

一道题目是一份陈述一条定理的文件。

```lean
import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
open Lean4QIntegrability
theorem submission : Tasks.XXZ.ReshetikhinCondition.periodic.zeroField := by sorry
```

解答要证明同一个 `submission`，可以在 `Submission/` 下加入自己的模块。它只能使用 `propext`、`Quot.sound` 和 `Classical.choice` 三条公理。在以 `module` 开头的文件里，定理必须写成 `public theorem`。

| 题目说的是 | `kind` |
| --- | --- |
| 一个模型满足某条可积性判据、不满足它，或不在它的适用范围内 | `claim` |
| 满足一条判据的，也满足另一条，或不满足另一条 | `implies`、`excludes` |

证明者得到命题、构成命题的定义、所有题目共有的 Lean4QIntegrability 基础部分，以及 mathlib。它得不到任何证明、为证明而写的引理，或其他题目。

[excluded.toml](excluded.toml) 排除不适合出题的命题，每条规则都附有理由：格点之间没有相互作用或哈密顿量各项彼此对易的模型，以及只比较适用范围、指出特例或把判据合起来的命题。[shared.toml](shared.toml) 列出基础部分。

## 规则

- **不联网。** 参考证明是公开的。agent 可以访问它的模型的 API，除此之外什么都不能访问：不得搜索网页、抓取页面或克隆仓库。
- **只试一次。** 同一道题目的多次试验按平均值报告，不取其中最好的一次。
- **只凭定义。** 证明者只用它的目录里有的东西。

## 报告成绩

`run.py` 打印解出题目的比例、用时，以及证明者报告的 token。报告这个比例时，一并给出 `run.json` 记录的内容：两个提交、所选的题目、时限、试验次数、同时运行的个数、模型、harness、网络设置，以及对证明者开放了什么。这些全都一致时，两个成绩才可以比较。

- **模型可能见过证明。** 请另外用 `python3 score.py RUN --since 2027-01-01` 报告在模型训练截止日期之后验收的题目。即使是这些题目也不全是新的：较晚的证明中约有一半用到了更早公开的证明。
- **题目之间不独立。** 许多题目共用同一个论证。按目前的提交，202 题中有 136 题说的是同一族自旋 1/2 链。所以成绩比题目数看上去的更不确定。

## 哪些内容只留在你的机器上

只属于一台机器的内容都在 `local/` 下，Git 会忽略它。

| 路径 | 内容 |
| --- | --- |
| `local/build/` | 题目和编译它们的环境 |
| `local/runs/` | 各次运行：解答、日志、成绩 |
| `local/settings.toml` | 可选的设置，例如你已有的 Lean4QIntegrability 检出的路径，或你的证明者的选项。从复制 [settings.example.toml](settings.example.toml) 开始 |

密钥和登录信息请放在证明者那里，不要放在这里。公布一次运行之前，先看一遍它的日志：里面有你机器上的路径，以及证明者打印的一切内容。运行中还有解答，在网上找到它们的人就不再是靠证明解出题目了。

## 跟随 Lean4QIntegrability

Lean4QIntegrability 不知道这个 benchmark 的存在。在移动子模块之前，那边的改动不会影响这里。

```sh
git -C project fetch origin
git -C project checkout origin/main
(cd project && lake exe cache get)
python3 build.py --check
```

`--check` 单独编译每道题目，并与已验收的命题对照。第一次大约需要二十分钟，之后只检查有变化的题目。新验收的命题按同样的规则成为题目。如果某条规则不再适用，或共有的基础部分变多了，`build.py` 会停下来，让人先看一看。然后提交 `project`。每次运行都记录提交，所以以前的成绩仍有明确的含义。

## 修改本仓库

```sh
python3 -m unittest discover -s tests
python3 tests/end_to_end.py
```

第一条命令不需要 Lean。它还检查所有文件都不含你机器上的路径、密钥或私人邮箱：每次推送之前请先运行它。第二条命令判定一份真实的证明和几份假证明。CI 会运行这两条命令，在一台空机器上照「快速开始」走一遍，并检查每道题目。修改一个页面时，两种语言要一起改。

许可证是 [Apache 2.0](LICENSE)，与 Lean4QIntegrability 相同。

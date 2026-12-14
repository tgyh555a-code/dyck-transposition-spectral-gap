# Dyck 路径换位谱隙的 Lean 证明

2026-12-14 · Lean 4.19.0 · Mathlib 4.19.0

## 主定理

以正方差函数的瑞利商最小值定义谱隙。[RealGap.lean](../lean/RealGap.lean) 在实数域中给出以下三个 `IsLeast` 定理。每个结论都包括对所有函数的下界和一个能达到这个下界的正方差函数。

| 定理 | 参数 | 最小值 |
|---|---|---|
| `DyckGraph.real_graph_gap` | 广义图，头块大小 a ≥ 2，秩 r ≥ 1 | a + r − 1 |
| `DyckGraph.real_dyck_gap` | Dyck 词，半长 n ≥ 2，每条合法换位边速率为 1 | n |
| `DyckGraph.real_proposal_gap` | 均匀提议所有无序位置对，无效提议停留 | 1 / (2n − 1) |

[DyckWords.lean](../lean/DyckWords.lean) 以长度 2n 的词中上步的位置集合表示路径。它要求恰有 n 个上步，并且每个长度 m 的前缀至少含 m/2 个上步。两个词相邻当且仅当两个方向的集合差都恰有一个元素。均匀测度下，能量为所有有向邻接对的函数差平方之和除以两倍顶点数。提议链的定义再除以无序位置对数 `(2*n).choose 2`，原地停留贡献零。这里验证的是庞加莱谱隙，没有对绝对谱隙或混合时间作出结论。

## 证明路线

1. [ConcreteGraph.lean](../lean/ConcreteGraph.lean) 和 [Layers.lean](../lean/Layers.lean) 定义有限顶点和换位边，证明删除首槽后的两层构成不交并，层内邻接保持不变。
2. [Potential.lean](../lean/Potential.lean) 用缩短头块后可合法插入的位置数作为辅助量。证明只需固定头块的前 a−2 个位置。[Incidence.lean](../lean/Incidence.lean)、[Counting.lean](../lean/Counting.lean) 和 [Weights.lean](../lean/Weights.lean) 证明跨层度数、公共星形中心的唯一性和精确权重。双重计数给出了归纳所需的均值。
3. [Split.lean](../lean/Split.lean) 和 [Clone.lean](../lean/Clone.lean) 分别为单槽与两槽归纳构造具体数据。后者保留了两份子图函数差的平方项，抵消方差中的对应项。[RankTwo.lean](../lean/RankTwo.lean) 用位置与二元组的关联关系证明能量下界。[Poisson.lean](../lean/Poisson.lean) 给出第 2 秩的协方差界。
4. [Schur.lean](../lean/Schur.lean) 证明整数消元判据的正确性。[Case33.lean](../lean/Case33.lean) 和 [Case43.lean](../lean/Case43.lean) 用 `decide +kernel` 验证完整顶点枚举与矩阵证书。[Certified.lean](../lean/Certified.lean) 把整数二次型还原为所需的能量和协方差不等式。
5. 对 165 个顶点的 (4,4)，[SmallRanks.lean](../lean/SmallRanks.lean) 先由子图估计得到能量下界。[Data44.lean](../lean/Data44.lean) 在全部顶点上核对整数解的方程、零均值和加权和。[GraphLower.lean](../lean/GraphLower.lean) 由此证明协方差界，填齐 [Induction.lean](../lean/Induction.lean) 的所有输入。Python 复算程序不参与 Lean 证明。
6. [Sharp.lean](../lean/Sharp.lean) 用最后两个位置的占用指标之差达到下界。[DyckWords.lean](../lean/DyckWords.lean) 证明删去固定首尾步的双射，转移邻接、能量和方差。核心定理对任意线性有序域成立。[RealGap.lean](../lean/RealGap.lean) 将其特化到实数。

## 复现与核查

准备 Python 3.10 以上版本、Lean 4.19.0 和已经构建的 Mathlib 4.19.0。实数特化使用 Mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。在仓库根目录运行以下命令。脚本不会下载依赖。

```sh
python -B lean/verify_lean.py --mathlib PATH_TO_MATHLIB_CHECKOUT --real --replay
```

- 默认从空临时目录编译 43 个核心模块，检查指定定理的 127 份公理报告。脚本对警告报错，允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
- `--real` 另编译实数特化并检查 3 份报告，需要 `Mathlib.Data.Real.Basic`。`--replay` 用 [Replay.lean](../lean/Replay.lean) 在仅加载外部依赖的环境中重放 43 个核心模块的安全声明。可用 `--lean PATH_TO_LEAN` 直接选择已安装的 Lean 4.19.0 可执行文件。
- [LEAN-REPORT.txt](../lean/LEAN-REPORT.txt) 记录核心模块的干净构建。[REAL-REPORT.txt](../lean/REAL-REPORT.txt) 记录单独编译的实数特化。[REPLAY-REPORT.txt](../lean/REPLAY-REPORT.txt) 记录本地核心模块的独立内核重放。三项分别执行。大型整数检查耗时较久，内存峰值可达数 GB。
- [reconstruct44.py](../scripts/reconstruct44.py) 从原始标号图重建 165 个整数，便于复核生成过程。即使修改或删除全部 Python 证书生成程序，Lean 定理也只依赖 Lean 源码和外部数学库。

## Review notes

The theorems in [RealGap.lean](../lean/RealGap.lean) state the exact minimum of the energy-to-variance ratio on real-valued functions of positive variance. The Dyck-word theorem uses every prefix condition. The scaled energy divides by the number of all unordered position pairs. The proof of the sharp constant includes an explicit nonconstant equality case.

The 13 December manuscript and its extracted-build log document an earlier stage. The Lean proof uses a fixed marking, an insertion count, two exact matrix checks, and a Poisson witness for the largest exceptional graph. It establishes the stated inequalities and attainment without external graph hypotheses. Earlier work and the provenance of the method are recorded in [PRIORITY.md](PRIORITY.md). Machine verification does not establish priority or replace independent review of the correspondence with the original problem.

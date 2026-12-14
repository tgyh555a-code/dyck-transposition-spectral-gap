# Dyck 路径的精确换位谱隙 / Exact transposition gap on Dyck paths

[中文证明 PDF](paper/proof-zh.pdf) · [English proof PDF](paper/proof.pdf) · [查新与优先权边界 / Prior work](docs/PRIORITY.md) · [Lean 验证范围 / Lean scope](docs/LEAN-SCOPE.md)

**Lean 4 形式化证明，2026-12-14。** 对半长 $n ≥ 2$ 的 Dyck 路径，合法换位图的单位速率庞加莱谱隙是 $n$，均匀提议所有无序位置对时的谱隙是 $1/(2n-1)$。广义图 $G(a,r)$ 的谱隙为 $a+r-1$。三个结果均有下界和取等证明。实数版主定理见 [RealGap.lean](lean/RealGap.lean)，模型和归一化见 [DyckWords.lean](lean/DyckWords.lean)。

**Lean 4 proof, 14 December 2026.** The main results give the sharp Poincaré constants, with an explicit minimizing function, for the generalized graphs and for Dyck words. They address the question in [Najmias and Tetali, §6(2)](https://arxiv.org/abs/2612.13484v1). The PDFs are the 13 December drafts. The [verification notes](docs/LEAN-SCOPE.md) explain the differences in the Lean proof and record the checks.

查新报告记录了一份早于原 arXiv 论文的 9 月混合时间预印本。它研究相关链的 $\Theta(n\log n)$ 混合时间，没有声称证明精确谱隙 $n$。同题公开目录中已有多项核心分层、星形比较和克隆引理。本稿不声称整套方法独立或已经获同行确认。

The priority report documents a September mixing-time preprint that predates the target paper. It treats the related $\Theta(n\log n)$ mixing-time question and does not claim the exact gap $n$. Several core layer, star and cloning lemmas are in the public research dossier. No independent priority claim is made.

## Repository layout

```text
.
|-- README.md
|-- paper/       Manuscript PDFs and LaTeX sources
|-- lean/        Lean modules, verifier and build report
|-- scripts/     Python checks
|-- docs/        Prior-work audit, Lean scope and reproduction logs
|-- .gitignore
|-- .gitattributes
+-- SHA256SUMS
```
## 文件 / Files

| File | 内容 / Contents |
|---|---|
| [proof-zh.pdf](paper/proof-zh.pdf), [proof.pdf](paper/proof.pdf) | 双语研究稿。Bilingual draft. |
| [PRIORITY.md](docs/PRIORITY.md) | 公开查新、先行工作和优先权边界。Prior-work audit and priority caveats. |
| [LEAN-SCOPE.md](docs/LEAN-SCOPE.md) | 主定理、证明路线和复现方法。Theorems, proof structure and reproduction. |
| [LEAN-EXTRACTED.txt](docs/LEAN-EXTRACTED.txt) | 12 月 13 日旧版压缩包的复算记录。Historical build of the 13 December draft. |
| [RealGap.lean](lean/RealGap.lean), [DyckWords.lean](lean/DyckWords.lean), [Sharp.lean](lean/Sharp.lean) | 实值瑞利商、Dyck 词与最优性。Real Rayleigh quotients, word model and sharpness. |
| [GraphLower.lean](lean/GraphLower.lean), [GraphTheorem.lean](lean/GraphTheorem.lean), [Induction.lean](lean/Induction.lean) | 具体图的全部归纳输入与全参数下界。Concrete graph inputs and the all-rank lower bound. |
| [REAL-REPORT.txt](lean/REAL-REPORT.txt), [REPLAY-REPORT.txt](lean/REPLAY-REPORT.txt) | 实数特化及内核重放记录。Real specialization and kernel replay. |
| [reconstruct44.py](scripts/reconstruct44.py) | 重建最大例外图的整数解。Reconstruct the integer witness for the largest exception. |
| [LEAN-REPORT.txt](lean/LEAN-REPORT.txt) | 临时空目录编译日志与文件哈希。Clean-build output and hashes. |
| [certificate.py](scripts/certificate.py) | 三张完整矩阵的整数惯性核验。Exact integer inertia for all three exceptional graphs. |
| [crosscheck.py](scripts/crosscheck.py) | 占用数商图与小参数独立交叉核验。Occupancy-quotient cross-checks. |
| [algebra.py](scripts/algebra.py) | 递推系数和两无限参数区域的符号验证。Recursion and unbounded-range algebra. |
| [CHECKS.txt](docs/CHECKS.txt) | 当前 Python 复算结果。Python reproduction output. |
| [priority-evidence.json](docs/priority-evidence.json) | 公开查新 API 返回的请求时间、网址、校验散列和错误信息。Timestamped source-query records. |
| [search-log.json](docs/search-log.json) | 初始查新日志。Initial search records. |

## 复算 / Reproduction

`certificate.py` 和 `crosscheck.py` 只用 Python 标准库。`algebra.py` 需要 SymPy 1.14：

```sh
python -m pip install sympy==1.14.0
```

```sh
python -B scripts/certificate.py
python -B scripts/crosscheck.py
python -B scripts/reconstruct44.py
python -B scripts/algebra.py
```

准备 Lean 4.19.0 和已构建的 Mathlib 4.19.0，在本目录运行以下命令。

```powershell
python -B lean/verify_lean.py --mathlib PATH_TO_MATHLIB_CHECKOUT --real --replay
```

默认检查 43 个核心模块。两个可选参数分别检查实数特化和重放核心证明。大整数检查需要数分钟和数 GB 内存。详见 [LEAN-SCOPE.md](docs/LEAN-SCOPE.md)。

The verifier builds the 43 core modules in an empty temporary directory. The flags above also check the specialization to real numbers and replay the core declarations in the Lean kernel. The proof requires no Python certificate computation.

## 上传说明 / Publication note

本仓库没有附带 `LICENSE` 文件。公开上传本身不会自动授予他人复用这些代码或稿件的许可。

No `LICENSE` file is included. Making the repository public does not by itself grant permission to reuse its code or manuscript.

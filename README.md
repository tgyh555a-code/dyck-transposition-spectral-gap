# Dyck 路径的精确换位谱隙 / Exact transposition gap on Dyck paths

[中文证明 PDF](proof-zh.pdf) · [English proof PDF](proof.pdf) · [查新与优先权边界 / Prior work](PRIORITY.md) · [Lean 验证范围 / Lean scope](LEAN-SCOPE.md)

**研究稿，2026-12-13。** 本文提出 [Najmias 与 Tetali 第 6 节第 (2) 项](https://arxiv.org/abs/2612.13484v1) 的全称证明方案，结论为 `gap G(a,r)=a+r-1`。对于半长 $n$ 的 Dyck 路径，$G(2,n-1)$ 给出单位速率图拉普拉斯谱隙 $n$。方法采用公开的分层和两槽引理，并发展首次紧前缀协方差的标量递推。没有独立专家审阅或公开优先权。

**Research draft, 13 December 2026.** This presents a proposed all-rank proof of the exact-gap conjecture. It builds on public deletion/contraction and two-slot arguments, then propagates a first-tight-prefix covariance bound. The Lean files verify scalar identities and an abstract induction conditional on explicit graph inputs. The concrete graph construction and its input obligations are not yet formalized.

查新报告记录了一份早于原 arXiv 论文的 9 月混合时间预印本。它研究相关链的 $\Theta(n\log n)$ 混合时间，没有声称证明精确谱隙 $n$。同题公开目录中已有多项核心分层、星形比较和克隆引理。本稿不声称整套方法独立或已经获同行确认。

The priority report documents a September mixing-time preprint that predates the target paper. It treats the related $\Theta(n\log n)$ mixing-time question and does not claim the exact gap $n$. Several core layer, star and cloning lemmas are in the public research dossier. No independent priority claim is made.

## 文件 / Files

| File | 内容 / Contents |
|---|---|
| [proof-zh.pdf](proof-zh.pdf), [proof.pdf](proof.pdf) | 双语研究稿。Bilingual draft. |
| [PRIORITY.md](PRIORITY.md) | 公开查新、先行工作和优先权边界。Prior-work audit and priority caveats. |
| [LEAN-SCOPE.md](LEAN-SCOPE.md) | 精确说明 Lean 已验证和未验证的内容。Verified scope and missing formalization. |
| [LEAN-EXTRACTED.txt](LEAN-EXTRACTED.txt) | 从审阅压缩包解压后的独立复算记录。Reproduction from the extracted review archive. |
| [Covariance.lean](Covariance.lean), [Scalar.lean](Scalar.lean), [Boundary.lean](Boundary.lean), [AllSteps.lean](AllSteps.lean), [Coefficients.lean](Coefficients.lean), [Transfer.lean](Transfer.lean), [Stars.lean](Stars.lean), [Induction.lean](Induction.lean) | Lean 标量恒等式和有前提的抽象归纳。Lean scalar identities and conditional abstract induction. |
| [LEAN-REPORT.txt](LEAN-REPORT.txt) | 临时空目录编译日志与文件哈希。Clean-build output and hashes. |
| [certificate.py](certificate.py) | 三张完整矩阵的整数惯性核验。Exact integer inertia for all three exceptional graphs. |
| [crosscheck.py](crosscheck.py) | 占用数商图与小参数独立交叉核验。Occupancy-quotient cross-checks. |
| [algebra.py](algebra.py) | 递推系数和两无限参数区域的符号验证。Recursion and unbounded-range algebra. |
| [CHECKS.txt](CHECKS.txt) | 当前 Python 复算结果。Python reproduction output. |
| [priority-evidence.json](priority-evidence.json) | 公开查新 API 返回的请求时间、网址、校验散列和错误信息。Timestamped source-query records. |
| [search-log.json](search-log.json) | 初始查新日志。Initial search records. |

## 复算 / Reproduction

`certificate.py` 和 `crosscheck.py` 只用 Python 标准库。`algebra.py` 需要 SymPy 1.14：

```sh
python -m pip install sympy==1.14.0
```

```sh
python -B certificate.py
python -B crosscheck.py
python -B algebra.py
```

从使用 Lean 4.19.0 和 Mathlib 4.19.0 的本地 mathlib checkout 运行：

```powershell
python -B verify_lean.py --mathlib PATH_TO_MATHLIB_CHECKOUT
```

这会在临时空目录重新编译 8 个 Lean 模块。编译通过**不等于**整个猜想已被 Lean 证明。具体范围见 [LEAN-SCOPE.md](LEAN-SCOPE.md)。

The Lean verifier performs a fresh temporary-directory build of eight modules. Its success does **not** mean that the conjecture has been completely formalized. See [LEAN-SCOPE.md](LEAN-SCOPE.md).

## 上传说明 / Publication note

本仓库没有附带 `LICENSE` 文件。公开上传本身不会自动授予他人复用这些代码或稿件的许可。

No `LICENSE` file is included. Making the repository public does not by itself grant permission to reuse its code or manuscript.



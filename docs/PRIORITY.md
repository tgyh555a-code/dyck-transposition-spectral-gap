# 查新、优先权边界与方法归属 / Literature and priority check

查新冻结时间为 **2026-12-13 14:20 UTC（中国标准时间 22:20）**。本轮最后一次公开来源复查约在 14:20 UTC。同题 GitHub 目录递归快照固定于提交 `d8f018ba31af7ea051381156943b131a813fe0b8`，在该快照中取得 17 个 Markdown 文件（总览和 16 篇结果笔记）及 17 个 Python/Lean 源码文件。其后再次查询目录提交记录、原作者仓库、开放问题、arXiv、DataCite 和 OpenAlex。成功与失败响应摘要均保存在 `priority-evidence.json`。

## 结论

- 在所查预印本、期刊索引、GitHub 同题档案、原作者仓库和近期公开提交中，**没有找到早于本稿并给出全半长精确谱隙的一般证明或反例**。
- 这不是全球优先权证明。本稿未在外部仓库或预印本中公开。仅有本地文件和生成时间不能建立公开学术优先权。没有独立专家审阅或复现。
- 与本问题紧密相关的分层、星形比较、删除–收缩和两槽归纳均已有公开先行工作。本稿的归纳闭合对这些材料有实质依赖。新增的候选步骤是对首次紧前缀度数协方差建立标量递推并用统一有理超解闭合。它与既有工作同属协方差/分层路线，不能声称整条方法独立或完全不同。
- 因而目前稳妥的学术表述是：**此前的已公开材料未显示精确猜想已解。本稿提出一个建立在既有公开引理上的全称证明方案，主要新增步骤尚未独立审稿，也尚未对外建立优先权。**

## 最相关的先前结果

### 原猜想

Gabriel Najmias 与 Prasad Tetali 于 2026-12-08 提交 [arXiv:2612.13484v1](https://arxiv.org/abs/2612.13484v1)。第 16 页第 6 节第 (2) 项猜测单位速率合法换位图的谱隙为半长 $n$。定理 1.2 证明 $(n+6)/3\le\operatorname{gap}(L_n)\le n$（$n\ge3$）及 $\operatorname{gap}(L_2)=2$。提交版本的 [原作者 Lean 文件](https://github.com/Gabo-Naj/dyck-paths-mixing/blob/0ae2784d036faf0461188c83c23f9ce319c96e10/Dyckcert/SpectralGap/ExactGapRemark.lean) 形式化了精确商图、等价归约和带假设的推论，明确说明猜想本身未形式化。GitHub API 显示该仓库后续固定分支没有晚于 2026-12-11 的提交，只有 `main`，更新查询至 12 月 13 日仍指向该固定版本。

公开问题档案 [trureturing #42485](https://github.com/the-omega-institute/trureturing/issues/42485) 建立于 2026-12-10，12 月 13 日查询时仍为 open。该标签仅是补充证据。

### 早期相邻工作

2026-09-06 的匿名预印本 [Random transpositions on Dyck paths mix in order $n\log n$](https://doi.org/10.5281/zenodo.22556925) 早于上述 arXiv 论文，值得明确列为相关先前工作。其冻结 GitHub 源码版本 `efb0dcd5a18aa6dad2597b8bd935a8c44a6df6a8` 和 `CLAIMS.json` 只声明在原始独立坐标提议/拒绝链上证明混合时间 $\Theta(n\log n)$，未声明或证明精确单位速率图谱隙为 $n$。其中熵收缩至多推出一个常数倍于 $n$ 的谱隙下界。这是相关的前置结果，**不解决此处的精确谱隙猜想**。其自身声明为未经同行评审的 AI 辅助候选稿，不作优先权清理。

### 12 月 9–13 日同题研究档案

[FlareZ123/sniper 同题档案](https://github.com/FlareZ123/sniper/tree/d8f018ba31af7ea051381156943b131a813fe0b8/problems/dyck-transposition-spectral-gap) 在 12 月 13 日仍把一般情形列为未解决，并自报如下部分进展。

- 原题通过递归稀疏证书至半长 16。
- 推广图的全称秩范围至 10。
- 大头块条件 (age128r) 下的精确谱隙定理。
- 多项精确算子恒等式、单槽删除–收缩、首次返回统计和两槽克隆归纳。

同一快照下的 17 个 Markdown 文件（含总览及 16 篇研究笔记），以及 17 个 Python/Lean 研究源码文件均已获取并按关键词检索。已有 rank 8–10 协方差矩阵论证、跨层协方差障碍和分层 Schur 路线，与本稿的广义图、度统计量和能量归纳有方法邻近关系。对这些公开文件的文本比对没有找到本文式 (8) 的三系数递推、秩二显式 Poisson 解或统一超解。有限的目录快照检索仍无法排除其他提交历史、未索引内容或未公开交流中的相同思路。

最后查询中，同题档案最近一次提交为 2026-12-13 01:38 UTC，题目仍标作开放。原作者仓库最近提交为 2026-11-28，只有 `main` 分支，无公开 Pull Request。问题记录仍为 open。以上均是截至复查时的公开状态证据，不能单独确立优先权。

### 同日相关但不解决精确谱隙的工作

Zixuan He 的 [The all-cut Dyck height spectrum and a limitation of cyclic comparisons](https://doi.org/10.5281/zenodo.25146829) 于 2026-12-13 登记。DataCite 可读摘要称新结果是 Dyck 高度投影算子的谱和循环 Johnson 链比较障碍，并明确写出它**未建立或否定**原猜想。Zenodo 的直接记录请求返回 403，因此此结论基于成功取得的 DataCite 摘要及元数据，不声称已审阅完整手稿。

## 实际执行的查新

- GitHub API：固定提交同题目录及其 17 个 Markdown 文件、公开问题 issue 和评论、同题目录完整提交历史、原作者仓库提交/分支、按 Dyck/transposition/gap/Najmias/arXiv 编号搜索的近期 commits、issues、repositories 和发布记录。
- 预印本：arXiv 搜索 Dyck 与 transposition/transpositions/spectral gap 的组合，另按作者、题号和 lattice-path-matroid 相关术语查询。返回同题列表最新记录为原文 v1。另核查 12 月 11 日 math.CO 和 math.PR recent 公告。arXiv API 对较宽的两个查询超时，另用网页 recent 列表补查。
- 书目和公开注册：DataCite 新 DOI 时间窗口、相关标题/题号、OpenAlex 记录和被引数、Crossref 前 80 个关键词结果、MathOverflow 关键词查询。
- 复查限制：Semantic Scholar 请求返回 429，Zenodo API 返回 403，GitHub 部分查询断开。OpenAlex 未显示被引条目不能排除未索引材料。没有搜索付费论文数据库、私人邮件或封闭预印本，也没有对所有异名表述穷尽查询。

## English summary

As of 14:20 UTC on 13 December 2026, I found no earlier public all-rank proof or counterexample in the sources checked. The target was explicitly conjectural in arXiv:2612.13484v1, and the matching public problem dossier remained open. This is bounded evidence, not proof of worldwide priority.

An anonymous September preprint already claimed a $\Theta(n\log n)$ mixing-time result for a related proposal/rejection chain. Its published claim does not give the exact unit-rate gap $n$, so it is a relevant predecessor rather than a solution to the exact-gap conjecture. December public notes establish several ingredients used here, including deletion/contraction, star comparisons, clone symmetry and covariance-based quotient estimates. The proposed first-tight-prefix covariance recursion was not found in the 17 Markdown notes inspected, though the search cannot exclude other code or unpublished work. The current manuscript has no external timestamp, independent review or priority clearance. Avoid a priority claim until the proof is independently checked and publicly deposited with a verifiable timestamp.


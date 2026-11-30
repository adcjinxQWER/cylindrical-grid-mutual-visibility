# The mutual-visibility number of cylindrical grids · 圆柱网格的互可见数

**ZeroLing** · Project initiator and maintainer / 项目发起与维护  
Research manuscript / 研究手稿 · 2026-11-30

| Language / 语言 | Manuscript / 论文 | Source / 源码 |
| --- | --- | --- |
| English | [Read the paper](en/paper.pdf) | [LaTeX](en/paper.tex) |
| 中文 | [阅读论文](zh/paper.pdf) | [LaTeX 源文件](zh/paper.tex) |

## Result / 结果

On a cylindrical grid with $s$ rows and $t$ columns, how many vertices can we mark so that every pair of marks is joined by a shortest path whose interior is unmarked? For $s\ge1$ and $t\ge12$, the exact maximum is

$$
\mu(P_s\mathbin{\square}C_t)=\min\{3s,2t\}.
$$

Korže and Vesel gave the upper bound and proved equality in several cases. We attain it for every height by constructing marked sets at the two heights on either side of $2t/3$. For example, a cylinder with 14 rows and 20 columns admits 40 marks. The theorem gives Conjecture 2.6 under the original path convention $s\ge2$ and includes the one-row case. [Original paper](https://doi.org/10.1007/s00025-024-02139-x) · [Preprint](https://arxiv.org/abs/2309.15201)

在圆柱网格上选择尽可能多的点，要求任意两个选点之间都能找到一条最短路，途中避开其余选点。每行至多选 3 个，每列至多选 2 个。本文给出达到两者中较小上界的构造，覆盖所有正整数高度及周长至少 12 的情形。手稿图 1 展示了 14 行、20 列、40 个点的例子。

## Reproduce / 复现

The formal theorem covers the full parameter range. Lean 4.19.0 checks both the upper bound and existence of a set attaining it, using the project's graph and path definitions. The sources use only Lean's bundled libraries. [Main theorem](lean/Main.lean) · [Definitions](lean/Cylinder.lean) · [Verification instructions](lean/README.md) · [Local verification log](lean/verification.log)

```sh
cd lean
lake build
lake env lean Main.lean
```

主定理为 `Cylinder.mutualVisibilityNumber_eq`。对于周长 12 至 17 的八组构造，还可从仓库根目录运行 `python -B scripts/check_small.py`，逐一核对 3,182 对选点。论文中的一般情形也有 Lean 证明。[有限证书脚本](scripts/check_small.py)

To typeset either manuscript, run `tectonic paper.tex` in its language directory, or run `xelatex paper.tex` twice. The Chinese source supports SimSun, Noto Serif CJK SC and Fandol.

## Contributions / 贡献说明

ZeroLing initiated the project and requested the literature checks and formal verification. Codex developed the mathematical argument, wrote the manuscripts and implemented the Lean proofs. The verification log records a local run. The manuscripts await independent peer review.

ZeroLing 发起并维护本项目，提出文献查证和形式化验证要求。Codex 推导证明、撰写中英文手稿并实现 Lean 形式化。手稿已完成本地机器核验，尚待独立同行审阅。

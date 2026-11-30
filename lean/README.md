# Lean proof of the mutual-visibility number of cylindrical grids

In this directory, run the following with Lean 4.19.0.

~~~sh
lake build
lake env lean Main.lean
~~~

The main theorem is `Cylinder.mutualVisibilityNumber_eq`. The first command builds all 21 modules, including the audit. The second prints the axiom dependencies of the main results. The project uses Lean's bundled libraries. On Windows, `./check.ps1` builds each module separately and rechecks the audit with `--trust=0`. The [verification log](verification.log) records the local run.

The [main theorem](Main.lean), [graph and path definitions](Cylinder.lean), [certificate checker](Certificates.lean), and [audit](Audit.lean) are entry points for reading the formalization. See the [English manuscript](../en/paper.pdf) or [中文论文](../zh/paper.pdf) for the mathematical argument.

## 圆柱网格互可见数的 Lean 证明

主定理 `Cylinder.mutualVisibilityNumber_eq` 对任意自然数高度 `s` 和周长 `t ≥ 12` 证明最大可选点数为 `min (3*s) (2*t)`。这包含论文的全部范围 `s ≥ 1`，并按空图的约定覆盖 `s = 0`。[主定理](Main.lean) · [原问题，Korže 与 Vesel 的猜想 2.6](https://arxiv.org/abs/2309.15201)

## 复核

使用 `lean-toolchain` 固定的 Lean 4.19.0。全部模块只导入项目文件和 Lean 自带库。已生成的路径证书包含在源码中，从源码重建无需 Python 或 Mathlib。

装有 Lean 工具链的电脑可以在本目录直接运行 `lake build`。在 Windows PowerShell 中，如需从独立构建目录重编译并审计公理，运行

```powershell
.\check.ps1
```

也可用 `-LeanBin` 指定该版本的可执行文件。脚本将模块逐个写入独立的 `.build` 目录，遇到警告或检查错误即中止。随后以 `--trust=0` 复查审计入口。成功时会生成 [核验日志](verification.log)，其中列出主定理依赖的 `propext`、`Classical.choice` 和 `Quot.sound`。

## 从图的定义到最大值

| 论文内容 | 对应源码 | 核对重点 |
| --- | --- | --- |
| 图、边、互可见 | [Cylinder.lean](Cylinder.lean) | 行有上下边界，列首尾相接。任意不同选中点之间须存在一条内部无其他选中点的路径，其长度不超过连接这两点的任何图上行走。 |
| 距离、截行与上界 | [Distance.lean](Distance.lean)、[Upper.lean](Upper.lean)、[Threshold.lean](Threshold.lean) | 证明坐标距离恰是图距离，每行至多三点、每列至多两点，两个临界高度可覆盖所有高度。 |
| 大周长的避障判据 | [Rectangle.lean](Rectangle.lean)、[Chart.lean](Chart.lean)、[Criterion.lean](Criterion.lean) | 对角出发的两条单调路径在不动点处会合。展开图得到的路径按原长映回圆柱。矩形结论在工程内证明。 |
| 大周长的显式构造 | [Layout.lean](Layout.lean)、[Bands.lean](Bands.lean)、[带顶部单点的一种布局](CappedTwo.lean) | 对每个 `k ≥ 6` 证明行的标签排列、块内间距、块的接头、列的重复次数和点数。五种布局汇入三种余数的证明。 |
| 周长 12 至 17 | [Certificates.lean](Certificates.lean)、[FiniteTheorem.lean](FiniteTheorem.lean) | 对论文的八个布局逐步检查实际最短路。另行核验两份删去单点行的布局，再推广到所有高度。 |
| 反向测试 | [Audit.lean](Audit.lean) | 检查拼接边、禁止对角跳步、占用中间顶点时应当拒绝的路径，核对两种连接行表中对所有 k 的距离下界，并复核正文中的 14 行、20 列、40 个点的例子。 |

`HasMaximum` 同时要求存在取等的点集，以及每个互可见点集都不超过这个数。`mutualVisibilityNumber` 取这样一个最大值，最终等式在自然数上成立。

## 与纸稿的核对

2026 年 11 月 30 日，从四十个绘图坐标反算出的「行、列」与正文 14 行、20 列的构造逐点一致。直接在圆柱图上做广度优先搜索，四十个点的 780 对组合都有满足条件的最短路。有限表的八组排列、行数、选点数和合计 3,182 对也逐项核对。接头表中比构造所需更强的数值下界由 `Cylinder.Audit.seam_table_one` 和 `Cylinder.Audit.seam_table_two` 对所有 `k ≥ 6` 证明。

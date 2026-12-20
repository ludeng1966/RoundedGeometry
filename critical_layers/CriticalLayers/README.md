# CriticalLayers 1.0.0

**临界半径两侧的拓扑与等号处的可达信息**

[数学证明](MATHEMATICS.md) · [两针八例](CASES.md) · [运行编码器](CODEC.md) · [定理索引](THEOREMS.md) · [验证记录](VERIFICATION.md)

距离场能恢复无碰撞区间上的共同拓扑模型，却可能漏掉临界层上整张标号划分。这里把两个问题接在一起，并算出要补回多少信息。交付包含数学推导、Lean 4.37.0 证明、独立复核、可运行示例、对照测试和原始日志。底层使用随包提供的 [RoundedGeometry Research 2.3.0](Baseline/README.md)。

## 先看一个具体差别

固定两根针、一个绝对输入盒和 binary32 最近偶数舍入规则。两套实际程序使用同一个距离场，在每个半径上的三轨分量数完全相同，两根针各自何时安全也完全相同。两针在 $r=5/2$ 都还有严格余量。但其中一套允许它们在闭扰动下连通，另一套不允许。对应的两个半径谱为 $[0,5/2]$ 与 $[0,5/2)$。

在[八组对照](CASES.md)中比较 `roof-3` 和 `roof-7` 即可看到这个现象。换成任意 $n\ge2$ 根针，在同一个物理模型里可以同时实现它们的**任意标号划分**。一张程序回答全部标号对。不同实例无需移动探针。

## 四个主要结论

| 问题 | 已证结论 | 证明入口 |
|---|---|---|
| 无碰撞开区间 $(a,b)$ 上能恢复什么 | 右端核心 $L(b)$ 精确恢复弱层 $a<u\le b$ 和严格层 $a\le u<b$。同一族最近点选择具有相对联合连续性、精确位移与复合律，给出共同强形变和自然分量对应 | [GapTheorem](CriticalLayers/GapTheorem.lean) · [独立分量证明](CriticalLayers/Independent.lean) |
| 等号处能丢失多少 | 同场两实例对同一标号对最多在一个半径有差别。固定 binary32、绝对盒和探针时，在 $5/2$ 可实现任意标号划分，保持其余半径的关系和所有三轨计数 | [EndpointLoss](CriticalLayers/EndpointLoss.lean) · [Realization](CriticalLayers/Realization.lean) |
| 一条消息要回答全部半径，最坏多大 | 不同标号恰需 $B_n$ 种消息，含自查询恰需 $2^nB_n$ 种。对实际程序，只提供数值高度表也可达到同一界 | [全半径推导](ALL_RADII.md) · [两个端点](CriticalLayers/TwoEvents.lean) · [数值接口](CriticalLayers/TableRecovery.lean) |
| 给定高度表 $H$，还能节省多少 | 一般有界轴向网格上的可实现性由有限比较精确判定。各事件选择数之积就是合法答案数。即使再给定共同距离场、三轨全部分量数与无标号等距类型，最坏附加代价也不变 | [固定高度表](PROFILE.md) · [同一无标号几何](TOWER.md) · [HeightTower](CriticalLayers/HeightTower.lean) |

$B_n$ 是第 $n$ 个 Bell 数。若有 $M$ 种答案，定长、零差错的最小位数是 $w(M)=\min\{k\ge0:M\le2^k\}$。预先给定的数据不计入附加消息。只需一种消息时允许零位。

**不能省去的条件。** 闭扰动表示扰动立方体是闭的，中心集未必闭。自然包含在分量上诱导双射，固定针仍可能退出。极限轨在零半径沿用原安全集。等距比较允许移动针，读取标号答案时探针的位置则固定。所有无限半径陈述都针对精确数学语义。

## 选哪一层构造

| 想保留的条件 | 维数上界 | 适用范围 |
|---|---:|---|
| 任意划分和相同的三轨分量数 | $2n+2$ | 固定绝对坐标的 binary32 二部图，$n\ge2$ |
| 固定计数，可让站点兼任连接点 | $2n+1$ | 固定绝对坐标的 binary32 完全候选图，$n\ge2$ |
| 另固定整条无标号过滤族的等距类型 | $D(n)+2$ | 固定绝对坐标的 binary32 固定分组，$n\ge2$ |
| 另独立指定每根针在半径 3 是否安全 | $2D(n)+2$ | 固定绝对坐标的 binary32 双事件构造，$n\ge1$ |
| 指定任意合格 $H$，共享盒、网格、探针和距离场 | $n+1$ | 一般有界轴向网格 |
| 指定任意合格 $H$，另共享计数和无标号等距类型 | $n+1+w(M_{\rm full}(H))$ | 一般有界轴向网格 |

其中 $D(n)=\sum_{j=1}^n\lfloor n/j\rfloor$。维数列给出具体构造的规模。位置分组与二值地址有各自模型内的最优性证明。没有声称一般程序必须使用这些维数。表末两行对任意 $H$ 的几何实现未附加 binary32 约束。

## 任务书与证明对应

| 条目 | 关键核验点 |
|---|---|
| A1、A3、A5 | [OneSided](CriticalLayers/OneSided.lean) 与 [Independent](CriticalLayers/Independent.lean) 的包含、反射和命中每一分量。[LevelBridge](CriticalLayers/LevelBridge.lean) 把原轨标签送到临界开闭端点 |
| A2、A4 | [TargetMotion](CriticalLayers/TargetMotion.lean) 只延拓目标参数，[ClearanceFlow](CriticalLayers/ClearanceFlow.lean) 证明精确速度与相容性，[Recovery](CriticalLayers/Recovery.lean) 与 [GapRetraction](CriticalLayers/GapRetraction.lean) 证明恢复、闭包和强形变 |
| 反例与必要条件 | [Nonextension](CriticalLayers/Nonextension.lean) 的穿孔、[PinExit](CriticalLayers/PinExit.lean) 的固定针退出、[RegularDecoder](CriticalLayers/RegularDecoder.lean) 的无碰撞解码、[MandatoryContact](CriticalLayers/MandatoryContact.lean) 的必经接触 |
| B1、B2 | [Realization](CriticalLayers/Realization.lean) 的量词和共同摘要，[ClippedCells](CriticalLayers/ClippedCells.lean) 的单点裁剪层充要条件 |
| B3–B5 | [Binary32Gates](CriticalLayers/Binary32Gates.lean)、[GateReadout](CriticalLayers/GateReadout.lean) 的物理舍入，[StationErosion](CriticalLayers/StationErosion.lean) 先取并再侵蚀的充要条件 |
| B6、B7 | [StationPaths](CriticalLayers/StationPaths.lean) 排除连续绕路，[StationCounts](CriticalLayers/StationCounts.lean) 计算三轨，[PartitionReports](CriticalLayers/PartitionReports.lean) 接到实际求解器 |
| B8、B9 | [Symmetry](CriticalLayers/Symmetry.lean)、[CompactFamilies](CriticalLayers/CompactFamilies.lean) 与 [Observation](CriticalLayers/Observation.lean) 的全轨等距和消息数 |
| B10 | [GraphCompiler](CriticalLayers/GraphCompiler.lean) 从对称布尔矩阵生成物理程序，[GraphRetraction](CriticalLayers/GraphRetraction.lean) 给出强形变收缩，[Incidence](CriticalLayers/Incidence.lean) 检查几何图的交点 |
| 盒内对照 | [Examples](CriticalLayers/Examples.lean) 的六维与九维实例，[Five](CriticalLayers/Five.lean) 的五维七字对照，[PhaseInformation](CriticalLayers/PhaseInformation.lean) 区分相同物理字表和改变绝对基准后的局部坐标 |

## 运行和复核

解压后进入本目录。环境需有 Lean 4.37.0 的 `lake`、`lean` 和两个检查器，以及 Python 3.10 或更高版本。使用标准库和本地路径依赖。首次运行前不用下载数学库。

```text
python -B verify.py --integrity
python -B verify.py
lake env lean --run Codec.lean demo
lake env lean --run Codec.lean inspect examples/heights.csv
lake env lean --run Codec.lean local examples/heights.csv 131
```

第一条只核对交付及已存日志。第二条执行完整构建、重放、审计和回归，结果写入 `rerun/`。若只想用编码器，先运行 `lake build CriticalLayers` 即可。五针样例把通用的 11 位完整消息缩短到 8 位，原表的局部编号为 131。完整矩阵与输入记法见[命令行说明](CODEC.md)。

**复核范围。** [公开入口](CriticalLayers.lean) 和 109 个实现模块共 110 个库模块。1,222 项手写声明中有 782 条定理。对 1,899 个非内部声明逐项执行 `#print axioms`，另核对全部 3,622 个编译环境常量。[独立复核](Review.lean) 只导入公开入口。两个检查器来自同一 Lean 发行版，分别从头重放主库和复核文件。详细状态、判据和限制见[验证说明](VERIFICATION.md)。

[全部声明](DECLARATIONS.md) · [原始复核打印](records/review.log) · [机读结果](records/results.json) · [回归方法](tests/README.md) · [版本清单](release.json) · [文件指纹](SHA256SUMS)

这是独立研究包。原论文、原实验附录、原 PDF 和冻结工程均未修改。`Baseline/` 是原发布包的副本。原发布记录与本次重验分别保留。

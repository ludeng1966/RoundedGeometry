# 统一库定理与覆盖边界

两篇的独立定理表分别在 [FMSD_THEOREMS.md](../../FMSD_THEOREMS.md) 和 [TCS_THEOREMS.md](../../TCS_THEOREMS.md)，完整研究版另有下列接口。此处路径均相对于本包根目录。实数层按定理所列条件使用具有最小上界性质的线性有序域，`RN.CompleteD K` 是显式假设。有理数承担可执行计算。

## 第二篇论文的计数归约

[第二篇定理表](../../TCS_THEOREMS.md)逐项列出第 3–5 节的新增结果。用 `Wiring.Rows.CNF.single_query` 从两柱实例的连续分量数恢复 3-CNF 的模型数。用 `Wiring.Rows.Circuit.circuit_query` 可直接从二输入 NAND 电路出发。具体复验见 `tests/compare_rows.py`。

[Unified/CountingQueries](../../Unified/CountingQueries.lean) 的 `stream_queries` 把任意编码 QBF 的正规化接到原始三表归约，在同一个平移量下处理指定半径窗口和两条轨道。`bit_reconstruction` 在给定各输出位的零测试公式时，证明恰好用输出位数次精确计数恢复原自然数。[Unified/CrossPaper](../../Unified/CrossPaper.lean) 纳入 R4.7 原先单独复验的 13 条桥接声明。

仍使用明确的复杂性论前提。[SpanDAG](../../RoundedGuards/SpanDAG.lean) 从周期性和降层条件构造共享计算计划，验证接缝序列、摘要求值和节点上界。[SpanPhysical](../../RoundedGuards/SpanPhysical.lean) 在两条连续轨道上证明边界读出接口的指数下界。[RowsBranches](../../RoundedGuards/RowsBranches.lean) 验证并行计数和条件性差值构造的接受路径数及按猜测、分支、文字测试计费的路径深度。一般输入的完整相位压缩实现、任意半径计数的多带机空间核算、标准复杂性类的完备性和电路族的一致生成均未在这里推出。半径 1 的承诺问题与一般计数的上界分开陈述。

## 承诺端点的独立研究拓展

[承诺问题定理表与边界](ENDPOINT.md)列出从嵌套闭 QBF、规范公式和源比特串到两种精确谱的证明、完整程序中的字表及其编解码、上界所用的空间分析与检查范围。主入口是 [hardness 和 upper](../../Unified/PromiseComplexity.lean)。[补充分类器](../../Unified/PromiseClassify.lean)还可以识别承诺本身。本拓展不改变两篇论文原有的验证入口。

## 两篇共享的部分

- [GeometryCore/Paths](../../GeometryCore/Paths.lean)、[Arcs](../../GeometryCore/Arcs.lean) 和 [Cubes](../../GeometryCore/Cubes.lean) 只定义一套最大范数、连续路径、折线、连通分量和闭立方体侵蚀。
- 第一篇从有界安全集的小半径路径得到指定两点在极限集同一分量的结论见 `RN.lower_to_connectedD`，有限网格上的折线结论见 `RN.limit_triangleD`。同胚和候选完备性见 `RN.grid_homeomorphismD`、`RN.computed_candidatesD`。混合精度不等式见 `RN.Mixed.box256`。这些分别对应定理 3、定理 6 和式 (35)。
- 第二篇从规范公式经实际字表到三维探针连通和计数见 `Wiring.Frame.physical_truth`、`physical_counts`、`physical_parity`。固定半径和编码规模见 `fixed_radius`、`encoding_bounds`。前缀非空且最外层存在，至少两个子句，子句数为偶数，每个子句三文字且变量在界内。未推导任意文本预处理的正确性或图灵机运行成本。

## 统一语义和数学拓展

以下名称均在 `Unified` 下。

| 入口 | 结论 |
|---|---|
| [code_eq、code32、code64](../../Unified/Formats.lean)，[round_iff](../../Unified/Rounding.lean)，[addition_exact](../../Unified/IEEEBridge.lean) | 统一两套整数坐标的比例、按偶数秩分配的中点、有限秩与溢出。针对实数值输入，符号零合并。不模拟 NaN、硬件状态或完整引擎。 |
| [Diagram.correct](../../Unified/Diagram.lean)，[Program.spectrum](../../Unified/Program.lean) | 正维有理裁剪框和有理探针上，每轴格式可不同。允许任意可判定的秩关系，或由舍入配对和区间测试组成的合取之并。给出空谱或上确界和端点开闭信息。 |
| [Legacy.binary_eq、Legacy.exact_eq](../../Unified/FrontEnd.lean)，[Legacy.certificate_agreement](../../Unified/Agreement.lean) | 求解结果和输入错误与原接口相符。精确求解成功且检查器接受时，证书主张与求解器一致。商证书还给出原集、内部两种计数，允许换用不同公分母。 |
| [Filtration.Regular.trivialize](../../Unified/Isotopy.lean)，[Filtration.Regular.equivalence](../../Unified/Persistence.lean) | 在不含切分墙碰撞的闭正半径区间内，给出正反向联合连续的环境同胚族。较小侵蚀集向较大侵蚀集的包含映射有同伦逆。允许原集闭侵蚀、先取内部再侵蚀和开立方体三种约定。 |
| [Filtration.Regular.preserves](../../Unified/ComponentMaps.lean) | 完备有序域上，包含映射在连通分量间给出双射，较小集合的同一张代表点表可在较大集合中使用。 |
| [Quotients.roots_reps](../../Unified/Enumeration.lean)，[Quotients.representatives_spec、Quotients.count_spec](../../Unified/Levels.lean) | 完备域的有限有理网格，给定正确的成员判定和非负有理半径，程序恰为每个连通分量选一个有理代表点。开立方体极限仅对正半径使用，零处由 Mode.track 显式约定为原集。 |
| [Rails.exact_closed、Rails.exact_strict、Rails.program_phase、Rails.exact_answer](../../Unified/ExactRails.lean) | 对任意规范公式和自然数平移，原字表两个指定探针的完整半径谱与独立布尔求值相符。 |
| [Rails.broad_counts、Rails.uniform_window](../../Unified/RobustRails.lean) | 原构造、填充构造和双副本的分量数在下述半径窗口内保持统一的计数和奇偶读出。 |

令 p = Wiring.Frame.prec f，平移为 t，h = 2^t / 2^(p+1)。假公式的两种非负探针半径谱均为空。真公式按闭立方体侵蚀时为 [0,h]，先取内部再侵蚀时为 [0,h)。下界在 h 处构造折线路径，上界由非活动相邻层和站点端口分离给出。在 0 ≤ e 且 2e < h 时，原构造和填充构造的分量数为 c、b，组合分量数为 c+b。真时 c=b，假时 c=b+1。对规定的上限 E，取 2E < 2^z 后可统一使用平移 p+1+z。精确探针阈值不直接给出 h 处的全部分量数。

## 提速为何保持结果

| 入口 | 证明保证 |
|---|---|
| [RN.cover_eq_enum](../../RN32Proof/RankCover.lean) | 整盒核验一个字的上下界，无法覆盖时按轴细分。对空盒、任意输入及哨兵界都等价于原枚举。 |
| [prepared_eq](../../Unified/Memo.lean)，[RN.prepared_binaryD、RN.prepared_rationalD](../../RN32Proof/Prepared.lean) | 预计算切分表、端点和试探半径的平移表，返回值连同解析失败分支保持不变。 |
| [quick_eq](../../Unified/Quick.lean)，[bracket_iff、index_eq、exact_round](../../Unified/Selector.lean) | 清分母得到整数比较。指数估计只给出候选秩，需通过左右相邻墙验证，否则回退到单调搜索。结论不依赖估计恰好正确。 |
| [Wiring.Frame.batch_eq](../../RoundedGuards/FastWords.lean) | 原字表只生成一次，填充和竖直平移恢复两份对照，列表的顺序和重复项完全一致。 |

[Audit.lean](../../Audit.lean) 合计列出 1269 项审计，根模块闭包包括 297 个本地模块。枚举适合有限小网格。性能对照是特定输入的复验，未给出普遍耗时保证。

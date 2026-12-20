# 承诺端点定理对应与覆盖边界

所有链接指向本包内的源码。专题的入口位于 `Unified.Rails.Endpoint`。完整公理清单位于 [Audit.lean](../../Audit.lean)。[数学证明](proof/PROOF.zh.md)和[原字表](proof/WIRING.zh.md)按原始尺度叙述，Lean 中从物理坐标开始直接使用缩放后的单位半宽。

## 识别承诺及两种精确谱

[独立证明与边界](proof/PROMISE.zh.md)给出三个测试的关系。分类器的命名空间为 `Unified.Rails.Endpoint.Classify`。

| 入口 | 内容 |
|---|---|
| [promise_iff、precise_yes、precise_no](../../Unified/PromiseRecognize.lean) | 区分同半径开立方体、原集闭立方体、内部闭立方体。使用极限连通性和严格正余量定理。 |
| [raw_budget](../../Unified/PromiseRawPoints.lean)、[side_correct](../../Unified/PromiseSideTests.lean)、[side_eq](../../Unified/PromiseSides.lean) | 逐点检验内部和开立方体。两个附加测试沿用同图和同一分治深度。 |
| [legal_iff、recognized_iff、classify_iff、outside](../../Unified/PromiseClassify.lean) | 语法、合法性、承诺和精确答案。对任意输入返回 `some true`、`some false` 或 `none`。 |
| [old_sup、recognize_hard](../../Unified/PromiseOldSpectrum.lean) | 旧构造的假式空谱仅用来归约到识别承诺。 |
| [two_languages、three_queries](../../Unified/PromiseLanguages.lean) | 两个普通答案语言各自的保持承诺归约和三个测试的组合。 |

## 完整比特串入口

| 入口 | 核验范围 |
|---|---|
| [hardness、normalized_hardness](../../Unified/PromiseComplexity.lean) | 嵌套闭 QBF 与规范 QBF 的总归约、两个承诺类、逐位输出与按编号判定的一致性。前者还列出完整谱、两探针和原有精确求解器的结果。|
| [upper](../../Unified/PromiseComplexity.lean) | 任意承诺目标串，按位编码的判定结果和停止界。从读回的实际比特长度计算持久控制状态，包括倒计时和取样计数器。|
| [shape_iff、code_shape、code_answer、agreement、end_to_end](../../Unified/PromiseComplete.lean) | 任意目标的最小上界承诺与精确谱等价，连接两种求解器。嵌套 QBF 到几何判定的完整证明。 |

### 嵌套 QBF 和写出程序

- [PromiseQBase](../../Unified/PromiseQBase.lean)、[PromiseQGenerate](../../Unified/PromiseQGenerate.lean) 给出德布鲁因下标、真值、正负极性、变量下标范围、生成的子句和数量界。
- [PromiseQJoin](../../Unified/PromiseQJoin.lean)、[PromiseQCorrect](../../Unified/PromiseQCorrect.lean) 证明左右子式的独立性和激活蕴含的语义，覆盖量词嵌套和任意否定。
- [PromiseQFormat](../../Unified/PromiseQFormat.lean)、[PromiseQTruth](../../Unified/PromiseQTruth.lean) 把输出接到布线语法，证明最外层存在、恰三文字、偶数子句、真值等价及变量和子句的线性界。
- [PromiseQCodec](../../Unified/PromiseQCodec.lean)、[PromiseQReduction](../../Unified/PromiseQReduction.lean) 证明全串解析、写入读回、非法串归入否例及目标谱。
- [PromiseWriter](../../Unified/PromiseWriter.lean)、[PromiseWriterCost](../../Unified/PromiseWriterCost.lean) 是分条执行规则并逐位输出的程序，给出缓冲区、规则数和写出转移数的界。每条规则的算术实施成本另计。

### 按位编码的搜索机

- [PromiseAddresses](../../Unified/PromiseAddresses.lean) 证明作业与栈内的编号有效。[PromiseScan](../../Unified/PromiseScan.lean)、[PromiseSmallStep](../../Unified/PromiseSmallStep.lean) 把全立方体测试拆成逐点转移，再证明精化前后结果一致。
- [PromiseTape](../../Unified/PromiseTape.lean)、[PromiseClock](../../Unified/PromiseClock.lean) 证明可逆控制状态、确定性转移、终态稳定性、统一停止界和计时器长度。[PromiseComplexity](../../Unified/PromiseComplexity.lean) 证明提前停止不影响答案。

## 规范源和几何结论

| 要核对的问题 | 定理 | 验证的内容 |
|---|---|---|
| 两种谱是否都满足承诺 | [promised、exact_spectrum、true_spectrum、false_spectrum](../../Unified/PromiseSpectrum.lean) | 真正的最小上界定义，任意实半径上的精确充要条件 |
| 从规范式到闭单位半径 | [preserves、solver_result](../../Unified/PromiseSpectrum.lean) | 两个承诺类与公式真假双向等价，原求解器返回 `some (1,evaluate f)` |
| 从源串到目标串 | [reduction、normalized](../../Unified/PromiseTheorem.lean) | 对所有规范语法源串的总映射，输出长度、合法性、上确界、真假和固定探针的安全性 |
| 任意目标串上的判定 | [decision、search_bounds](../../Unified/PromiseTheorem.lean) | 承诺输入判定正确，所有成功解码输入都有下述搜索资源界 |
| 两探针是否都能留到临界值 | [both_pins](../../Unified/PromiseTheorem.lean) | 两点分别在且仅在非负半径不超过 1 时安全 |

## 几何归约

| 核对点 | 入口与说明 |
|---|---|
| 规范公式语义 | [Truth](../../RoundedGuards/BooleanReading.lean) 对全称取合取，对存在取析取。[evaluate_iff](../../RoundedGuards/Evaluation.lean) 与独立布尔定义一致。|
| 旧构造的全局依赖 | [Decoder.root_iff](../../RoundedGuards/RootProbes.lean)、[rank_truth](../../RoundedGuards/RankReduction.lean) 给出原占用图的真假对应。[at_threshold](../../Unified/LiveTransport.lean) 由面走步构造已有闭半径路径。新结论不以旧假式谱满足承诺为假设。|
| 原字表加三个字 | [gate_pass、gate_cut、lead_cut、table_good、only_deck](../../Unified/PromiseWords.lean) 证明平局和接受范围，原字表作为完整后缀保留。|
| 新增两层和端墙 | [unit_length、pin_cell、edge_cells、first_wall](../../Unified/PromiseMetric.lean) 处理真正的舍入墙和单点层。[row_band、cross_band](../../Unified/PromiseSlots.lean) 证明横带、竖通道余量。|
| 同一程序、同一探针 | [instance3、fixed、semantics_eq](../../Unified/PromiseModel.lean) 把有理输入的两次舍入与物理集合逐点对齐。[legal_star、probe_room_one、number_words](../../Unified/PromiseValid.lean) 检查共享锚点、有限守卫、盒边和字数。|
| 所有小半径及统一上界 | [turn_path、pin_bound、attachment](../../Unified/PromiseBypass.lean) 分别给出三段路、盒边阻断和原探针连接。|
| 真式不会因裁剪丢路 | [far_second、far_push](../../Unified/PromiseGraph.lean) 与 [safe_push、closed_true](../../Unified/PromiseTransfer.lean) 对旧路径整体向内裁正。|
| 先并后侵蚀 | [tie_rewrite、project_safe、closed_only](../../Unified/PromiseProjection.lean) 从每个临界立方体中找见证点，覆盖字可随点变化。|
| 不期望的接触 | [cap_old、retract_walk、deck_truth](../../Unified/PromiseGraph.lean) 排除横带跨根站短路，连对角邻接也包含在内。|

## 编码与空间

| 入口 | 内容 |
|---|---|
| [PromiseSource](../../Unified/PromiseSource.lean)、[PromiseManyOne](../../Unified/PromiseManyOne.lean) | 源端规范语法，读写保持真值，无效串归入固定否例，所有串的长度界和映射正确性。|
| [PromiseBits](../../Unified/PromiseBits.lean)、[PromiseWidths](../../Unified/PromiseWidths.lean)、[PromiseEncoding](../../Unified/PromiseEncoding.lean)、[PromiseReduction](../../Unified/PromiseReduction.lean) | 前缀编解码，整数坐标和秩位长，目标串无损往返，显式二次长度界。|
| [PromiseGrid](../../Unified/PromiseGrid.lean)、[PromiseDepth](../../Unified/PromiseDepth.lean) | 采样见证、闭立方体包含、面邻接与连续路径的等价，有限图上的分治深度。|
| [PromiseCard](../../Unified/PromiseCard.lean)、[PromiseHeader](../../Unified/PromiseHeader.lean) | 从实际读取的一元头得到候选数上界。|
| [PromiseIndex](../../Unified/PromiseIndex.lean)、[PromiseOracle](../../Unified/PromiseOracle.lean)、[PromiseDecision](../../Unified/PromiseDecision.lean) | 按编号取值、局部检查与布尔判定，避免先生成完整积网格。|
| [PromiseStack](../../Unified/PromiseStack.lean)、[PromiseMachine](../../Unified/PromiseMachine.lean) | 显式确定性转移、到达返回状态、可达栈深、状态的可逆位编码与长度界。|
| [PromiseRationals](../../Unified/PromiseRationals.lean)、[PromiseReadBound](../../Unified/PromiseReadBound.lean)、[PromiseSpace](../../Unified/PromiseSpace.lean) | 对任意成功解码的输入，证明采样坐标分子、分母和计数器的界。|

## 覆盖边界

- 内核证明使用线性有序域与显式的 `RN.CompleteD K`。可按通常实数解释，无需公理化几何归约、公式真假、图连通或舍入行为。计算层使用 Lean 的 Rat 和整数。
- 标准闭 QBF 的 PSPACE 完全性、带名变量到这里下标记号的转换、把基本算术及读写编成多带图灵机并核算位时间和临时空间，见[证明](proof/PROOF.zh.md)和[位复杂度说明](proof/ENCODING.zh.md)。这些复杂性论证在纸面完成。Lean 已证明从嵌套闭式到规范式的转换、写出程序的转移数和编码长度、按编号访问的等价性、控制状态与坐标的界。写出程序的一次规则装载允许执行局部算术。
- 主问题有逐步序列化搜索状态证明。两个额外测试的分治和取样已形式化，额外扫描的工作空间另作纸面计量。检查器重放针对 Lean 声明。解析和搜索的数学定义及其证明受检。运行时内存分配、编译器、操作系统、第三方解释器的实现不在声明范围内。未要求、也未证明所有实例共用绝对坐标相同的一对探针。

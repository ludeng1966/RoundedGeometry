# 第二篇 TCS 论文的独立 Lean 证明扩展

本目录在 RoundedGeometry 2.4.0 全库上新增独立模块。论文和旧包没有合并这些证明。审稿单的 §3.2、§3.3、§4.1 分别对应论文的第 7 节、第 5 节和定理 3.2。

`主声明与定义` (`ResultAudit.log`) · [定理 3.2 机器写出](../../tcs_tm_extension/PhaseWriter.lean) · [执行入口](../../tcs_tm_extension/WriterRender.lean) · [封包检查](../../tcs_tm_extension/WriterVerifier.lean) · [自动停机版](../../tcs_tm_extension/TuringNormal.lean) · [全串 PSPACE 完全性](../../tcs_tm_extension/StarComplete.lean) · [双柱全串完全性](../../tcs_tm_extension/PillarsComplete.lean) · [GapP 等价条件](../../tcs_tm_extension/GeneratorGap.lean) · [双柱机器定理](../../tcs_tm_extension/TuringPillars.lean) · [全串计数预言机](../../tcs_tm_extension/TuringTotal.lean) · [定理 3.2 机器步数](../../tcs_tm_extension/PhaseTransducer.lean) · [摘要 DAG 和记录位宽](../../tcs_tm_extension/PhaseDAG.lean) · [定理 3.2 几何和源码费用](../../tcs_tm_extension/Theorem32Full.lean) · [实际求值入口](../../tcs_tm_extension/PhaseReport.lean) · [总入口](../../tcs_tm_extension/ReviewProofs.lean) · [新增声明索引](../../tcs_tm_extension/ExtensionIndex.lean) · `完整签名和公理` (`ExtensionIndex.log`) · `复验日志` (`verify.log`) · [执行算例](../../tcs_tm_extension/ReviewChecks.lean)

## 结论与适用条件

| 核查项 | 已在 Lean 中证明 | 仍在形式化范围之外 |
|---|---|---|
| 无承诺半开谱和上确界 | 两个全串语言均为 PSPACE 完全，含标准多带机的空间上界和多项式时间多一归约 | 没有单独对某种外部 QBF 编码作完全性声明 |
| 两柱计数 | 标准生成器的全串补零函数在自然数值单次 #P 查询函数类中对 metric 归约完全，且属于 GapP 当且仅当 NP ⊆ SPP | 未推出计数本身属于 #P 或 GapP。输入为正文规定的生成器，未将任意显式守卫表识别为生成器 |
| 定理 3.2 | 从原始比特串推导周期切分证书。一台确定性多带机在 V·poly(s) 步内停机并写出完整 DAG 及双轨答案。另有按输入与封包总长计时的多项式时间检查器 | 成本观察程序和多带机实现分别证明。没有把源码费用的次数推到多带机或 Lean 运行时 |

## 最小复验例

先执行文末的两条复建命令。然后在扩展目录打开 PowerShell，运行下列代码。取盒的全部端点和两个探针为原点，守卫两个和均限制为零。该例同时展示退化裁剪、双轨差别、单片节点数和多余尾串拒绝。

```powershell
$env:LEAN_PATH = (Join-Path (Get-Location) 'out') + ';' + (Join-Path (Get-Location) 'RoundedGeometry_Research\.lake\build\lib\lean')
@"
import ReviewProofs
open Uniform Uniform.Rail.Engine Uniform.Writer.Interpreter
open Unified.Rails.Endpoint Wiring.Phase.Slices

def o : Point := (0,0,0)
def w : Word := fieldCode.put ((3,0,3),((o,o),(o,o)),[(0,0,0,0)])
#eval
  let v := produce w
  let p := unpack v
  let r := Graph.read (w.length+2) p.2
  (r.code.size, p.2.length, v.length, observe p.1 false, observe p.1 true,
    judge w v, judge w (v++[false]))

#print axioms Uniform.TM.phase_writer
#print axioms Uniform.TM.phase_verify
#print axioms Uniform.TM.two_pillars_total
#print axioms Uniform.TM.total_pspace
"@ | lean --stdin
```

求值首行应为 `(1, 231, 252, some (1, true), some (0, false), true, false)`。依次表示节点数、DAG 位长、总位长、原集答案、环境内部答案、合法封包通过、末尾多一位的封包被拒。后四行给出四条定理的公理依赖。

## 无承诺判定

命名空间为 `Unified.Rails.Endpoint.Total`。采用基线 `readBits3` 和 `Instance.Legal`，要求三轴同格式、显式的两门守卫行、有限有序的输出端点、盒端点严格在溢出墙内、两个探针在盒内。盒可退化。解析失败和非法实例均返回 false。对几何到判定的等价和 QBF 映射，域 K 是满足 `RN.CompleteD K` 的线性有序域。

1. [TotalSpectra.lean](../../tcs_tm_extension/TotalSpectra.lean) 的 `feasible_iff` 对任意半径 r 用 `OnGrid.closed_grid` 和 `component_poly` 连接原集轨道的 `SameComponentD` 与 `ArcD`。无需假设 r 有理。负半径由显式非负条件排除。此处同时处理了审稿单 §4.3 涉及的任意实数半径问题。
2. 记 B 为开单位立方体在原集内的路径测试，C 为闭单位立方体在原集内的路径测试，A 为闭单位立方体在原集环境内部的路径测试。对合法输入，半开谱恰为 B 且非 C，上确界为一恰为 B 且非 A。上确界使用实际最小上界谓词 `SupOne`，空谱不通过。前两项等价见 `half_decision` 和 `sup_decision`。
3. `reductions` 以任意比特串的 `Q.AcceptTree` 为源。半开谱使用 `sendTo false`，先对源公式取补再走三守卫旁路，输出长度至多 `Q.bound (s.length+3)`。两种输出上确界均为一，`bypass` 还给出两探针在单位半径处各自安全。上确界识别必须区分上确界不同的输出，采用 `promiseReduction`，真公式给 [0,1]，假公式给空谱，长度至多 `Q.bound s.length`。这里的长度结论没有把写出时间等同于长度。
4. [SideBound.lean](../../tcs_tm_extension/SideBound.lean) 的 `total_correct` 对任意串证明 `decideTotal false` 与 `decideTotal true` 分别判定以上两个全语言。对能解码的长度 s 输入，`states` 与 `halt` 对两个辅助测试都成立。令 d = 6s+26，Bₛ = (d+1)(8d+15)。栈深至多 d，序列化控制状态至多 Bₛ 位，连同二进制倒计时至多 3Bₛ+5 位，2^(Bₛ+1) 步后为终态。深度零调用 `Classify.short`，其内部算术与局部枚举不计入持久栈。C 沿用基线的 `Upper.separate`。倒计时是数学上界，大规模执行会非常慢。

**已有基础。** R4.8 索引未列出全库的 [PromiseRecognize](../../Unified/PromiseRecognize.lean)、[PromiseLanguages](../../Unified/PromiseLanguages.lean)、[PromiseOldSpectrum](../../Unified/PromiseOldSpectrum.lean)。其中已有 `below_iff`、`above_iff`、`precise_no`、`two_languages`、`recognize_hard` 等关键结果。这里复用了这些证明，并补充连续分量表述、直接的二查询全串判定及辅助测试的带界执行。

## 两个全串语言的 PSPACE 完全性

[StarComplete](../../tcs_tm_extension/StarComplete.lean) 的 `Uniform.TM.total_pspace` 对每个满足 `RN.CompleteD K` 的线性有序域，证明 `TM.SpaceComplete (Total.HalfOpen K)` 和 `TM.SpaceComplete (Total.Supremum K)`。两边的输入均是任意位串。没有对输入作承诺，也没有引入精确有理运算、可达性或 QBF 完全性的公理。

- [SpaceTranslate](../../tcs_tm_extension/SpaceTranslate.lean) 给出 `SpaceDecides`、`PSpace`、`ManyOne` 和 `SpaceComplete`。对于一张固定有限控制表，在每个时刻、每条带上，已占区域的长度都由输入长的同一多项式约束，含输入和访问过的空白。程序必须最终停机并在 2 号带给出判定位。归约要求 `TM.Computes id f` 以及每个输入上的成员等价。带数由程序固定。
- [GameCharacterization](../../tcs_tm_extension/GameCharacterization.lean) 中的 `TM.space_iff` 在上述语义和多项式长度量词串加多项式时间谓词之间双向转换。一个方向使用显式深度优先栈。对空栈的弹出保持原地，避免反复访问无用空白。另一个方向编码有界配置，利用确定性、最终停机和中点分解。有关搜索组合见 [GameSquare](../../tcs_tm_extension/GameSquare.lean)。
- [StarDecode](../../tcs_tm_extension/StarDecode.lean) 至 [StarMembership](../../tcs_tm_extension/StarMembership.lean) 证明 `Reader.half_member` 和 `Reader.sup_member`。解析严格对齐 `readBits3`，含允许的高位零和有符号零、零分母失败与尾串检查。闭盒、开盒及环境内部测试在按需索引的有理点上执行，节点编号先检查有效性。整数乘除和最大公因数、有理数正规化与比较均有机器时间证明。两次可达性测试组合后得到 `Total.accept`，然后接到几何语言。
- [GameCompletion](../../tcs_tm_extension/GameCompletion.lean) 和 [GameWiring](../../tcs_tm_extension/GameWiring.lean) 保持每个给定外部赋值下的 CNF 补全等价。归约显式处理变量反序、外加无用存在变量、复制末子句。对任意 PSPACE 源语言，[StarComplete](../../tcs_tm_extension/StarComplete.lean) 的 `TM.half_hard` 用补语言和旁路构造，`TM.sup_hard` 用原语言和旧构造。[WriteCodec](../../tcs_tm_extension/WriteCodec.lean) 至 [WriteDraft](../../tcs_tm_extension/WriteDraft.lean) 给出位串写出程序的多项式时间证明。这条路线直接连接源机器与几何位串，未单独声明某种外部 QBF 文本格式的完全性。
- [SpaceChecks](../../tcs_tm_extension/SpaceChecks.lean) 的八组运行检查含长度至 9 的全部 1,023 个字的前缀解析、非规范和非法输入、567 组量词遍历、64 组循环图路径、量词改写、两种归约逐位对照和空栈访问。机器存在性证明没有展开通用多带控制表作大规模计时测试。

## 双柱计数的多带机定理

主入口是 [TuringPillars](../../tcs_tm_extension/TuringPillars.lean) 的 `Uniform.TM.two_pillars`。设 K 满足 `RN.CompleteD` 及线性有序域条件，固定任一轨道位 σ。标准生成器含 r≥1 个变量、m≥1 个三文字子句，允许重复和重言式。最高行号 J=6m−2。分数位数 f 满足 f≥r+10+ceil(log₂(6m))。代码 [ChainSource](../../tcs_tm_extension/ChainSource.lean) 中的 `scale_iff` 用自然数的幂和比较核对下界，基线的 `prec` 表示分数位数 f，格式精度为 f+1。半径为零。结论有以下几项。

1. `CorrectChain K σ chainCount` 在每个合法生成器上直接使用基线 `Answer` 关联真实连续几何分量数。计数公式为 2+D_f+K−(2^r+[K>0])，下文 K 表示模型数。
2. `TM.formula_complete` 证明有序宽三 CNF 的模型数属于 #P，且对每一个 #P 函数，存在统一的多项式时间保数变换。`TM.one_query` 给出双向单查询。正向只问一次模型数，反向加入一个自由变量并恢复原模型数。`TM.sharp_hard` 从任意 #P 函数直接得到双柱生成器的单查询归约。
3. [TuringTotal](../../tcs_tm_extension/TuringTotal.lean) 中的 `TM.single_sharp_query` 还给出一个定义在所有字串上的 #P 预言机函数，在合法公式上它与模型数一致。`TM.Metric` 同时要求可计算的查询写入、实答复长度界、面向任意答复的多带机后处理以及结果正确。`TM.Metric.program` 用 `TM.once` 把预言机答案绑定一次。`TM.chain_oracle` 和 `TM.consistent` 排除了对空预言机集合的真空断言。
4. `TM.gap_barrier` 假设计数器 c 在所选轨道所有标准生成器上正确，且在这些编码上等于两个 #P 路径计数之差。结论为对每个全串语言 L，`TM.NP L → TM.SPP L`。对非负路径数假设的原文版本见 `TM.sharp_barrier`。没有额外的 SAT 归约、计数项成员资格、加法闭包或多项式时间编码假设。`TM.SPP` 要求在所有串上差值为特征函数。定理不判定前件真伪。

### 从生成器到全串函数

[PillarsComplete.lean](../../tcs_tm_extension/PillarsComplete.lean) 的 `Uniform.TM.counting_class` 与 `Uniform.TM.two_pillars_total` 处理任意二进制字串。这里规定公式和双柱生成器的非法编码均计零。这个约定用于定义全函数。原论文的合法输入结果无需附加约定。

1. [GeneratorRead](../../tcs_tm_extension/GeneratorRead.lean) 和 [GeneratorCheck](../../tcs_tm_extension/GeneratorCheck.lean) 先按两个一元前缀、固定宽度的文字和精度字段构造候选值，再重新编码核对整个字串。`isFormula_iff` 和 `isChain_iff` 将接受与编码像严格对应。域外的候选对象不直接参与输出。两个测试都给出确定性多项式时间机器。
2. [GeneratorTotal](../../tcs_tm_extension/GeneratorTotal.lean) 定义 `Generator.models` 和 `Generator.total`。前者在合法位串上精确等于模型数，属于 #P。后者在合法位串上等于 `chainCount`。`total_query` 给出一次查询的全串上界。[GeneratorArithmetic](../../tcs_tm_extension/GeneratorArithmetic.lean) 通过组合恒等式消去自然数截断减法的疑问，添加自由变量后一次查询并恢复原模型数，得到 `reverse_total`。
3. [SingleCall](../../tcs_tm_extension/SingleCall.lean) 的 `TM.OneSharp` 表示从位串到自然数的单次 #P 查询函数类。查询和后处理均由有限多带机执行，答复和输出是规范小端二进制。后处理时钟依赖输入和答复的实际长度。可以忽略答复，因而覆盖不使用答案的情形。[SingleComposition](../../tcs_tm_extension/SingleComposition.lean) 从 #P 的见证长度推出答复的位长界，证明这种运行定义与 metric 归约的关系及归约复合。复合后仅调用一次预言机。
4. `TM.generator_complete` 表明 `Generator.total` 在上述自然数值函数类中对多项式时间 metric 归约完全。`TM.counting_class` 还给出对任意全函数 f 的等价条件，f 能用一次 #P 查询计算，当且仅当它能用一次双柱计数查询计算。
5. [GeneratorGap](../../tcs_tm_extension/GeneratorGap.lean) 的 `TM.full_signed_iff` 证明该全函数属于 GapP 当且仅当 NP ⊆ SPP。正向从计数恒等式恢复可满足性的 0/1 特征函数，经保数归约处理任意 NP 语言。反向在 NP ⊆ SPP 条件下，把可满足性的特征差计数写成 u−v。令 K 为模型数，双柱计数即 (2+D_f+K+v)−(2^r+u)，两边均为 #P 函数。`Generator.gap_total` 及 `Generator.sharp_total` 证明在合法输入与上述补零全函数之间，两个类的成员资格分别等价。
6. 上述组合和机器结论没有域假设。`TM.two_pillars_total` 使用完备线性有序域，将结果落实到任意一条轨道的连续几何分量数。`TM.signed_iff` 也适用于任一在该轨道标准生成器上正确的计数器。证明没有判定 NP 是否包含于 SPP，也没有断言这个计数属于 #P。

### 机器与代码

[TuringControl](../../tcs_tm_extension/TuringControl.lean) 用确定性多带图灵机定义机器类。字母为零、一、空白。程序为有限的状态列表，每个状态指定一条带，按扫描符号选择写入、左移或右移或原位和后继状态。两侧默认空白，保留访问过的空白格。程序访问的带数和后继状态号有显式界。超出程序表即静止。输入和固定多项式长度的见证分别位于 0、1 号带。2 号带在给定多项式时钟后的扫描位决定接受，字串输出从该处读到第一个空白。`Counting.Poly` 只由自然常数、变量、加法和乘法构成。

- [TapeControl](../../tcs_tm_extension/TapeControl.lean) 给出结构化栈程序的有限控制编译，[TapeLoop](../../tcs_tm_extension/TapeLoop.lean) 通过实际步数证明有界循环的组合。[TuringTranslate](../../tcs_tm_extension/TuringTranslate.lean) 以逐指令两步的模拟保持输出字串和接受位，[TuringImage](../../tcs_tm_extension/TuringImage.lean) 用显式编码的配置和长度界反向模拟多带程序。`TM.sharp_iff`、`TM.computes_iff` 连接两种叙述。
- [CountPad](../../tcs_tm_extension/CountPad.lean)、[CountClosure](../../tcs_tm_extension/CountClosure.lean) 用唯一全真后缀填充变长见证，以独立选择位做加法。[BinCells](../../tcs_tm_extension/BinCells.lean)、[BinTools](../../tcs_tm_extension/BinTools.lean)、[CountBinary](../../tcs_tm_extension/CountBinary.lean) 在二进制工作字上实现进位、借位、比较等操作，证明每个多项式时间二进制数值都是路径数，取值大于零时恰有该个数的更小序号。
- [ChainCodec](../../tcs_tm_extension/ChainCodec.lean) 将 r 和 m 写为一元加零分隔符。子句按原序，每个文字为符号位与 floor(log₂ r)+1 位小端下标。链编码以前缀 [0,1] 表示二柱，然后是同样分隔的一元 f 和公式。计数输出为小端二进制，零编码为单个零。该具体布局落实正文生成器输入约定，未要求对任意未按方案编码的守卫列表识别逆像。[ChainCount](../../tcs_tm_extension/ChainCount.lean) 直接计算所有三槽掩码和偏移。[ChainQuery](../../tcs_tm_extension/ChainQuery.lean) 实现两个查询方向。
- [NandProgram](../../tcs_tm_extension/NandProgram.lean) 到 [NandFlatten](../../tcs_tm_extension/NandFlatten.lean) 按地址生成无环 NAND 电路并输出约束。[TableauShape](../../tcs_tm_extension/TableauShape.lean) 到 [CookTableau](../../tcs_tm_extension/CookTableau.lean) 逐层模拟任意验证器。每个栈位有存在位和数据位。额外一根输入线必须为真，兼容零位见证。基线 [RowsCircuit](../../RoundedGuards/RowsCircuit.lean) 的唯一扩展证明保留计数。机器类结论在 [ChainBarrier](../../tcs_tm_extension/ChainBarrier.lean) 和 [TuringPillars](../../tcs_tm_extension/TuringPillars.lean) 汇总。
- [TuringChecks](../../tcs_tm_extension/TuringChecks.lean) 的六个检查包含四种程序、63 个输入和 57 个时钟值的两种输出对照，共 14,364 组。大组用 [TuringRun](../../tcs_tm_extension/TuringRun.lean) 的有限表解释器，`read_forward`、`stack_forward` 已证明与原机器逐步等价。另有原解释器的小组对照，长度 0 到 5 的全部 63 个字的复制和反转，1,024 对二进制输入的加减法，零长度见证，填充后阈值计数和公式文字读取。三变量样例的模型数、偏移、分量数、反向解码为 (5,3,1,5)。这些是运行回归，存在性证明未展开庞大的通用机器程序。

### 停机和时钟的等价性

[TuringHalting](../../tcs_tm_extension/TuringHalting.lean) 和 [TuringNormal](../../tcs_tm_extension/TuringNormal.lean) 给出自行停机版本。表外状态的下一步保持不变。证明通过重新编译在给定步数取得的值构造新程序，不要求原程序在该时刻已经停机。

- `TM.stops_iff` 把 `TM.Computes` 和 `Return.PolynomialTime` 双向连接。对编码输入类结论按该类量化。对 `id` 它覆盖任意字串。
- `TM.sharp_stopping` 对每个长度合规的见证保留接受位，故精确保留路径计数。新验证器在任意一对输入和见证上都停机。计数仍只对预定的 q(s) 位见证进行。新验证器按两带总长计时，代入 q(s) 后仍为输入长的多项式。
- `TM.metric_stopping`、`TM.call_stopping` 要求写查询的程序在每个输入上停机，后处理在任意输入和任意答复上停机。前者还要求答复有位长度界和数值后处理规范，后者直接使用一次查询运行语义。两版都分别与原定义等价。
- `TM.stopping_counting` 同时保证单查询上界、metric 完全性、查询能力等价和 GapP 判据。验证器、查询机、后处理机都采用停机版本。`TM.stopping_pspace` 给出两个全串语言在自行停机的多项式时间归约下的完全性。空间类本身始终要求停机。

### 前版的抽象引理

见 [SignedRows.lean](../../tcs_tm_extension/SignedRows.lean)，命名空间为 `Wiring.Rows.TwoPillars`。使用 `Wiring.Rows.CNF` 的良构非空三文字生成器，r 大于零，m 大于零，文字索引小于 r。允许重复文字和重言式。几何结论要求完备线性有序域，任取一条固定轨道，半径零。

- `one_query` 对每个允许的精度 p 成立，条件为 r+10 ≤ p 且 128·6m ≤ 2^p。查询参数就是 A，唯一答案 K 为 A 的模型数。后处理计算 2+D_f+K−(2^r+[K>0])。`Query.eval` 只有一次预言机调用，后处理不再调用它。证明接到 `Answer`，由原库建立实际连续区域分量计数。
- `scan_ok` 直接按子句和变量做乘积、求和，计入 2mr 次三槽掩码求值。D_f ≤ m·2^r，K ≤ 2^r，2+D_f+K < 2^(r+m+3)。接受树 `Branch.models` 的单路径深度至多 r+3m。`round_trip` 将前向查询与加一个自由变量的反向解码相接，覆盖 K=0 和 K=1。
- `signed_gap` 假设标准精度双柱的真实分量数为两棵接受树 u、v 的路径数之差。构造正项树计 2+D_f+K+ways(v)，负项树计 2^r+ways(u)，整数差恰等于 [K>0]。`signed_circuit` 将它接到保数 NAND 电路。n 根线时深度分别不超过 max(10n+6,depth(v))+1 与 max(n,depth(u))+1。
- `gap_barrier` 对任意对加法封闭的函数族 sharp，在已有 L 到三文字 CNF 的真值归约，且 K、2+D_f、2^r 属于 sharp 的条件下，若计数器正确并属于两项 sharp 的差，则得到 `SmallGap sharp L`。将 sharp 实例化成标准 #P、引入统一多项式时间归约与闭包后，对应纸面条件推论为两柱计数属于 GapP 将推出 NP ⊆ SPP。没有把该假设当成事实。一次 #SAT 查询的上界与 Turing 困难性也不能单独推出计数函数本身属于 #P。

## 定理 3.2 的完整入口

在命名空间 `Wiring.Phase.Guards.Front` 使用 [Theorem32Full](../../tcs_tm_extension/Theorem32Full.lean)。`decomposition` 从成功解码和合法性构造最大分段、精确活跃尺度、深度、逐接缝相同的展开及周期切分证书。`theorem_3_2` 对同一输入和任意轨道位 σ 增加 `RN.CompleteD K`，K 是线性有序域。结论通过 `Correct` 直接使用半径 0 的 `Margin.Erode` 区域的 `Margin.Components` 与 `RN.SameComponentD`，没有抽象摘要正确性、切分证书、预先算好的秩或活跃尺度假设。`from_bits` 只要求域的这些条件，处理任意比特串。`reject_iff` 表明无合法解码时且仅在此时拒绝。

设 s 为比特长，Hₛ 为裁剪后锚轴秩数，S 为极大同标签段的数量，D 为段内实际移动的普通切点中严格粗于锚轴的不同间距数的最大值。取 L(x) = floor(log₂ x)+1，U = min(Hₛ+1, S·70ᴰ·L(Hₛ+2))。结果包括

- S ≤ 28·(1+K_y+M·(K_x+K_z))，D ≤ 4s。三个 K 的块列表均证明无重复、无缺块。
- 摘要计划代价 V ≤ 571U，且 V ≤ 1+min(2n, S·(2(2L(n)+281)70ᴰ+4))，其中 n = Hₛ−1，L(0) 约定为 1。
- `bitCharge σ s` 中 s 表示完整串。按下述模型，费用 ≤ `bitMax`(串长,V) ≤ U·`polynomial`(1)·(串长+1)¹¹。D ≤ d 时上界为 `bitMax 1 (fixedMax 1 d)`·(串长+1)¹³。非法输入的次数界为 7。分量数严格小于 2^(2s+3)。这些是保守上界。
- [PhaseReport](../../tcs_tm_extension/PhaseReport.lean) 的 `Cost.report s σ` 是便于运行的版本，返回答案对与切片数、分段数、活跃深度、计划节点代价和费用上界。`report_exact` 与 `report_bounds` 连接它与 `Cost.runBits`。报告中的费用界约束逐位程序的费用，不能当作本机时间。

### 多带机与统一时钟

[PhaseTransducer.lean](../../tcs_tm_extension/PhaseTransducer.lean) 中的 `Uniform.TM.theorem_3_2` 给出一张固定控制表 p 和自然系数多项式 P。对每个输入 w，机器只在 0 号带上读入原始字串，其他带起始为空。记 s 为位长。若 w 解码为合法 I，它最迟在 V·P(s) 步内自行停机。若无合法解码，它在 P(s) 步内停机并写出拒绝字。`Return.Halts` 检查程序计数器已超出控制表和输出同时正确。机器不读入时限、D、V、接缝表、秩或切分证书。

- [RailAnswers](../../tcs_tm_extension/RailAnswers.lean) 的 `both` 以一元长度前缀封装两字段，先原集再内部。成功字段为成功位 1、可达位、分量数小端二进制，失败字段为单个 0。联合输出长度至多 6s+19。`observe_both` 证明在每个字串上解码出的两个答案分别等于 `Cost.runBits` 的答案。
- [RailAccess](../../tcs_tm_extension/RailAccess.lean) 至 [RailPartition](../../tcs_tm_extension/RailPartition.lean) 把合法性、二分秩、探针邻域、宽度、接触、分段和去重活跃尺度分别实现为有多项式时钟的局部操作。[RowStream](../../tcs_tm_extension/RowStream.lean) 至 [RowPower](../../tcs_tm_extension/RowPower.lean) 实现有限关系列表、饱和、合并和共享倍增。[RailBranch](../../tcs_tm_extension/RailBranch.lean) 比较直接扫描和压缩的预算。单片时选虚拟接缝。
- [ReturnStack](../../tcs_tm_extension/ReturnStack.lean)、[ReturnControl](../../tcs_tm_extension/ReturnControl.lean) 与 [ReturnEval](../../tcs_tm_extension/ReturnEval.lean) 以实际物理栈保存待返回的局部数据。返回只弹出最上面的栈帧。栈帧的写入和弹出费用都在产生该帧的步骤计入，无须每一步扫描整个栈。[ReturnTime](../../tcs_tm_extension/ReturnTime.lean) 的 `Quick.timed` 从局部计算、记录宽度上界及归纳执行推导得出标准多带机的步数上界。
- [RailRoot](../../tcs_tm_extension/RailRoot.lean) 与 [RailBudget](../../tcs_tm_extension/RailBudget.lean) 对一条轨道给出至多 16V+7 次抽象控制动作。[ReturnPair](../../tcs_tm_extension/ReturnPair.lean) 组合两次求值，复制控制标签和保留首份答案只多 3 次动作。合并启动和停止的裕量后，有效输入的时钟因子至多 32V+18 ≤ 50V。每次动作的时钟由统一多项式约束。两轨各运行一次，计算代价已计入 P。
- [RailGate](../../tcs_tm_extension/RailGate.lean) 的深度门从原串计算 D。对任意固定 d，`Uniform.TM.phase_fixed` 给出在所有串上多项式时间停机的算法，精确拒绝非法串和 D>d 的输入。正文要求 D=O(1)。[RailRegimes](../../tcs_tm_extension/RailRegimes.lean) 还证明对固定自然数 k,d，门限 k·⌊log₂(s+1)⌋+d 仍然可行。另一个算法对任意给定自然系数多项式 q 精确接受合法且 U≤q(s) 的输入，输出其两个答案。

### 同一台机器写出答案和整张 DAG

[PhaseWriter.lean](../../tcs_tm_extension/PhaseWriter.lean) 的 `Uniform.TM.phase_writer` 是带显式图输出的主定理。它对满足 `RN.CompleteD K` 的任意线性有序域成立。机器、时限和位串构造本身没有域参数。几何解释依赖这些域条件。输入仍是任意原始位串 w，长度记作 s。

1. [WriterTime](../../tcs_tm_extension/WriterTime.lean) 的 `Uniform.Writer.timed` 给出固定的多带程序和自然系数多项式 P。合法时机器在 V·P(s) 步内自行停机，非法输入时在 P(s) 步内自行停机。2 号带写出 `TM.wrap (both w) (stream w)`，先写双轨答案的位长（一元加零分隔符），再写双轨答案，最后写完整节点表。拒绝时写出两条失败记录和空图。无需输入图、计划、时钟、D 或 V。单独输出图的版本见 `Uniform.Writer.pure_stream`。
2. `Uniform.TM.Printed` 明列实际输出应满足的条件。对合法输入，用 `unpack` 拆包，第二字段恰为 `circuitStream w` 的内容。用 `Graph.read` 得到与 `circuit I` 相等的图，节点数恰为 V，地址合法且根为末地址。图字段长 V·(2s+5) 位，整个封包长至多 V·(2s+5)+12s+39 位。第一字段解出的两轨答案与读回图的两次求值和连续几何结果一致。定理同时包含逐节点隐藏计数与编码上界，并给出由原始输入构造的 `SplitAt` 性质。机器写出的是可重放的摘要 DAG。分层周期证书是形式化证明中的数学对象，未另行序列化。
3. [SpoolFrame](../../tcs_tm_extension/SpoolFrame.lean) 证明有限控制程序不会访问所保留的输出带。[SpoolPrint](../../tcs_tm_extension/SpoolPrint.lean)、[SpoolTrace](../../tcs_tm_extension/SpoolTrace.lean) 和 [SpoolTime](../../tcs_tm_extension/SpoolTime.lean) 对局部块逆序追加，收尾只整带读回一次。收尾费用由此前的压栈步数支付。证明对当前已输出的前缀不作长度限制，也不需要随机读写。
4. [WriterPowers](../../tcs_tm_extension/WriterPowers.lean) 按二进制日程输出倍增和加一操作，只写一份共享子图。[WriterCursor](../../tcs_tm_extension/WriterCursor.lean) 与 [WriterBounds](../../tcs_tm_extension/WriterBounds.lean) 证明用于递归的位串只需给出当前表长、偏移、根地址和局部命令。完整前缀留在输出带上。[WriterBranches](../../tcs_tm_extension/WriterBranches.lean) 至 [WriterRoot](../../tcs_tm_extension/WriterRoot.lean) 把写出语义连到直接扫描、分段、格点切分、周期首段与余段。单片特判直接写出唯一的 `load 0` 节点，避免多写一个与空摘要相接的合并节点。
5. [SpoolPair](../../tcs_tm_extension/SpoolPair.lean) 和 [WriterTime](../../tcs_tm_extension/WriterTime.lean) 在一个程序里依次完成两轨计算与图写出。没有假定三个阶段同时运行，也没有假定答案求值必须回读图。三次遍历与控制动作的总计数加一个启动裕量至多 76V，这个数乘上统一多项式给出带机步数界。[WriterGate](../../tcs_tm_extension/WriterGate.lean) 提供固定深度、对数深度和多项式体积门限。全串固定深度版本的完整几何结论为 `Uniform.TM.phase_writer_fixed`。

### 直接运行和检查封包

- [WriterInterpret](../../tcs_tm_extension/WriterInterpret.lean) 和 [WriterRender](../../tcs_tm_extension/WriterRender.lean) 给出可在 Lean 中执行的命令解释器。`Uniform.Writer.Interpreter.graph w` 从原始位串得到 `Option Word`，非法时返回 `none`。`produce w` 读回图并重新求值，给出完整的答案与图封包。对所有输入，`graph_ok` 和 `produce_ok` 分别证明它们等于布局编码及多带机输出。解释器不读取预制的计划和图。其递归燃料按接缝数取粗上界，用尽工作栈后立即结束。
- [WriterJudge](../../tcs_tm_extension/WriterJudge.lean) 的 `Uniform.Writer.Interpreter.judge w v` 检查候选封包 v，仅允许 16·|v|+7 次解释器动作。候选长度不足时可以及早拒绝。检查覆盖所有比特，包括可能的多余尾串。[WriterVerifier](../../tcs_tm_extension/WriterVerifier.lean) 的 `Uniform.TM.phase_verify` 证明每个合法输入恰有一个获准封包，每个获准封包满足 `Printed`，非法输入没有获准封包。它检查规定的规范图，其他结构等价的图不在接受条件内。
- 检查器自带一个以输入和候选总长为参数的多项式时间多带机证明。`TM.check_timed` 在候选长度乘 P(s) 的时限内模拟写出程序，检查是否已停机且输出逐位相符。完备性用到正确封包长度至少为 V。该时限保证适用于所有候选，即使 D 非常大。解释器的原生运行时不在此步数声明内。
- [WriterChecks.lean](../../tcs_tm_extension/WriterChecks.lean) 展示实际调用。可从 `recovered point` 和 `recovered (active 32 1)` 开始。完整示例输出在 `WriterChecks.log` (`WriterChecks.log`)。

### 可独立读取的摘要 DAG

[PhaseDAG](../../tcs_tm_extension/PhaseDAG.lean) 中的 `Uniform.TM.phase_dag` 将同一节点表上的两套几何求值与机器的实际输出相接。带机直接输出整张表的进一步结论见上文的 `phase_writer`。

1. [NodeTable](../../tcs_tm_extension/NodeTable.lean)、[NodeExtend](../../tcs_tm_extension/NodeExtend.lean) 和 [NodeLayout](../../tcs_tm_extension/NodeLayout.lean) 以数组实现拓扑序。地址 0 是空摘要。第 i 项从 0 起编号，定义地址 i+1。它读取一个实际接缝位置，或合并两个不大于 i 的地址。单片时只读虚拟接缝 0。倍增把同一个地址用两次。表不存储展开词。
2. [NodeLength](../../tcs_tm_extension/NodeLength.lean)、[NodeGeometry](../../tcs_tm_extension/NodeGeometry.lean) 证明所有实际共享的重复次数为正，最后一个地址是根，表项数恰为 V。同一布局可直接从源码计费编译器产生的无标签计划得到。[NodeStream](../../tcs_tm_extension/NodeStream.lean) 把每项写成一个操作位和两个 s+2 位字段，序列化总长恰为 V·(2s+5) 位，给定位长 s 即可逐项读回原表。
3. [NodeMeasure](../../tcs_tm_extension/NodeMeasure.lean) 和 [NodeState](../../tcs_tm_extension/NodeState.lean) 逐项证明覆盖长度、关系表和隐藏计数的上界。[NodeRecords](../../tcs_tm_extension/NodeRecords.lean) 和 [NodeStorage](../../tcs_tm_extension/NodeStorage.lean) 证明任一轨道上每个节点的隐藏分量数严格小于 2^(2s+3)，摘要的工作编码至多占 125·(s+1)³ 位，并且对这些摘要是单射。
4. 重放可用 `Front.circuitBits`、`Front.circuitStream`、`Graph.read` 和 `Front.replay`。只求答案时，机器按需生成节点的局部任务。选择完整封包版时，机器还会写出可检查的完整布局。机器时间界未将整个数组的读写假设成常数时间。

### 证书和计划

主入口为 [GuardStream.lean](../../tcs_tm_extension/GuardStream.lean) 的 `Wiring.Phase.Guards.Front.compileStream`、`guard_plan` 和 [GuardInput.lean](../../tcs_tm_extension/GuardInput.lean) 的 `guard_certificate`。仅需 `readBits3 s = some I` 与 `I.Legal`。非法输入返回 none。计划本身不需要完备性。以下文件按依赖顺序给出关键环节。

| 文件 | 可复查的结论 |
|---|---|
| [GuardCuts](../../tcs_tm_extension/GuardCuts.lean) | 二分搜索、整数阈值、末个合格秩、空区哨兵、单调性与两端识别活跃切点。`real_guard_iff` 连到实际相加和 ties-to-even。 |
| [GuardBands](../../tcs_tm_extension/GuardBands.lean)、[GuardMotion](../../tcs_tm_extension/GuardMotion.lean) | 带符号块及线性步长，七点标签的变化界，移动切点扫过的整个区间有三秩缓冲。近邻静止阈值的排除、同轴跨接缝顺序和单位间隙保持。 |
| [GuardGrid](../../tcs_tm_extension/GuardGrid.lean)、[GuardSeams](../../tcs_tm_extension/GuardSeams.lean) | 从真实舍入墙得到共同阈值格。两侧切点的奇偶、端秩相等性、截断秩差和标记索引形成接缝表。`Clean.periodic` 直接证明该表的周期。 |
| [GuardLevels](../../tcs_tm_extension/GuardLevels.lean)、[GuardPartition](../../tcs_tm_extension/GuardPartition.lean)、[GuardCertificate](../../tcs_tm_extension/GuardCertificate.lean) | 端点计算活跃粗尺度，去重，网格上去掉最粗层。单调合计标签二分切分。`Input.certificate` 构造基线的 `SplitAt (Levels …)`。 |
| [GuardBuild](../../tcs_tm_extension/GuardBuild.lean)、[GuardPlanner](../../tcs_tm_extension/GuardPlanner.lean) | 递归格点分段也用二分，至多 35 组。首周期与余段递归，其余用共享倍增。`Input.build_ok` 证明可执行计划的完整展开和代价。 |
| [GuardFront](../../tcs_tm_extension/GuardFront.lean)、[GuardClips](../../tcs_tm_extension/GuardClips.lean)、[GuardInput](../../tcs_tm_extension/GuardInput.lean) | 从实际盒端点、原始门和探针提取数据。`region_eq` 证明原集的逐点守卫等价，`pin_marks` 包括墙两侧。`read_width` 从接缝表直接读出单轴非空或正宽。 |
| [GuardStream](../../tcs_tm_extension/GuardStream.lean) | 从原编码执行计划生成器，给出分段数、节点数和二分探测界。 |

令 n = H_s−1 为接缝数，k = floor(log₂ n)+1，约定步骤函数在 n=0 时取 1。Nₛ 为初始分段数，D 为各段去重后活跃粗尺度数的最大值。K_y、K_x、K_z 是各轴首尾带符号块编号之差加一。M 为守卫行数。已有的切分与接缝子计划界为

- Nₛ ≤ K_y + 14M(K_x+K_z+2) + 12。
- Plan.cost ≤ min(2n, Nₛ·(2(2k+281)70^D+4))。
- 一次外层起点分段搜索至多 k 次中点判定。若目标轴裁剪秩数为 N_x、N_z，单次遍历所有切点的比较数 P ≤ M·(2 steps(N_x)+2 steps(N_z))。`nested_bound` 对任意查询位置序列证明一个初始标签加中点标签的总比较数至多 2(k+1)P。这里计量的是二分探测，不包含每次算术的位成本。

**端口边界。** 对盒 [L,U]，首尾裁剪秩 a,b 和候选切点 l,h 满足 a≤l、h≤b 时，原集轨道非空等价于 l≤h。正宽还要 L<U，l=b 时要求 w_(b−1)<U，h=a 时要求 L<w_a。这些条件允许某一端秩只剩一个点。接缝表存储相等标志，故不会因周期复用丢失该差别。

### 从接缝到连续区域

1. [SliceAtlas](../../tcs_tm_extension/SliceAtlas.lean)、[SliceAxes](../../tcs_tm_extension/SliceAxes.lean)、[SliceTiles](../../tcs_tm_extension/SliceTiles.lean) 与 [SliceDomain](../../tcs_tm_extension/SliceDomain.lean) 处理裁剪盒、交错墙点与开区间网格及连续连通分量。对内部轨道先取并再取环境内部。退化盒和只剩单点的端部都保留原集语义。
2. [SliceStar](../../tcs_tm_extension/SliceStar.lean) 与 [SlicePins](../../tcs_tm_extension/SlicePins.lean) 在输入墙上检查最多八个入射秩组合，可由不同守卫共同覆盖。原集按平局归属，内部点还要覆盖完整星形邻域。[SliceNet](../../tcs_tm_extension/SliceNet.lean) 和 [SliceTransfer](../../tcs_tm_extension/SliceTransfer.lean) 把网络和实际分量与探针连通性相接。
3. [SliceRead](../../tcs_tm_extension/SliceRead.lean)、[SliceTouch](../../tcs_tm_extension/SliceTouch.lean) 和 [SliceLeaf](../../tcs_tm_extension/SliceLeaf.lean) 将接缝字母实现为带活跃端口、相邻接触、探针挂接的实际叶。单片情形使用一个虚拟接缝，第二侧所有行均不活跃。
4. [SliceMeasure](../../tcs_tm_extension/SliceMeasure.lean)、[SliceCircuit](../../tcs_tm_extension/SliceCircuit.lean)、[SliceJoin](../../tcs_tm_extension/SliceJoin.lean)、[SliceRun](../../tcs_tm_extension/SliceRun.lean) 用表实现饱和、隐藏分量计数和拼接，并按真实子串位置证明共享倍增正确。[Theorem32](../../tcs_tm_extension/Theorem32.lean) 的 `solve_ok` 给出两项几何结果。[SliceCache](../../tcs_tm_extension/SliceCache.lean) 证明偏移缓存的全串版本结果一致。

### 费用模型及形式化边界

[PhaseMachine](../../tcs_tm_extension/PhaseMachine.lean) 明确定义费用，总时钟乘以输入长决定的 `slot`。时钟计串行位单元、表步与有界记录操作，包含解析、合法性、切点、分段、构造计划、叶、倍增与合并。每步统一按保守费率计价，包含线性取行和三维记录处理的额度。观察费用的计数器不反馈计算。该程序的位费用有显式多项式和次数。多带机的时钟在另一份实现上独立证明，两份实现对每个输入的答案一致。没有把位费用按固定倍率折算成指令数，也没有证明 Lean 编译产物的运行时间。

- [SerialArithmetic](../../tcs_tm_extension/SerialArithmetic.lean) 到 [SerialRat](../../tcs_tm_extension/SerialRat.lean) 给出低位、移位和追加位组成的运算，包括乘除、欧几里得算法、有符号下取整和有理数构造。[SerialDecode](../../tcs_tm_extension/SerialDecode.lean)、[PhaseValidate](../../tcs_tm_extension/PhaseValidate.lean)、[PhaseFormat](../../tcs_tm_extension/PhaseFormat.lean) 与现有解码、合法性、格式相接。
- [PhaseWidths](../../tcs_tm_extension/PhaseWidths.lean)、[PhaseLabels](../../tcs_tm_extension/PhaseLabels.lean)、[PhaseBlocks](../../tcs_tm_extension/PhaseBlocks.lean) 与 [PhaseSize](../../tcs_tm_extension/PhaseSize.lean) 证明参数及宽度界。[PhaseCompiler](../../tcs_tm_extension/PhaseCompiler.lean) 的编译器可执行，构造去掉叶闭包的共享计划，证明与数学计划相等。
- [PhaseLeafData](../../tcs_tm_extension/PhaseLeafData.lean)、[PhaseJoin](../../tcs_tm_extension/PhaseJoin.lean)、[PhaseTraverse](../../tcs_tm_extension/PhaseTraverse.lean) 和 [PhaseExecute](../../tcs_tm_extension/PhaseExecute.lean) 给出逐步算法及费用上界。搜索、遍历和合并费用与压缩后的计划代价关联。工作宽度为 128(s+1)。
- [PhasePoly](../../tcs_tm_extension/PhasePoly.lean) 用 [NatPoly](../../tcs_tm_extension/NatPoly.lean) 的自然系数多项式表达式和增长定理验证次数。[build_fees.py](../../tcs_tm_extension/build_fees.py) 重建 89 个费用函数，Lean 通过定义等式核对表达式解释和原函数。脚本本身不承担证明。

## 复验

`build.py` 按原包导入依赖建立 .olean。它先核对基线的 395 项清单，再重编译 297 个库模块并重跑原包公理审计和论文索引。[verify_extension.py](../../tcs_tm_extension/verify_extension.py) 从总入口重新编译新增模块，严格匹配声明和公理白名单，运行回归并调用两个内核检查器。使用 Python 3.12 和 Lean 4.37.0，将 lean、leanchecker、leanchecker-paranoid 放在 PATH 中，在本目录执行

```powershell
python -B -X utf8 build.py
python -B -X utf8 verify_extension.py
```

本机实测工具链提交号为 `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`。因 PATH 中没有 Lake，本次直接调用 lean。只核查证明模块和列出的执行算例，未重跑原包的原生可执行程序、全套论文基准或排版流程。

- 基线来自 `TCS_Lean_2.4/RoundedGeometry_Research.zip`，SHA-256 为 `d10775c19d624fc0f9811171ca4c47da6c4e559a4030646ec6c7ce3b65107a80`。解压副本全部 306 个 Lean 文件与 R4.8 的 evidence/unified 逐文件一致，含库外入口。原 [PaperIndex.lean](../../tcs_tm_extension/PaperIndex.lean) 与 R4.8 同哈希，复验 `PaperIndex.log` (`PaperIndex.log`) 归一化换行后与原报告相同。
- 参见 `基线编译` (`build.log`)、`原库 1,269 项审计` (`OldAudit.log`)、`新增审计` (`ExtensionIndex.log`) 和 `总验证` (`verify.log`)。新增入口及依赖共 285 个模块，3,425 项具名声明中有 2,075 条定理。重点索引 [ResultAudit.lean](../../tcs_tm_extension/ResultAudit.lean) 单列 48 项主结论及其相关定义，`ResultAudit.log` (`ResultAudit.log`) 的签名与公理由 Lean 输出。仅出现 propext、Classical.choice、Quot.sound。无新增公理或占位证明。
- `执行结果` (`ReviewChecks.log`) 依次为接缝数、分段数、活跃粗尺度数、计划代价。单行守卫的 p=12 实例为 (2048,3,2,4096)，p=32 为 (2147483648,3,2,512)。后者直接计算计划代价，没有枚举完整展开。另有非法串、平局、哨兵和 K=0,1,2 的双柱回归。这些运行用于检测实现变化。

- `切片回归` (`SliceChecks.log`) 有 14 组边界案例。两组 p=32 的缓存运行均跨过 2,147,483,648 条接缝，分别使用 512 和 1,527 个计划代价单位，双轨答案分别为各 (1,false) 和各 (1,true)。[逐位回归](../../tcs_tm_extension/PhaseChecks.lean) 包括 961 个有符号数对、465 组除法与约分、输入的全部前缀、幂和非法串。在微型有效实例上用 14 位宽度运行两种轨道的串行核心以控制用时。大实例用已证等价的缓存求值，没有执行统一保守宽度下的完整大实例时钟。
- `机器回归` (`RailChecks.log`) 对调用、返回、退出执行 31×15×3=1,395 组检查，另有 63 个递归程序输入。以栈机和实际编译出的多带机分别核对八个工作寄存器和停机状态。其他检查含双轨封包、1,920 个分段案例、几何答案、深度和体积门限。存在性证明无需输出整张通用控制表。
- `节点表回归` (`NodeChecks.log`) 将两个 2³¹ 条接缝的实例编码、解码，在读回的表上分别重算两轨。表长 512、1,527，编码长 493,056、1,598,769 位，非空地址自合并分别 31、93 次。点盒与墙角例也显示了两轨的不同结果。
- `写出回归` (`WriterChecks.log`) 对 31 个字运行一个带递归和分段输出的具体程序，在栈机和编译后的多带机上核对九个寄存器与停机状态。另有 511 个倍增日程、511 个短非法字和 8 个小实例的比较。252 位的单片正确封包通过检查，分别翻转其中任意一位都被拒绝，另测截短、尾串、非法输入和对长实例提交空候选。实际命令解释器在两组 2³¹ 接缝的实例上分别产生 493,077 和 1,598,790 位的完整封包。对应的图字段与原表逐位相同。大算例没有将整张通用多带控制表展开逐指令执行。
- `双柱全串回归` (`GeneratorChecks.log`) 枚举长度至 10 的全部 2,047 个位串。其中 8 个为合法公式，没有合法链。另对 r,m 各取 1 或 2 枚举全部 4,232 个有序宽三公式，逐个比较直接赋值计数、序列化、反向解码及精度上下界。另测末尾多位、文字越界、截短与错误终端标志。
- `双重重放` (`verify.log`) 中 leanchecker 和 leanchecker-paranoid 均对 ReviewProofs 使用 --fresh，退出码均为 0。`逐文件核对` (`comparison.log`) 记录基线与论文证据的一致性。
- 归档可用 `python -B -X utf8 pack.py --check TCS_Lean24_PhaseWriter.zip` 做 CRC 和文件散列核对。
- 本机可把下列两行加入上述命令前，设置当前 PowerShell 进程的搜索路径。

```powershell
$leanBin = Join-Path $HOME 'Documents\Codex\2026-12-18\new-chat\work\sandbox\runtime\bin'
$env:Path = $leanBin + ';' + (Join-Path $HOME '.cache\codex-runtimes\codex-primary-runtime\dependencies\python') + ';' + $env:Path
```

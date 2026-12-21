# 第二篇论文的 Lean 4 证明对照

按 TCS R4.9 的 27 个编号结果核对，使用 `RoundedGeometry 2.4`、独立扩展 [Upgrade.lean](Upgrade.lean)（33 条定理）与多带图灵机覆盖层 [`tcs_tm_extension/`](../../../tcs_tm_extension/README.md)（285 个模块、3,425 条声明、48 项核心结果）。共享基线源码版本为 `b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`。

**第 4–5 节的几何计数归约已从实际守卫列表证到连续连通分量。** 两条轨道分别对应先取并集得到的原集、该并集的环境内部，半径均取零。证明在具有最小上界性质的线性有序域上进行，`RN.CompleteD F` 是显式条件。

**形式化与纸面证明的分工。** 在基线库与 `Upgrade.lean` 之上，[`tcs_tm_extension/`](../../../tcs_tm_extension/README.md) 进一步将第 3.2 定理的原始比特串周期分割、$V\cdot\mathrm{poly}(s)$ 摘要 DAG 输出器与多项式验证器、第 5 节规范生成器下的双柱单 `#P` 查询完备性及 $\mathrm{GapP}\iff\mathrm{NP}\subseteq\mathrm{SPP}$、以及第 7 节任意实半径无承诺全串 `PSPACE` 完备性落到了多带图灵机；并行行定理 4.3 与定理 1.1 `FPSPACE(poly)` 的显式控制表仍由正文纸面证明给出。

## 选择复验包

- **第二篇独立导出包**（通过 [`../../../export.py --paper TCS`](../../../export.py) 导出，对应 [`../../../RoundedGuards/`](../../../RoundedGuards/)）：含 90 个证明模块、469 项具名公理审计，入口为 `RoundedGuards`。第 4–5 节从 `RowsTheorems.lean`、`RowsCircuit.lean`、`RowsBranches.lean` 和 `RowsSize.lean` 开始阅读。
- **全库包**（[仓库根目录 `../../../`](../../../README.md)）：含 297 个证明模块、1,269 项具名公理审计，已包含独立包理论。入口为 `RoundedGeometry`。需核查跨论文桥接、原始 QBF 比特流、一般网格和临界端点时，使用全库包。
- [定理索引](PaperIndex.lean) 按原有 25 个编号结果列出 77 个不同的 Lean 声明。[完整签名及公理报告](PaperIndex.log) 可直接查看每条声明所需的假设。
- [扩展索引](UpgradeAudit.lean) 覆盖 R4.9 的 33 条新增定理。[核验记录](upgrade-records/results.json) 给出源码摘要、构建与两种内核重放命令。
- [多带图灵机覆盖层](../../../tcs_tm_extension/README.md) 覆盖 48 项机器级核心结果（[`ResultAudit.lean`](../../../tcs_tm_extension/ResultAudit.lean)）。
- [附加算例](PaperExamples.lean) 可在构建全库后编译。[算例公理报告](PaperExamples.log) 单独列出 7 项声明。它们不计入上面的审计条数。

## 第 4–5 节的精确结论

令 `N = 2^r`，`K` 为满足赋值数，`a₂` 为含两个不同变量的单调子句数，`D_f` 为各子句失败赋值数的和。串联的三文字子句允许重复，正负文字并存时按真值判定重言式。更短的非空子句可通过重复首文字补齐。Lean 的几何定理以良构的非空生成器为输入。

| 构造 | 对两条轨道都成立的结论 | 主要入口 |
|---|---|---|
| 任意宽度并行行 | 单个切片贡献 `1 + [每行都有活跃删除] + Σ max(gᵢ−1,0)`，总数为各切片之和 | `parallel_slice`、`parallel_geometry` |
| 宽度至多一 | 按每一位允许的两个真值计算乘积，有空行时取 `N` | `width_one` |
| 单调 2-CNF | `C = N + a₂·N/4 + K`，一次查询后减去已知偏移 | `monotone_query` |
| 串联，零柱或一柱 | 分别为 `N+D_f`、`1+D_f` | `CNF.serial_geometry` |
| 串联，两柱 | `C+N+[K>0] = 2+D_f+K`，探针连通等价于 `K>0` | `CNF.serial_identity`、`CNF.serial_probe` |
| 两柱，增加一位自由变量 | `N,D_f,K` 同时翻倍，`K = ⌊(C′+2N+1−(2+2D_f))/2⌋`。先加再减，覆盖 `K=0,1` | `CNF.single_query`、`Circuit.circuit_query` |
| 两柱计数的条件性障碍 | 给定正确的两柱计数树，构造两棵树，其接受路径数差恰为 `[K>0]`。对有 `n` 根线的 NAND 电路，正项树深度至多 `10n+6`，负项至多 `max(n,计数树深度)+1` | `Branch.gap`、`Branch.circuit_gap` |

## 逐项核对

第 3 节的命名空间为 `Wiring.Summary`、`Wiring.Phase`、`Wiring.Rows.Template`，第 4–5 节为 `Wiring.Rows`。第 6 节沿用 `Wiring` 和 `Wiring.Frame`。全库的扩展在 `Unified`、`CrossPaper`、`Upgrade` 和 `Uniform.TM` 中。详细签名以对应 Lean 文件为准。

| R4.9 | 主要 Lean 声明 | 证明范围及边界 |
|---|---|---|
| 定理 1.1 | `CountingQueries.stream_queries`、`bit_reconstruction`、`Quotients.count_spec` | 两轨的几何归约、奇偶读出与逐位恢复。多带机无承诺 PSPACE 完备性见 `Uniform.TM.total_pspace`；`FPSPACE(poly)` 控制表由正文给出。 |
| 引理 2.1 | `Rank.ownership`、`Rank.union`、`Rank.metric` | 中点归属、有限秩区间及边界。 |
| 引理 2.2 | `Unified.count_equiv`、`Margin.Products.reach_iff`、`grid_chains` | 有限网格的多边形路径与分量等价，具体构造验证接触和链条件。 |
| 引理 3.1 | `Graph.partition`、`joined`、`associative`、`count_root` | 局部边和共享探针的切片图，先作传递闭包再隐藏接口，计入新封闭分量。 |
| 定理 3.2 | `period`、`grid_threshold`、`DAG.grid_split`、`compress`、`logarithmic`、`Uniform.TM.phase_writer`、`phase_verify` | 基线库证明格点细分、倍增与节点上界；`tcs_tm_extension` 从原始比特串提取周期证书并给出多带机 DAG 输出器与多项式验证器。 |
| 定理 3.3 | `guards_count`、`model_size`、`tile_union`、`exposed_iff`、`physical_lower` | `frame r` 取 `r+8` 位小数，`2r` 个守卫，`8·2^r` 个锚秩，两条连续轨道均至少需要 `2^r` 种模板。 |
| 引理 4.1 | `read_cell`、`apart`、`gray_perm` | 含周期 16 的互补读位、唯一秩、Gray 补码双射。 |
| 引理 4.2 | `segment_exists`、`parallel_slice`、`parallel_geometry` | 任意有限合法删除集、被困中段与跨切片总和。 |
| 定理 4.3 | `width_one`、`parallel_witnesses`、`Branch.parallel_verifier`、`monotone_query`、`Upgrade.Parallel.top_count`、`graph_recovery` | 窄行公式、接受路径数、首真位置唯一性、副本支持集和非空选择计数、给定系数界与展开式后从实际几何答案取回模型数。 |
| 引理 5.1 | `flank`、`tower_path`、`end_path`、`contact`、`faithful` | 两端柱与探针连通，排除角点和跨切片捷径。 |
| 定理 5.2 | `CNF.mask_offset`、`serial_geometry`、`serial_probe`、`Branch.models_ok` | 三种柱数的连续计数和探针判定。 |
| 推论 5.3 | `CNF.single_query`、`Circuit.parsimonious`、`circuit_query`、`Upgrade.Chains.metric_pair`、`Uniform.TM.two_pillars_total` | 两柱双向计数恒等式、自由变量解码、NAND 网表保数转换及多带机单 `#P` 查询完备性。 |
| 推论 5.4 | `CNF.characteristic`、`Branch.circuit_gap`、`Upgrade.Chains.gap_iff`、`Uniform.TM.full_signed_iff` | 差表示与可满足性小间隙的等价及多带机 `GapP ⇔ NP ⊆ SPP`。 |
| 命题 5.5 | `Upgrade.Decode.decoded`、`literal_read`、`dimensions`、`pillar_count` | 从给定坐标框架下换序的生成列表恢复删点、文字、末行和柱数；一般输入解析见正文和 `canonical.py`。 |
| 引理 6.1–6.4 | `station_cell`、`row_hit`、`words_exact`、`Pillar.odd_filter_iff`、`Decoder.matrix_chain`、`no_shortcuts` | 站点与行入射规则、奇子块过滤、叶端矩阵通路及三套列表意外接触排除。 |
| 定理 6.5–引理 6.7 | `physical_truth`、`physical_counts`、`physical_difference`、`physical_parity`、`Unified.Quotients.count_spec` | 从闭 QBF 正规化到连续探针可达、计数差、双副本奇偶读出及逐位重构。 |
| 定理 7.1–7.4 | `Margin.Products.thick_products`、`Margin.sharp_width`、`Unified.Rails.exact_closed`、`broad_counts`、`CrossPaper.unit_gap` | 严格大于 `2ε` 保持性与等号反例、根探针精确谱、共同半径窗口与临界谱判据。 |
| 定理 7.5 | `Unified.Rails.Endpoint.hardness`、`upper` | 承诺单位上确界下的比特串归约、探针安全、写入步数与有界搜索状态位宽。 |
| 推论 7.6 | `Upgrade.Spectra.half_open`、`sup_one`、`bypass_false`、`unfilled_true`、`Uniform.TM.total_pspace` | 开立方体极限与严格余量判据、两种具体构造的真值对应及无承诺全串多带机 `PSPACE` 完备性。 |

## 复验

从 `artifacts/tcs/` 目录运行 `python -B check.py --upgrade`，在临时工程中构建 `Upgrade.lean` 并审计 33 条定理公理及两种 `--fresh` 重放。随包记录保存在 `evidence/upgrade-records/`，复验输出写入 `evidence/upgrade-rerun/`。从仓库根目录运行 `python -B verify.py` 与 `python -B tcs_tm_extension/verify_extension.py` 可完整复验全库与多带机覆盖层。

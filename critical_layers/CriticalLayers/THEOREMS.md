# 定理索引

[公开入口](CriticalLayers.lean) 导入 109 个实现模块。[完整目录](DECLARATIONS.md) 收录 1,222 项手写声明、所在行和公理依赖。复核文件只导入公开入口，包装定义与定理另计。所有路径都从本目录出发。

## 首选入口

| 要核实的判断 | 入口 |
|---|---|
| 同一个最近点流满足精确速度、相容与恢复 | [`quantitative_gap`](CriticalLayers/GapTheorem.lean#L40) |
| 无需调用该流的自然分量双射 | [`independent_chain`](CriticalLayers/Independent.lean#L49) |
| 同场异答迫使任一实现遇到碰撞 | [`loss_location`](CriticalLayers/EndpointLoss.lean#L64) |
| 任意划分在固定物理盒和探针上实现 | [`realize_partition`](CriticalLayers/Realization.lean#L83) |
| 明确的观察、共同等距类型与最少位数 | [`enhanced_universality`](CriticalLayers/Observation.lean#L93) |
| 可直接从二值邻接表生成实际程序 | [`Simple.specification`](CriticalLayers/GraphCompiler.lean#L62) |
| 闭扰动中心集强形变收缩到折线图 | [`Graph.physical_graph`](CriticalLayers/GraphRetraction.lean#L51) |
| 无碰撞处只需额外知道两针安全性 | [`regular_decoder`](CriticalLayers/RegularDecoder.lean#L51) |
| 一张划分同时覆盖所有半径 | [`FiltrationCode.off_diagonal`](CriticalLayers/AllRadii.lean#L63) |
| 一次实现划分与独立的每针对角位 | [`Roof.simultaneous`](CriticalLayers/TwoEvents.lean#L72) |
| 仅用高度表即可达到全场最优代价 | [`FiltrationCode.Solver.same_cost`](CriticalLayers/TableRecovery.lean#L119) |
| 实际求解器整数编解码往返 | [`FiltrationCode.Solver.solver_codec`](CriticalLayers/OptimalCodec.lean#L100) |
| 指定任意非负高度表，一般网格中可实现哪些标记 | [`Profile.universal`](CriticalLayers/ProfileRealization.lean#L70) |
| 合格的既定高度表有多少补法 | [`Profile.completion_count`](CriticalLayers/HeightEncode.lean#L98) |
| 以同一场见证精确位数，所有局部编号可解 | [`Profile.complete_family`](CriticalLayers/AdaptiveTheorem.lean#L15) |
| 最短局部编码及其通用上界 | [`Profile.adaptive`](CriticalLayers/AdaptiveTheorem.lean#L43) |
| 另固定无标号等距类型和所有分量数，代价仍不变 | [`Profile.numerical_tower`](CriticalLayers/HeightTower.lean#L46) |

下表为便于阅读省略了 `CriticalLayers.`，站点部分还省略 `Station.`。使用时可复制完整目录里的全名。文件链接中的行号是本版源码的实际位置。

## A　无碰撞区间与分量

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [TargetMotion](CriticalLayers/TargetMotion.lean) | 按源编码证明目标仿射与端点复合 | [`motion_target_affine`](CriticalLayers/TargetMotion.lean#L18) · [`motion_target_bound`](CriticalLayers/TargetMotion.lean#L53) · [`motion_to_endpoint_comp`](CriticalLayers/TargetMotion.lean#L64) |
| [ClearanceField](CriticalLayers/ClearanceField.lean) | 距离函数存在、严格和弱水平集、连续性 | [`field_exists`](CriticalLayers/ClearanceField.lean#L16) · [`FieldOf.strict_iff`](CriticalLayers/ClearanceField.lean#L24) · [`FieldOf.lip`](CriticalLayers/ClearanceField.lean#L50) |
| [RelativeMotion](CriticalLayers/RelativeMotion.lean) | 相对联合连续与路径像 | [`JointOn`](CriticalLayers/RelativeMotion.lean#L17) · [`motion_endpoint_joint`](CriticalLayers/RelativeMotion.lean#L66) |
| [ClearanceFlow](CriticalLayers/ClearanceFlow.lean) | 固定、相容、直线轨迹及精确速度 | [`push_joint`](CriticalLayers/ClearanceFlow.lean#L32) · [`push_height`](CriticalLayers/ClearanceFlow.lean#L78) · [`push_distance`](CriticalLayers/ClearanceFlow.lean#L88) · [`push_comp`](CriticalLayers/ClearanceFlow.lean#L100) · [`push_line`](CriticalLayers/ClearanceFlow.lean#L122) |
| [Recovery](CriticalLayers/Recovery.lean) | 最近点、满像、Minkowski 恢复与闭包 | [`nearest_core`](CriticalLayers/Recovery.lean#L17) · [`recover_closed`](CriticalLayers/Recovery.lean#L42) · [`recover_open`](CriticalLayers/Recovery.lean#L57) · [`closure_levels`](CriticalLayers/Recovery.lean#L106) |
| [GapRetraction](CriticalLayers/GapRetraction.lean) | 统一强形变与两个同伦复合 | [`Strong`](CriticalLayers/GapRetraction.lean#L15) · [`InclusionEquiv`](CriticalLayers/GapRetraction.lean#L26) · [`common_strong_retract`](CriticalLayers/GapRetraction.lean#L111) · [`empty_core`](CriticalLayers/GapRetraction.lean#L130) |
| [OneSided](CriticalLayers/OneSided.lean) | 不借助定量流的左右端证明 | [`survivor`](CriticalLayers/OneSided.lean#L30) · [`left_preserves`](CriticalLayers/OneSided.lean#L62) · [`right_preserves`](CriticalLayers/OneSided.lean#L82) · [`critical_diagram`](CriticalLayers/OneSided.lean#L108) |
| [Independent](CriticalLayers/Independent.lean) | 独立消去分量双射的共同源或目标 | [`common_source`](CriticalLayers/Independent.lean#L29) · [`common_target`](CriticalLayers/Independent.lean#L36) · [`independent_chain`](CriticalLayers/Independent.lean#L49) |
| [GapTheorem](CriticalLayers/GapTheorem.lean) | A 的总入口及两侧同伦等价 | [`FlowSpec`](CriticalLayers/GapTheorem.lean#L15) · [`quantitative_gap`](CriticalLayers/GapTheorem.lean#L40) · [`FlowSpec.chain`](CriticalLayers/GapTheorem.lean#L52) · [`critical_equivalences`](CriticalLayers/GapTheorem.lean#L75) |
| [LevelBridge](CriticalLayers/LevelBridge.lean) | 极限代表表与端点求解器报告 | [`core_reps_for_gap`](CriticalLayers/LevelBridge.lean#L17) · [`endpoint_from_labels`](CriticalLayers/LevelBridge.lean#L35) · [`labels_report`](CriticalLayers/LevelBridge.lean#L67) |
| [PinExit](CriticalLayers/PinExit.lean) | 一维针退出与距离场相同的开闭谱 | [`Line.Exit.one_component`](CriticalLayers/PinExit.lean#L78) · [`Line.Exit.counterexample`](CriticalLayers/PinExit.lean#L91) |
| [Nonextension](CriticalLayers/Nonextension.lean) | 断点处任何最近选择均无双侧极限 | [`Line.Puncture.core`](CriticalLayers/Nonextension.lean#L41) · [`Line.Puncture.empty`](CriticalLayers/Nonextension.lean#L69) · [`Line.Puncture.no_limit`](CriticalLayers/Nonextension.lean#L98) · [`Line.Puncture.no_extension`](CriticalLayers/Nonextension.lean#L114) |

## A 与 B　端点定位和裁剪

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [Interiors](CriticalLayers/Interiors.lean) | 等距离场、等内部和危险集闭包 | [`distance_iff_interior`](CriticalLayers/Interiors.lean#L45) · [`same_bad_closure`](CriticalLayers/Interiors.lean#L65) |
| [ClippedCells](CriticalLayers/ClippedCells.lean) | 单点裁剪层的充要刻画与盒面接触 | [`Clipping.distance_iff_thin_cells`](CriticalLayers/ClippedCells.lean#L158) · [`Clipping.different_cube_touches_face`](CriticalLayers/ClippedCells.lean#L172) |
| [EndpointLoss](CriticalLayers/EndpointLoss.lean) | 分歧半径唯一与任意实现的碰撞必要性 | [`endpoint_loss`](CriticalLayers/EndpointLoss.lean#L38) · [`shared_threshold`](CriticalLayers/EndpointLoss.lean#L52) · [`loss_location`](CriticalLayers/EndpointLoss.lean#L64) |
| [MandatoryContact](CriticalLayers/MandatoryContact.lean) | 每条成功路径上的真实接触 | [`loss_cube`](CriticalLayers/MandatoryContact.lean#L21) · [`Realization.forced_event`](CriticalLayers/MandatoryContact.lean#L52) · [`Realization.unavoidable`](CriticalLayers/MandatoryContact.lean#L66) |
| [RegularDecoder](CriticalLayers/RegularDecoder.lean) | 无碰撞处的两针解码与同场必然碰撞 | [`shared_model`](CriticalLayers/RegularDecoder.lean#L26) · [`regular_decoder`](CriticalLayers/RegularDecoder.lean#L51) · [`collision_of_shared_pins`](CriticalLayers/RegularDecoder.lean#L58) · [`pin_table_decoder`](CriticalLayers/RegularDecoder.lean#L67) |

## B　舍入、字表与站点

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [Binary32Ranks](CriticalLayers/Binary32Ranks.lean) | 相邻墙、锚秩、所有物理端点及有限性 | [`physical_guards`](CriticalLayers/Binary32Ranks.lean#L42) · [`anchor_rounds`](CriticalLayers/Binary32Ranks.lean#L76) · [`y_low_tie`](CriticalLayers/Binary32Ranks.lean#L81) |
| [Binary32Gates](CriticalLayers/Binary32Gates.lean) | 任意实输入的两次舍入与原像 | [`horizontal`](CriticalLayers/Binary32Gates.lean#L22) · [`vertical`](CriticalLayers/Binary32Gates.lean#L109) |
| [StationAxes](CriticalLayers/StationAxes.lean) | 无重复枚举和双向坐标编解码 | [`Deck`](CriticalLayers/StationAxes.lean#L14) · [`Layout`](CriticalLayers/StationAxes.lean#L78) · [`Deck.decode_encode`](CriticalLayers/StationAxes.lean#L69) |
| [Network](CriticalLayers/Network.lean) | 两种纵窗、有效边、局部安全集 | [`Net`](CriticalLayers/Network.lean#L13) · [`Window`](CriticalLayers/Network.lean#L41) · [`active`](CriticalLayers/Network.lean#L45) · [`Region`](CriticalLayers/Network.lean#L66) |
| [Translation](CriticalLayers/Translation.lean) | 绝对物理坐标、基准与探针精确嵌入 | [`absolute`](CriticalLayers/Translation.lean#L97) · [`embed_probe`](CriticalLayers/Translation.lean#L142) · [`clip_iff`](CriticalLayers/Translation.lean#L146) |
| [GateReadout](CriticalLayers/GateReadout.lean) | 求取真实输入与输出秩，以及门判定 | [`readout_exists`](CriticalLayers/GateReadout.lean#L61) · [`pass_iff`](CriticalLayers/GateReadout.lean#L92) |
| [StationProgram](CriticalLayers/StationProgram.lean) | 可执行字表与共享锚结构 | [`makeProgram`](CriticalLayers/StationProgram.lean#L35) · [`word_count`](CriticalLayers/StationProgram.lean#L59) · [`star_shape`](CriticalLayers/StationProgram.lean#L78) |
| [ProgramRegion](CriticalLayers/ProgramRegion.lean) | 原始程序与局部几何完全等价 | [`region_iff`](CriticalLayers/ProgramRegion.lean#L98) · [`raw_region`](CriticalLayers/ProgramRegion.lean#L111) |
| [StationErosion](CriticalLayers/StationErosion.lean) | 逐点必要条件和充分性 | [`forced_high`](CriticalLayers/StationErosion.lean#L49) · [`forced_gate`](CriticalLayers/StationErosion.lean#L65) · [`at_most_one_other`](CriticalLayers/StationErosion.lean#L85) · [`erosion_iff`](CriticalLayers/StationErosion.lean#L90) |
| [StationLegs](CriticalLayers/StationLegs.lean) | 显式折线、房间和通道凸性 | [`edge_path`](CriticalLayers/StationLegs.lean#L119) · [`point_to_station`](CriticalLayers/StationLegs.lean#L129) |
| [StationPaths](CriticalLayers/StationPaths.lean) | 局部常值排除绕路及代表表 | [`no_detour`](CriticalLayers/StationPaths.lean#L32) · [`station_iff`](CriticalLayers/StationPaths.lean#L45) · [`station_reps`](CriticalLayers/StationPaths.lean#L63) · [`station_count`](CriticalLayers/StationPaths.lean#L79) |
| [Isometry](CriticalLayers/Isometry.lean) | 等距保持三轨、路径、分量与距离 | [`Matches.track`](CriticalLayers/Isometry.lean#L75) · [`Matches.counts`](CriticalLayers/Isometry.lean#L106) · [`Matches.clearance`](CriticalLayers/Isometry.lean#L119) |
| [PhysicalStation](CriticalLayers/PhysicalStation.lean) | 物理程序的侵蚀、路径和全部分量 | [`physical_erosion`](CriticalLayers/PhysicalStation.lean#L32) · [`physical_path`](CriticalLayers/PhysicalStation.lean#L36) · [`actual_count`](CriticalLayers/PhysicalStation.lean#L48) |
| [CommonField](CriticalLayers/CommonField.lean) | 两种构造的共同内部和闭包 | [`Shared.common_field`](CriticalLayers/CommonField.lean#L70) · [`Shared.floor_interior`](CriticalLayers/CommonField.lean#L87) · [`Shared.safe_closure`](CriticalLayers/CommonField.lean#L144) |

## B　划分、计数与实例

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [Bipartite](CriticalLayers/Bipartite.lean) | 完全二部图两种编译方式及双向边表 | [`directed_once`](CriticalLayers/Bipartite.lean#L30) · [`floor_fans`](CriticalLayers/Bipartite.lean#L95) · [`phase_fans`](CriticalLayers/Bipartite.lean#L100) |
| [FanPaths](CriticalLayers/FanPaths.lean) | 三段图连通关系与代表点 | [`Fans.middle`](CriticalLayers/FanPaths.lean#L43) · [`Fans.all_links`](CriticalLayers/FanPaths.lean#L65) · [`Fans.physical_matrix`](CriticalLayers/FanPaths.lean#L93) |
| [StationCounts](CriticalLayers/StationCounts.lean) | 全部实半径三计数和代表表长度 | [`counts`](CriticalLayers/StationCounts.lean#L15) · [`Fans.all_radii_counts`](CriticalLayers/StationCounts.lean#L103) · [`Fans.critical_three_counts`](CriticalLayers/StationCounts.lean#L110) · [`Fans.computed_counts`](CriticalLayers/StationCounts.lean#L125) |
| [PartitionReports](CriticalLayers/PartitionReports.lean) | 实际求解器的唯一谱和端点位 | [`answer_of_spectrum`](CriticalLayers/PartitionReports.lean#L14) · [`Fans.solver_pair_answer`](CriticalLayers/PartitionReports.lean#L29) · [`Fans.solver_matrix`](CriticalLayers/PartitionReports.lean#L54) |
| [Partitions](CriticalLayers/Partitions.lean) | 任意等价关系的函数编码与固定字表模板 | [`Partition.label_iff`](CriticalLayers/Partitions.lean#L37) · [`fixed_template`](CriticalLayers/Partitions.lean#L68) · [`floor_fields`](CriticalLayers/Partitions.lean#L98) |
| [Realization](CriticalLayers/Realization.lean) | B 的总入口及共同摘要 | [`Realization`](CriticalLayers/Realization.lean#L16) · [`realize_partition`](CriticalLayers/Realization.lean#L83) · [`Realization.fixed_summary`](CriticalLayers/Realization.lean#L96) · [`Realization.critical_labels`](CriticalLayers/Realization.lean#L115) |
| [Examples](CriticalLayers/Examples.lean) | 六维和九维实例及任意阶对照 | [`Six.opposite_answers`](CriticalLayers/Examples.lean#L28) · [`Six.equal_counts`](CriticalLayers/Examples.lean#L35) · [`Six.interior_example`](CriticalLayers/Examples.lean#L55) · [`phase_realization`](CriticalLayers/Examples.lean#L67) |
| [Five](CriticalLayers/Five.lean) | 五维、七字的等距反例 | [`Five.iso`](CriticalLayers/Five.lean#L37) · [`Five.diagram`](CriticalLayers/Five.lean#L45) · [`Five.common`](CriticalLayers/Five.lean#L62) |

## B　对称性、位置优化和信息量

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [Permutations](CriticalLayers/Permutations.lean) | 逆置换、轴作用、最大范数等距 | [`Perm`](CriticalLayers/Permutations.lean#L14) · [`Perm.isometry`](CriticalLayers/Permutations.lean#L56) · [`Layout.axesPerm`](CriticalLayers/Permutations.lean#L73) |
| [Relabel](CriticalLayers/Relabel.lean) | 字编码、门、物理安全集和所有轨道的置换 | [`Rename.words`](CriticalLayers/Relabel.lean#L51) · [`Rename.all_tracks`](CriticalLayers/Relabel.lean#L111) |
| [Symmetry](CriticalLayers/Symmetry.lean) | 平衡构造与公共探针独立位 | [`balanced_isometry`](CriticalLayers/Symmetry.lean#L58) · [`balanced_realization`](CriticalLayers/Symmetry.lean#L75) · [`Bits.independent_bits`](CriticalLayers/Symmetry.lean#L95) |
| [Information](CriticalLayers/Information.lean) | 有限目录、消息单射与可达位数 | [`bell`](CriticalLayers/Information.lean#L29) · [`bell_unique`](CriticalLayers/Information.lean#L34) · [`Realization.message_injective`](CriticalLayers/Information.lean#L82) · [`Realization.exact_bits`](CriticalLayers/Information.lean#L133) |
| [Capacity](CriticalLayers/Capacity.lean) | 降序类容量和位置单射 | [`Capacity.size`](CriticalLayers/Capacity.lean#L9) · [`Capacity.seats`](CriticalLayers/Capacity.lean#L14) · [`Capacity.ranked_size`](CriticalLayers/Capacity.lean#L94) · [`Capacity.place_inj`](CriticalLayers/Capacity.lean#L117) |
| [OptimalPacking](CriticalLayers/OptimalPacking.lean) | 单射扩张和固定分组最少位置数 | [`Capacity.Universal`](CriticalLayers/OptimalPacking.lean#L49) · [`Capacity.extend_ok`](CriticalLayers/OptimalPacking.lean#L16) · [`Capacity.upper`](CriticalLayers/OptimalPacking.lean#L53) · [`Capacity.lower`](CriticalLayers/OptimalPacking.lean#L93) |
| [PackedFans](CriticalLayers/PackedFans.lean) | 保留右站点的容量压缩 | [`Capacity.packed_rename`](CriticalLayers/PackedFans.lean#L22) · [`Capacity.packed_fans`](CriticalLayers/PackedFans.lean#L27) |
| [Clique](CriticalLayers/Clique.lean) | 完全候选图与等色临界边 | [`Clique.program`](CriticalLayers/Clique.lean#L37) · [`Clique.size`](CriticalLayers/Clique.lean#L39) · [`Clique.links`](CriticalLayers/Clique.lean#L85) |
| [Compact](CriticalLayers/Compact.lean) | 任意满射颜色分配的完整实现 | [`Clique.critical_reps`](CriticalLayers/Compact.lean#L18) · [`Clique.raw_counts`](CriticalLayers/Compact.lean#L35) · [`Clique.family`](CriticalLayers/Compact.lean#L59) |
| [CompactFamilies](CriticalLayers/CompactFamilies.lean) | 两种更小维数及适用模型内的下界 | [`Capacity.harmonic`](CriticalLayers/CompactFamilies.lean#L17) · [`Capacity.linear`](CriticalLayers/CompactFamilies.lean#L41) · [`Capacity.linear_lower`](CriticalLayers/CompactFamilies.lean#L54) |
| [Observation](CriticalLayers/Observation.lean) | 无额外不敏感假设的明确观察与精确位数 | [`view`](CriticalLayers/Observation.lean#L30) · [`enhanced`](CriticalLayers/Observation.lean#L39) · [`CanRead`](CriticalLayers/Observation.lean#L74) · [`enhanced_universality`](CriticalLayers/Observation.lean#L93) |

## B　盒内通道与相位

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [InteriorGates](CriticalLayers/InteriorGates.lean) | 局部坐标共同场、共同字表与严格盒内路径 | [`phase_words`](CriticalLayers/InteriorGates.lean#L20) · [`phase_fields`](CriticalLayers/InteriorGates.lean#L30) · [`Internal.critical_inside`](CriticalLayers/InteriorGates.lean#L117) |
| [BothAxes](CriticalLayers/BothAxes.lean) | 同时置换站点轴与控制轴 | [`Reindex`](CriticalLayers/BothAxes.lean#L35) · [`Reindex.physical_map`](CriticalLayers/BothAxes.lean#L85) |
| [PhaseSymmetry](CriticalLayers/PhaseSymmetry.lean) | 盒内版的全轨等距与局部路径矩阵 | [`Phase.symmetry`](CriticalLayers/PhaseSymmetry.lean#L55) · [`Phase.local_matrix`](CriticalLayers/PhaseSymmetry.lean#L80) · [`Phase.inside_path`](CriticalLayers/PhaseSymmetry.lean#L87) |
| [PhaseInformation](CriticalLayers/PhaseInformation.lean) | 局部观察含相同字表和轨道类型的位数判据 | [`Phase.observe`](CriticalLayers/PhaseInformation.lean#L43) · [`Phase.common_data`](CriticalLayers/PhaseInformation.lean#L86) · [`Phase.exact_bits`](CriticalLayers/PhaseInformation.lean#L102) |

## B　图的几何实现

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [FiniteMax](CriticalLayers/FiniteMax.lean) | 有序域上有限最大值及扰动界 | [`Graph.peak`](CriticalLayers/FiniteMax.lean#L29) · [`Graph.peak_pick`](CriticalLayers/FiniteMax.lean#L63) · [`Graph.near_peak`](CriticalLayers/FiniteMax.lean#L74) |
| [GraphProjection](CriticalLayers/GraphProjection.lean) | 无除法投影和空间 Lipschitz 常数 | [`Graph.positive_secondary`](CriticalLayers/GraphProjection.lean#L76) · [`Graph.high_output`](CriticalLayers/GraphProjection.lean#L96) · [`Graph.projection_lipschitz`](CriticalLayers/GraphProjection.lean#L125) |
| [GraphShape](CriticalLayers/GraphShape.lean) | 折线图的像和逐点固定 | [`Graph.Skeleton`](CriticalLayers/GraphShape.lean#L20) · [`Graph.project_graph`](CriticalLayers/GraphShape.lean#L65) · [`Graph.project_fixed`](CriticalLayers/GraphShape.lean#L115) |
| [GraphMotion](CriticalLayers/GraphMotion.lean) | 两段直线形变均留在安全集内 | [`Graph.first_stage`](CriticalLayers/GraphMotion.lean#L52) · [`Graph.second_stage`](CriticalLayers/GraphMotion.lean#L68) |
| [Homotopy](CriticalLayers/Homotopy.lean) | 线性插值、拼接和等距搬运 | [`joint_splice`](CriticalLayers/Homotopy.lean#L52) · [`two_leg_retraction`](CriticalLayers/Homotopy.lean#L92) · [`Strong.transport`](CriticalLayers/Homotopy.lean#L116) |
| [GraphRetraction](CriticalLayers/GraphRetraction.lean) | 局部图和物理图的强形变收缩 | [`Graph.station_graph_equiv`](CriticalLayers/GraphRetraction.lean#L39) · [`Graph.physical_graph`](CriticalLayers/GraphRetraction.lean#L51) · [`Graph.embedded_legs`](CriticalLayers/GraphRetraction.lean#L84) |
| [Incidence](CriticalLayers/Incidence.lean) | 排除半边意外交叉 | [`Graph.leg_node_iff`](CriticalLayers/Incidence.lean#L43) · [`Graph.incidence`](CriticalLayers/Incidence.lean#L54) |
| [Contractible](CriticalLayers/Contractible.lean) | 临界值以上的每个物理分量可缩 | [`Strong.component`](CriticalLayers/Contractible.lean#L15) · [`Graph.contractible_above`](CriticalLayers/Contractible.lean#L43) |
| [GraphCompiler](CriticalLayers/GraphCompiler.lean) | 两个对称布尔矩阵到真实程序 | [`Simple.Matrices`](CriticalLayers/GraphCompiler.lean#L19) · [`Simple.compile`](CriticalLayers/GraphCompiler.lean#L50) · [`Simple.specification`](CriticalLayers/GraphCompiler.lean#L62) |

## 全半径编码　层间关系与消息数

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [NestedPartitions](CriticalLayers/NestedPartitions.lean) | 代表合并与折回弱类的抽象证明 | [`FiltrationCode.Nested`](CriticalLayers/NestedPartitions.lean#L39) · [`FiltrationCode.pack`](CriticalLayers/NestedPartitions.lean#L48) · [`FiltrationCode.Nested.edge`](CriticalLayers/NestedPartitions.lean#L80) · [`FiltrationCode.Nested.decode`](CriticalLayers/NestedPartitions.lean#L92) · [`FiltrationCode.pack_injective`](CriticalLayers/NestedPartitions.lean#L109) |
| [AllRadii](CriticalLayers/AllRadii.lean) | 同时读出全半径的非对角答案和对角位 | [`FiltrationCode.nested`](CriticalLayers/AllRadii.lean#L46) · [`FiltrationCode.off_diagonal`](CriticalLayers/AllRadii.lean#L63) · [`FiltrationCode.all_radii`](CriticalLayers/AllRadii.lean#L83) · [`FiltrationCode.diagonal_flags`](CriticalLayers/AllRadii.lean#L103) |
| [MessageCount](CriticalLayers/MessageCount.lean) | 一次选择读者与全半径消息上界 | [`FiltrationCode.Recovery`](CriticalLayers/MessageCount.lean#L62) · [`FiltrationCode.off_upper`](CriticalLayers/MessageCount.lean#L69) · [`FiltrationCode.full_upper`](CriticalLayers/MessageCount.lean#L78) · [`FiltrationCode.off_exact`](CriticalLayers/MessageCount.lean#L95) |

## 全半径编码　两个端点的物理下界

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [RoofProgram](CriticalLayers/RoofProgram.lean) | 在第二个舍入平局处裁出房间上墙 | [`Roof.program`](CriticalLayers/RoofProgram.lean#L29) · [`Roof.star`](CriticalLayers/RoofProgram.lean#L34) · [`Roof.read_upper`](CriticalLayers/RoofProgram.lean#L91) · [`Roof.row_iff`](CriticalLayers/RoofProgram.lean#L102) |
| [RoofRegion](CriticalLayers/RoofRegion.lean) | 上墙原像、公共内部与闭扰动公式 | [`Roof.region`](CriticalLayers/RoofRegion.lean#L21) · [`Roof.interior`](CriticalLayers/RoofRegion.lean#L67) · [`Roof.window`](CriticalLayers/RoofRegion.lean#L78) |
| [RoofMotion](CriticalLayers/RoofMotion.lean) | 纵向压缩给出同一核心 | [`Roof.common`](CriticalLayers/RoofMotion.lean#L98) · [`Roof.preserved`](CriticalLayers/RoofMotion.lean#L120) · [`Roof.paths`](CriticalLayers/RoofMotion.lean#L126) |
| [RoofSpectrum](CriticalLayers/RoofSpectrum.lean) | 自查询、不同标号、三轨计数与对称性 | [`Roof.diagonal`](CriticalLayers/RoofSpectrum.lean#L38) · [`Roof.off`](CriticalLayers/RoofSpectrum.lean#L46) · [`Roof.count_transfer`](CriticalLayers/RoofSpectrum.lean#L64) · [`Roof.tower`](CriticalLayers/RoofSpectrum.lean#L71) |
| [RoofFamily](CriticalLayers/RoofFamily.lean) | 任意划分和上墙状态的共同安放与求解 | [`Roof.compile`](CriticalLayers/RoofFamily.lean#L42) · [`Roof.matrix`](CriticalLayers/RoofFamily.lean#L73) · [`Roof.solve`](CriticalLayers/RoofFamily.lean#L99) · [`Roof.global_field`](CriticalLayers/RoofFamily.lean#L114) |
| [TwoEvents](CriticalLayers/TwoEvents.lean) | 两个端点的独立性与精确消息数 | [`Roof.simultaneous`](CriticalLayers/TwoEvents.lean#L72) · [`FiltrationCode.full_exact`](CriticalLayers/TwoEvents.lean#L105) · [`FiltrationCode.exact_costs`](CriticalLayers/TwoEvents.lean#L121) |
| [MarkedPacking](CriticalLayers/MarkedPacking.lean) | 带固定标记的分组模型最少位置数 | [`Capacity.MarkedUniversal`](CriticalLayers/MarkedPacking.lean#L10) · [`Capacity.marked_upper`](CriticalLayers/MarkedPacking.lean#L15) · [`Capacity.marked_lower`](CriticalLayers/MarkedPacking.lean#L34) |

## 全半径编码　数值表与最短整数

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [SolverHeights](CriticalLayers/SolverHeights.lean) | 数值高度由距离场确定，含空谱与零半径 | [`FiltrationCode.Solver.recover_answer`](CriticalLayers/SolverHeights.lean#L60) · [`FiltrationCode.Solver.above_iff`](CriticalLayers/SolverHeights.lean#L76) · [`FiltrationCode.Solver.weak_height`](CriticalLayers/SolverHeights.lean#L92) · [`FiltrationCode.Solver.same_heights`](CriticalLayers/SolverHeights.lean#L121) |
| [FiniteCode](CriticalLayers/FiniteCode.lean) | 扫描端点成功项，按严格代表合并 | [`FiltrationCode.Solver.child`](CriticalLayers/FiniteCode.lean#L31) · [`FiltrationCode.Solver.links`](CriticalLayers/FiniteCode.lean#L38) · [`FiltrationCode.Solver.encode`](CriticalLayers/FiniteCode.lean#L98) · [`FiltrationCode.Solver.decode`](CriticalLayers/FiniteCode.lean#L106) |
| [FiniteCorrect](CriticalLayers/FiniteCorrect.lean) | 可执行合并与抽象划分一致 | [`FiltrationCode.Solver.join_iff`](CriticalLayers/FiniteCorrect.lean#L43) · [`FiltrationCode.Solver.canonical`](CriticalLayers/FiniteCorrect.lean#L77) · [`FiltrationCode.Solver.program_roundtrip`](CriticalLayers/FiniteCorrect.lean#L103) · [`FiltrationCode.Solver.interchange`](CriticalLayers/FiniteCorrect.lean#L111) |
| [GrowthStrings](CriticalLayers/GrowthStrings.lean) | 首次出现次序与受限增长串唯一性 | [`FiltrationCode.Numbering.Growth`](CriticalLayers/GrowthStrings.lean#L12) · [`FiltrationCode.Numbering.growth_unique`](CriticalLayers/GrowthStrings.lean#L50) · [`FiltrationCode.Numbering.colours_growth`](CriticalLayers/GrowthStrings.lean#L96) · [`FiltrationCode.Numbering.renumber`](CriticalLayers/GrowthStrings.lean#L114) |
| [BellRecursion](CriticalLayers/BellRecursion.lean) | 动态规划、排名与反排名 | [`FiltrationCode.Numbering.ways_eq`](CriticalLayers/BellRecursion.lean#L44) · [`FiltrationCode.Numbering.read_number`](CriticalLayers/BellRecursion.lean#L84) · [`FiltrationCode.Numbering.write_number`](CriticalLayers/BellRecursion.lean#L103) |
| [BellRanking](CriticalLayers/BellRanking.lean) | 计数等于 Bell 数，划分编号与标记位可逆 | [`FiltrationCode.Numbering.bell_algorithm`](CriticalLayers/BellRanking.lean#L53) · [`FiltrationCode.Numbering.labels_index`](CriticalLayers/BellRanking.lean#L21) · [`FiltrationCode.Numbering.index_labels`](CriticalLayers/BellRanking.lean#L26) · [`FiltrationCode.Numbering.digits_correct`](CriticalLayers/BellRanking.lean#L100) · [`FiltrationCode.Numbering.packet_serial`](CriticalLayers/BellRanking.lean#L131) |
| [OptimalCodec](CriticalLayers/OptimalCodec.lean) | 最小整数位数和跨程序的整数编解码 | [`FiltrationCode.Solver.width_iff`](CriticalLayers/OptimalCodec.lean#L23) · [`FiltrationCode.Solver.minimal`](CriticalLayers/OptimalCodec.lean#L61) · [`FiltrationCode.Solver.transport`](CriticalLayers/OptimalCodec.lean#L73) · [`FiltrationCode.Solver.solver_codec`](CriticalLayers/OptimalCodec.lean#L100) |
| [TableRecovery](CriticalLayers/TableRecovery.lean) | 仅给高度表时任意解码器的最小代价 | [`FiltrationCode.off_exact_all`](CriticalLayers/TableRecovery.lean#L13) · [`FiltrationCode.Solver.TableRecovery`](CriticalLayers/TableRecovery.lean#L39) · [`FiltrationCode.Solver.table_exact`](CriticalLayers/TableRecovery.lean#L115) · [`FiltrationCode.Solver.same_cost`](CriticalLayers/TableRecovery.lean#L119) · [`FiltrationCode.Solver.widths`](CriticalLayers/TableRecovery.lean#L126) |

## 指定高度表　路径谱的可实现性

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [Profile](CriticalLayers/Profile.lean) | 可行性与同场实现的原始集合 | [`Profile.Coherent`](CriticalLayers/Profile.lean#L22) · [`Profile.Realizes`](CriticalLayers/Profile.lean#L26) · [`Profile.space`](CriticalLayers/Profile.lean#L93) |
| [ProfileGrid](CriticalLayers/ProfileGrid.lean) | 同一组墙、共同内部与距离场 | [`Profile.grid`](CriticalLayers/ProfileGrid.lean#L29) · [`Profile.common`](CriticalLayers/ProfileGrid.lean#L65) · [`Profile.common_field`](CriticalLayers/ProfileGrid.lean#L69) |
| [ProfilePaths](CriticalLayers/ProfilePaths.lean) | 自查询判据与经过纵窗的折线路径 | [`Profile.pin_iff`](CriticalLayers/ProfilePaths.lean#L40) · [`Profile.vertical`](CriticalLayers/ProfilePaths.lean#L52) · [`Profile.arm`](CriticalLayers/ProfilePaths.lean#L86) · [`Profile.path`](CriticalLayers/ProfilePaths.lean#L129) |
| [ProfileRealization](CriticalLayers/ProfileRealization.lean) | 任意连续路径的逆向排除与一般网格实现 | [`Profile.cooccur`](CriticalLayers/ProfileRealization.lean#L20) · [`Profile.necessary`](CriticalLayers/ProfileRealization.lean#L39) · [`Profile.realizes`](CriticalLayers/ProfileRealization.lean#L64) · [`Profile.universal`](CriticalLayers/ProfileRealization.lean#L70) |
| [ProfileOrder](CriticalLayers/ProfileOrder.lean) | 消去连续半径，改用有限的端点序 | [`Profile.below`](CriticalLayers/ProfileOrder.lean#L13) · [`Profile.Tests`](CriticalLayers/ProfileOrder.lean#L16) · [`Profile.tests_iff`](CriticalLayers/ProfileOrder.lean#L46) · [`Profile.feasible_iff`](CriticalLayers/ProfileOrder.lean#L65) |
| [ProfileReadout](CriticalLayers/ProfileReadout.lean) | 把一般路径谱与规范的求解器报告互译 | [`Profile.sound`](CriticalLayers/ProfileReadout.lean#L18) · [`Profile.Valid`](CriticalLayers/ProfileReadout.lean#L25) · [`Profile.readout_iff`](CriticalLayers/ProfileReadout.lean#L44) · [`Profile.table_iff`](CriticalLayers/ProfileReadout.lean#L92) |
| [ProfileCheck](CriticalLayers/ProfileCheck.lean) | 可执行的判定及任意合格表的通用往返 | [`Profile.check`](CriticalLayers/ProfileCheck.lean#L21) · [`Profile.check_program`](CriticalLayers/ProfileCheck.lean#L40) · [`Profile.realize_checked`](CriticalLayers/ProfileCheck.lean#L45) · [`Profile.exact_test`](CriticalLayers/ProfileCheck.lean#L54) · [`Profile.checked_codec`](CriticalLayers/ProfileCheck.lean#L61) |

## 指定高度表　独立选择和精确消息数

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [LocalDeck](CriticalLayers/LocalDeck.lean) | 依赖索引的有限乘积及事件去重 | [`Profile.Sections`](CriticalLayers/LocalDeck.lean#L21) · [`Profile.bundle`](CriticalLayers/LocalDeck.lean#L47) · [`Profile.uniqueList`](CriticalLayers/LocalDeck.lean#L63) · [`Profile.unique_nodup`](CriticalLayers/LocalDeck.lean#L76) |
| [LocalSelection](CriticalLayers/LocalSelection.lean) | 子类代表上的部分等价关系 | [`Profile.Selection`](CriticalLayers/LocalSelection.lean#L11) · [`Profile.Selection.mandatory`](CriticalLayers/LocalSelection.lean#L70) |
| [LocalFactor](CriticalLayers/LocalFactor.lean) | 代表在场或缺席的互逆分解与计数 | [`Profile.factor`](CriticalLayers/LocalFactor.lean#L11) · [`Profile.Selection.merge_split`](CriticalLayers/LocalFactor.lean#L68) · [`Profile.Selection.split_merge`](CriticalLayers/LocalFactor.lean#L73) · [`Profile.Selection.capacity`](CriticalLayers/LocalFactor.lean#L91) |
| [HeightClasses](CriticalLayers/HeightClasses.lean) | 数值高度可行性与严格、弱类最小代表 | [`Profile.Good`](CriticalLayers/HeightClasses.lean#L12) · [`Profile.Good.exists_bits`](CriticalLayers/HeightClasses.lean#L19) · [`Profile.parent`](CriticalLayers/HeightClasses.lean#L81) · [`Profile.leaderAt`](CriticalLayers/HeightClasses.lean#L84) |
| [HeightEvents](CriticalLayers/HeightEvents.lean) | 候选高度与所属弱类组成事件，计算各因子 | [`Profile.events`](CriticalLayers/HeightEvents.lean#L17) · [`Profile.children`](CriticalLayers/HeightEvents.lean#L20) · [`Profile.optional`](CriticalLayers/HeightEvents.lean#L24) · [`Profile.cost`](CriticalLayers/HeightEvents.lean#L35) · [`Profile.product_count`](CriticalLayers/HeightEvents.lean#L78) |
| [HeightDecode](CriticalLayers/HeightDecode.lean) | 从每一事件的选择组装全表 | [`Profile.combine`](CriticalLayers/HeightDecode.lean#L19) · [`Profile.local_link`](CriticalLayers/HeightDecode.lean#L39) · [`Profile.combine_valid`](CriticalLayers/HeightDecode.lean#L53) · [`Profile.combine_standard`](CriticalLayers/HeightDecode.lean#L86) |
| [HeightEncode](CriticalLayers/HeightEncode.lean) | 把全表限制到各事件，两个方向互逆 | [`Profile.separateAt`](CriticalLayers/HeightEncode.lean#L25) · [`Profile.combine_separate`](CriticalLayers/HeightEncode.lean#L56) · [`Profile.separate_combine`](CriticalLayers/HeightEncode.lean#L70) · [`Profile.completion_count`](CriticalLayers/HeightEncode.lean#L98) |
| [HeightCost](CriticalLayers/HeightCost.lean) | 同一场与同一组针上固定高度表的最少消息数 | [`Profile.CanQuery`](CriticalLayers/HeightCost.lean#L44) · [`Profile.recover_iff`](CriticalLayers/HeightCost.lean#L53) · [`Profile.sharp`](CriticalLayers/HeightCost.lean#L106) · [`Profile.bound`](CriticalLayers/HeightCost.lean#L118) |
| [HeightAlgorithm](CriticalLayers/HeightAlgorithm.lean) | 动态规划与有理数向有序域传递计数 | [`Profile.factorDP_eq`](CriticalLayers/HeightAlgorithm.lean#L40) · [`Profile.messages`](CriticalLayers/HeightAlgorithm.lean#L46) · [`Profile.checked_height`](CriticalLayers/HeightAlgorithm.lean#L63) · [`Profile.embed_cost`](CriticalLayers/HeightAlgorithm.lean#L99) |

## 指定高度表　实际最优编号

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [LocalWord](CriticalLayers/LocalWord.lean) | 局部的可选代表、编号与恢复 | [`Profile.localRank`](CriticalLayers/LocalWord.lean#L49) · [`Profile.localRead`](CriticalLayers/LocalWord.lean#L59) · [`Profile.local_correct`](CriticalLayers/LocalWord.lean#L68) |
| [MixedRadix](CriticalLayers/MixedRadix.lean) | 混合进位与编号范围占满 | [`Profile.mix_lt`](CriticalLayers/MixedRadix.lean#L20) · [`Profile.unmix_mix`](CriticalLayers/MixedRadix.lean#L31) · [`Profile.fills_alphabet`](CriticalLayers/MixedRadix.lean#L46) |
| [AdaptiveCode](CriticalLayers/AdaptiveCode.lean) | 按高度表的实际编号和顺序反编号 | [`Profile.rank`](CriticalLayers/AdaptiveCode.lean#L24) · [`Profile.readWords_eq`](CriticalLayers/AdaptiveCode.lean#L47) · [`Profile.unrank`](CriticalLayers/AdaptiveCode.lean#L76) · [`Profile.round_trip`](CriticalLayers/AdaptiveCode.lean#L104) |
| [AdaptiveCorrect](CriticalLayers/AdaptiveCorrect.lean) | 每个合法编号都有效，两个方向往返 | [`Profile.full_range`](CriticalLayers/AdaptiveCorrect.lean#L23) · [`Profile.local_codec`](CriticalLayers/AdaptiveCorrect.lean#L60) · [`Profile.local_inverse`](CriticalLayers/AdaptiveCorrect.lean#L85) · [`Profile.local_program`](CriticalLayers/AdaptiveCorrect.lean#L98) |
| [AdaptiveTheorem](CriticalLayers/AdaptiveTheorem.lean) | 可执行最小位数、统一几何族及读取定理 | [`Profile.complete_family`](CriticalLayers/AdaptiveTheorem.lean#L15) · [`Profile.adaptive`](CriticalLayers/AdaptiveTheorem.lean#L43) |

## 指定高度表　同一无标号过滤族与实际分量数

| 模块 | 用途 | 重点声明 |
|---|---|---|
| [GridCounts](CriticalLayers/GridCounts.lean) | 任意实墙网格的每层确有有限分量数 | [`finite_tests`](CriticalLayers/GridCounts.lean#L10) · [`cell_samples`](CriticalLayers/GridCounts.lean#L42) · [`grid_count`](CriticalLayers/GridCounts.lean#L58) · [`track_count`](CriticalLayers/GridCounts.lean#L72) |
| [OrthantAxes](CriticalLayers/OrthantAxes.lean) | 坐标拼接、符号翻转及最大范数等距 | [`Profile.Orthant.open_iff`](CriticalLayers/OrthantAxes.lean#L53) · [`Profile.Orthant.cube_iff`](CriticalLayers/OrthantAxes.lean#L44) · [`Profile.Orthant.reflection`](CriticalLayers/OrthantAxes.lean#L78) |
| [OrthantGrid](CriticalLayers/OrthantGrid.lean) | 格点符号区域及同场等距性 | [`Profile.Orthant.region`](CriticalLayers/OrthantGrid.lean#L20) · [`Profile.Orthant.congruent`](CriticalLayers/OrthantGrid.lean#L41) · [`Profile.Orthant.on_grid`](CriticalLayers/OrthantGrid.lean#L48) · [`Profile.Orthant.common_interior`](CriticalLayers/OrthantGrid.lean#L100) |
| [OrthantPaths](CriticalLayers/OrthantPaths.lean) | 固定全正区域，投影排除绕路 | [`Profile.Orthant.lift_margin`](CriticalLayers/OrthantPaths.lean#L45) · [`Profile.Orthant.lower_margin`](CriticalLayers/OrthantPaths.lean#L54) · [`Profile.Orthant.lift_arc`](CriticalLayers/OrthantPaths.lean#L63) · [`Profile.Orthant.lower_arc`](CriticalLayers/OrthantPaths.lean#L78) |
| [OrthantTower](CriticalLayers/OrthantTower.lean) | 同一个映射同时保持三轨，实际计数共同 | [`Profile.Orthant.Twin`](CriticalLayers/OrthantTower.lean#L17) · [`Profile.Orthant.tower`](CriticalLayers/OrthantTower.lean#L24) · [`Profile.Orthant.represents`](CriticalLayers/OrthantTower.lean#L53) |
| [OrthantAddress](CriticalLayers/OrthantAddress.lean) | 有限二进制地址的精确覆盖条件 | [`Profile.Orthant.table_valid`](CriticalLayers/OrthantAddress.lean#L44) · [`Profile.Orthant.retrieve`](CriticalLayers/OrthantAddress.lean#L51) · [`Profile.Orthant.cover_iff`](CriticalLayers/OrthantAddress.lean#L58) |
| [HeightTower](CriticalLayers/HeightTower.lean) | 指定高度表，连全部无标号几何也固定 | [`Profile.symmetric_sharp`](CriticalLayers/HeightTower.lean#L11) · [`Profile.numerical_tower`](CriticalLayers/HeightTower.lean#L46) |

## 独立复核

* [`Readback.rn`](Review.lean#L89)　有限秩与中点归属
* [`Readback.passes`](Review.lean#L98)　锚值、第二次舍入和输出秩闭区间
* [`Readback.path`](Review.lean#L30)　参数区间上的连续曲线
* [`Readback.direction_A`](Review.lean#L53)　按立方体展开的 A
* [`Readback.direction_B`](Review.lean#L122)　按绝对输入与原始门展开的 B
* [`Readback.forced`](Review.lean#L158)　展开的碰撞必要性
* [`Readback.ordinary`](Review.lean#L170)　无碰撞处两针判定
* [`Readback.readable`](Review.lean#L180)　全半径消息量词
* [`Readback.simultaneous`](Review.lean#L187)　消息个数充要条件
* [`Readback.two_events`](Review.lean#L193)　固定绝对坐标、划分及每针对角标记
* [`Readback.numeric`](Review.lean#L228)　纯有理高度表读取接口
* [`Readback.minimum_widths`](Review.lean#L245)　最坏情况下的最小定长位数
* [`Readback.realization`](Review.lean#L256)　指定高度下的几何实现与比较判据
* [`Readback.needed`](Review.lean#L273)　同一族的精确局部位数
* [`Readback.local_round_trip`](Review.lean#L291)　局部编号往返的原始类型
* [`Readback.synchronized`](Review.lean#L305)　同一个等距对合、共同分量数、位数下界

[196 项完整声明打印](records/review.log) · [机读核验结果](records/results.json)

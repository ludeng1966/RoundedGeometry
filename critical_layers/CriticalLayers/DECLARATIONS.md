# 全部手写声明

表中每一项都已用 Lean 编译环境中的定义模块、源码行号和全名交叉匹配。P 代表 `propext`，C 代表 `Classical.choice`，Q 代表 `Quot.sound`，短横线表示无公理依赖。自动生成的投影、等式定理、构造器等另见[完整公理打印](records/audit.log)。含内部辅助项的全量枚举见[环境清单](records/inventory.log)。

[返回定理索引](THEOREMS.md) · [复核文件](Review.lean) · [验证记录](VERIFICATION.md)

## A　无碰撞区间与分量

### TargetMotion　按源编码证明目标仿射与端点复合

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/TargetMotion.lean#L13) | theorem | `CriticalLayers.key_affine` | PCQ |
| [18](CriticalLayers/TargetMotion.lean#L18) | theorem | `CriticalLayers.motion_target_affine` | PCQ |
| [23](CriticalLayers/TargetMotion.lean#L23) | theorem | `CriticalLayers.motion_extrapolate` | PCQ |
| [30](CriticalLayers/TargetMotion.lean#L30) | theorem | `CriticalLayers.key_control` | PCQ |
| [53](CriticalLayers/TargetMotion.lean#L53) | theorem | `CriticalLayers.motion_target_bound` | PCQ |
| [59](CriticalLayers/TargetMotion.lean#L59) | theorem | `CriticalLayers.motion_bound` | PCQ |
| [64](CriticalLayers/TargetMotion.lean#L64) | theorem | `CriticalLayers.motion_to_endpoint_comp` | PCQ |

### ClearanceField　距离函数存在、严格和弱水平集、连续性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/ClearanceField.lean#L14) | def | `CriticalLayers.FieldOf` | — |
| [16](CriticalLayers/ClearanceField.lean#L16) | theorem | `CriticalLayers.field_exists` | PCQ |
| [21](CriticalLayers/ClearanceField.lean#L21) | theorem | `CriticalLayers.FieldOf.unique` | PCQ |
| [24](CriticalLayers/ClearanceField.lean#L24) | theorem | `CriticalLayers.FieldOf.strict_iff` | PCQ |
| [28](CriticalLayers/ClearanceField.lean#L28) | theorem | `CriticalLayers.FieldOf.limit_iff` | — |
| [31](CriticalLayers/ClearanceField.lean#L31) | theorem | `CriticalLayers.FieldOf.closed_bound` | PCQ |
| [34](CriticalLayers/ClearanceField.lean#L34) | theorem | `CriticalLayers.FieldOf.closed_of_lt` | PCQ |
| [37](CriticalLayers/ClearanceField.lean#L37) | theorem | `CriticalLayers.small` | PCQ |
| [42](CriticalLayers/ClearanceField.lean#L42) | theorem | `CriticalLayers.shrink_ball` | PCQ |
| [50](CriticalLayers/ClearanceField.lean#L50) | theorem | `CriticalLayers.FieldOf.lip` | PCQ |
| [53](CriticalLayers/ClearanceField.lean#L53) | theorem | `CriticalLayers.FieldOf.field_continuous` | PCQ |
| [59](CriticalLayers/ClearanceField.lean#L59) | theorem | `CriticalLayers.align_inside` | PCQ |

### RelativeMotion　相对联合连续与路径像

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/RelativeMotion.lean#L14) | def | `CriticalLayers.ContinuousOnD` | — |
| [17](CriticalLayers/RelativeMotion.lean#L17) | def | `CriticalLayers.JointOn` | — |
| [24](CriticalLayers/RelativeMotion.lean#L24) | theorem | `CriticalLayers.JointOn.slice` | PCQ |
| [31](CriticalLayers/RelativeMotion.lean#L31) | theorem | `CriticalLayers.JointOn.restrict` | — |
| [38](CriticalLayers/RelativeMotion.lean#L38) | theorem | `CriticalLayers.arc_image_on` | — |
| [47](CriticalLayers/RelativeMotion.lean#L47) | theorem | `CriticalLayers.JointOn.arc` | PCQ |
| [66](CriticalLayers/RelativeMotion.lean#L66) | theorem | `CriticalLayers.motion_endpoint_joint` | PCQ |

### ClearanceFlow　固定、相容、直线轨迹及精确速度

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/ClearanceFlow.lean#L14) | def | `CriticalLayers.raised` | PCQ |
| [16](CriticalLayers/ClearanceFlow.lean#L16) | def | `CriticalLayers.push` | PCQ |
| [19](CriticalLayers/ClearanceFlow.lean#L19) | theorem | `CriticalLayers.raised_spec` | PCQ |
| [22](CriticalLayers/ClearanceFlow.lean#L22) | theorem | `CriticalLayers.push_fixed` | PCQ |
| [25](CriticalLayers/ClearanceFlow.lean#L25) | theorem | `CriticalLayers.push_move` | PCQ |
| [28](CriticalLayers/ClearanceFlow.lean#L28) | theorem | `CriticalLayers.push_displacement` | PCQ |
| [32](CriticalLayers/ClearanceFlow.lean#L32) | theorem | `CriticalLayers.push_joint` | PCQ |
| [56](CriticalLayers/ClearanceFlow.lean#L56) | theorem | `CriticalLayers.motion_height` | PCQ |
| [78](CriticalLayers/ClearanceFlow.lean#L78) | theorem | `CriticalLayers.push_height` | PCQ |
| [88](CriticalLayers/ClearanceFlow.lean#L88) | theorem | `CriticalLayers.push_distance` | PCQ |
| [100](CriticalLayers/ClearanceFlow.lean#L100) | theorem | `CriticalLayers.push_comp` | PCQ |
| [122](CriticalLayers/ClearanceFlow.lean#L122) | theorem | `CriticalLayers.push_line` | PCQ |

### Recovery　最近点、满像、Minkowski 恢复与闭包

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/Recovery.lean#L13) | def | `CriticalLayers.Nearest` | — |
| [17](CriticalLayers/Recovery.lean#L17) | theorem | `CriticalLayers.nearest_core` | PCQ |
| [31](CriticalLayers/Recovery.lean#L31) | theorem | `CriticalLayers.push_range` | PCQ |
| [42](CriticalLayers/Recovery.lean#L42) | theorem | `CriticalLayers.recover_closed` | PCQ |
| [57](CriticalLayers/Recovery.lean#L57) | theorem | `CriticalLayers.recover_open` | PCQ |
| [72](CriticalLayers/Recovery.lean#L72) | theorem | `CriticalLayers.closure_iff` | PCQ |
| [80](CriticalLayers/Recovery.lean#L80) | theorem | `CriticalLayers.closure_between` | PCQ |
| [106](CriticalLayers/Recovery.lean#L106) | theorem | `CriticalLayers.closure_levels` | PCQ |

### GapRetraction　统一强形变与两个同伦复合

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/GapRetraction.lean#L15) | structure | `CriticalLayers.Strong` | — |
| [26](CriticalLayers/GapRetraction.lean#L26) | structure | `CriticalLayers.InclusionEquiv` | — |
| [37](CriticalLayers/GapRetraction.lean#L37) | theorem | `CriticalLayers.Strong.equivalence` | PCQ |
| [43](CriticalLayers/GapRetraction.lean#L43) | theorem | `CriticalLayers.Strong.self_inclusion` | PCQ |
| [50](CriticalLayers/GapRetraction.lean#L50) | theorem | `CriticalLayers.component_image_on` | PCQ |
| [66](CriticalLayers/GapRetraction.lean#L66) | theorem | `CriticalLayers.InclusionEquiv.preserves` | PCQ |
| [84](CriticalLayers/GapRetraction.lean#L84) | structure | `CriticalLayers.Layer` | — |
| [89](CriticalLayers/GapRetraction.lean#L89) | theorem | `CriticalLayers.Layer.strict` | PCQ |
| [96](CriticalLayers/GapRetraction.lean#L96) | theorem | `CriticalLayers.Layer.closed` | PCQ |
| [104](CriticalLayers/GapRetraction.lean#L104) | theorem | `CriticalLayers.Layer.limit` | PCQ |
| [111](CriticalLayers/GapRetraction.lean#L111) | theorem | `CriticalLayers.common_strong_retract` | PCQ |
| [130](CriticalLayers/GapRetraction.lean#L130) | theorem | `CriticalLayers.empty_core` | PCQ |

### OneSided　不借助定量流的左右端证明

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/OneSided.lean#L14) | theorem | `CriticalLayers.closed_into_limit` | PCQ |
| [17](CriticalLayers/OneSided.lean#L17) | theorem | `CriticalLayers.strict_into_closed` | PCQ |
| [20](CriticalLayers/OneSided.lean#L20) | theorem | `CriticalLayers.from_higher` | PCQ |
| [25](CriticalLayers/OneSided.lean#L25) | theorem | `CriticalLayers.lower_margin` | PCQ |
| [30](CriticalLayers/OneSided.lean#L30) | theorem | `CriticalLayers.survivor` | PCQ |
| [62](CriticalLayers/OneSided.lean#L62) | theorem | `CriticalLayers.left_preserves` | PCQ |
| [82](CriticalLayers/OneSided.lean#L82) | theorem | `CriticalLayers.right_preserves` | PCQ |
| [102](CriticalLayers/OneSided.lean#L102) | theorem | `CriticalLayers.gap_preserves` | PCQ |
| [108](CriticalLayers/OneSided.lean#L108) | theorem | `CriticalLayers.critical_diagram` | PCQ |
| [118](CriticalLayers/OneSided.lean#L118) | theorem | `CriticalLayers.nearby_right` | PCQ |
| [125](CriticalLayers/OneSided.lean#L125) | theorem | `CriticalLayers.nearby_both` | PCQ |

### Independent　独立消去分量双射的共同源或目标

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/Independent.lean#L14) | theorem | `CriticalLayers.shrink_gap` | PCQ |
| [20](CriticalLayers/Independent.lean#L20) | theorem | `CriticalLayers.enlarge_component` | PCQ |
| [25](CriticalLayers/Independent.lean#L25) | theorem | `CriticalLayers.flip_component` | PCQ |
| [29](CriticalLayers/Independent.lean#L29) | theorem | `CriticalLayers.common_source` | PCQ |
| [36](CriticalLayers/Independent.lean#L36) | theorem | `CriticalLayers.common_target` | PCQ |
| [49](CriticalLayers/Independent.lean#L49) | theorem | `CriticalLayers.independent_chain` | PCQ |

### GapTheorem　A 的总入口及两侧同伦等价

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/GapTheorem.lean#L15) | structure | `CriticalLayers.FlowSpec` | PCQ |
| [40](CriticalLayers/GapTheorem.lean#L40) | theorem | `CriticalLayers.quantitative_gap` | PCQ |
| [52](CriticalLayers/GapTheorem.lean#L52) | theorem | `CriticalLayers.FlowSpec.chain` | PCQ |
| [65](CriticalLayers/GapTheorem.lean#L65) | theorem | `CriticalLayers.component_chain` | PCQ |
| [75](CriticalLayers/GapTheorem.lean#L75) | theorem | `CriticalLayers.critical_equivalences` | PCQ |

### LevelBridge　极限代表表与端点求解器报告

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/LevelBridge.lean#L17) | theorem | `CriticalLayers.core_reps_for_gap` | PCQ |
| [35](CriticalLayers/LevelBridge.lean#L35) | theorem | `CriticalLayers.endpoint_from_labels` | PCQ |
| [67](CriticalLayers/LevelBridge.lean#L67) | theorem | `CriticalLayers.labels_report` | PCQ |

### PinExit　一维针退出与距离场相同的开闭谱

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/PinExit.lean#L17) | def | `CriticalLayers.Line.at1` | — |
| [20](CriticalLayers/PinExit.lean#L20) | theorem | `CriticalLayers.Line.axis` | PCQ |
| [26](CriticalLayers/PinExit.lean#L26) | def | `CriticalLayers.Line.Exit.walls` | — |
| [27](CriticalLayers/PinExit.lean#L27) | def | `CriticalLayers.Line.Exit.both` | P |
| [28](CriticalLayers/PinExit.lean#L28) | def | `CriticalLayers.Line.Exit.right` | P |
| [30](CriticalLayers/PinExit.lean#L30) | theorem | `CriticalLayers.Line.Exit.grid` | PCQ |
| [36](CriticalLayers/PinExit.lean#L36) | theorem | `CriticalLayers.Line.Exit.interval` | PCQ |
| [43](CriticalLayers/PinExit.lean#L43) | theorem | `CriticalLayers.Line.Exit.box` | PCQ |
| [49](CriticalLayers/PinExit.lean#L49) | theorem | `CriticalLayers.Line.Exit.shared` | PCQ |
| [64](CriticalLayers/PinExit.lean#L64) | theorem | `CriticalLayers.Line.Exit.eroded` | PCQ |
| [78](CriticalLayers/PinExit.lean#L78) | theorem | `CriticalLayers.Line.Exit.one_component` | PCQ |
| [91](CriticalLayers/PinExit.lean#L91) | theorem | `CriticalLayers.Line.Exit.counterexample` | PCQ |

### Nonextension　断点处任何最近选择均无双侧极限

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Nonextension.lean#L16) | def | `CriticalLayers.Line.Puncture.cut` | — |
| [17](CriticalLayers/Nonextension.lean#L17) | def | `CriticalLayers.Line.Puncture.set` | P |
| [20](CriticalLayers/Nonextension.lean#L20) | theorem | `CriticalLayers.Line.Puncture.grid` | PCQ |
| [28](CriticalLayers/Nonextension.lean#L28) | theorem | `CriticalLayers.Line.Puncture.interval` | PCQ |
| [35](CriticalLayers/Nonextension.lean#L35) | theorem | `CriticalLayers.Line.Puncture.box` | PCQ |
| [41](CriticalLayers/Nonextension.lean#L41) | theorem | `CriticalLayers.Line.Puncture.core` | PCQ |
| [69](CriticalLayers/Nonextension.lean#L69) | theorem | `CriticalLayers.Line.Puncture.empty` | PCQ |
| [74](CriticalLayers/Nonextension.lean#L74) | theorem | `CriticalLayers.Line.Puncture.both_sides` | PCQ |
| [79](CriticalLayers/Nonextension.lean#L79) | theorem | `CriticalLayers.Line.Puncture.separated` | PCQ |
| [98](CriticalLayers/Nonextension.lean#L98) | theorem | `CriticalLayers.Line.Puncture.no_limit` | PCQ |
| [114](CriticalLayers/Nonextension.lean#L114) | theorem | `CriticalLayers.Line.Puncture.no_extension` | PCQ |

## A 与 B　端点定位和裁剪

### Interiors　等距离场、等内部和危险集闭包

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/Interiors.lean#L12) | theorem | `CriticalLayers.interior_in` | PCQ |
| [14](CriticalLayers/Interiors.lean#L14) | theorem | `CriticalLayers.interior_of_eq` | PCQ |
| [19](CriticalLayers/Interiors.lean#L19) | theorem | `CriticalLayers.same_interior` | PCQ |
| [23](CriticalLayers/Interiors.lean#L23) | theorem | `CriticalLayers.limit_of_interior` | PCQ |
| [33](CriticalLayers/Interiors.lean#L33) | theorem | `CriticalLayers.interiors_from_field` | PCQ |
| [38](CriticalLayers/Interiors.lean#L38) | theorem | `CriticalLayers.transfer_field` | PCQ |
| [45](CriticalLayers/Interiors.lean#L45) | theorem | `CriticalLayers.distance_iff_interior` | PCQ |
| [54](CriticalLayers/Interiors.lean#L54) | theorem | `CriticalLayers.bad_closure_iff` | PCQ |
| [65](CriticalLayers/Interiors.lean#L65) | theorem | `CriticalLayers.same_bad_closure` | PCQ |

### ClippedCells　单点裁剪层的充要刻画与盒面接触

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/ClippedCells.lean#L17) | structure | `CriticalLayers.Clipping.Common` | — |
| [22](CriticalLayers/ClippedCells.lean#L22) | def | `CriticalLayers.Clipping.Slot` | — |
| [26](CriticalLayers/ClippedCells.lean#L26) | def | `CriticalLayers.Clipping.Cell` | — |
| [28](CriticalLayers/ClippedCells.lean#L28) | def | `CriticalLayers.Clipping.Thin` | — |
| [31](CriticalLayers/ClippedCells.lean#L31) | def | `CriticalLayers.Clipping.Face` | — |
| [35](CriticalLayers/ClippedCells.lean#L35) | def | `CriticalLayers.Clipping.Diff` | — |
| [37](CriticalLayers/ClippedCells.lean#L37) | theorem | `CriticalLayers.Clipping.Common.symm` | — |
| [41](CriticalLayers/ClippedCells.lean#L41) | theorem | `CriticalLayers.Clipping.Common.slot` | — |
| [45](CriticalLayers/ClippedCells.lean#L45) | theorem | `CriticalLayers.Clipping.Common.cell` | — |
| [49](CriticalLayers/ClippedCells.lean#L49) | theorem | `CriticalLayers.Clipping.Common.thin` | PQ |
| [53](CriticalLayers/ClippedCells.lean#L53) | theorem | `CriticalLayers.Clipping.region_cell` | — |
| [61](CriticalLayers/ClippedCells.lean#L61) | theorem | `CriticalLayers.Clipping.Cell.test` | PCQ |
| [70](CriticalLayers/ClippedCells.lean#L70) | theorem | `CriticalLayers.Clipping.slot_singleton` | PCQ |
| [91](CriticalLayers/ClippedCells.lean#L91) | theorem | `CriticalLayers.Clipping.thin_face` | PCQ |
| [95](CriticalLayers/ClippedCells.lean#L95) | theorem | `CriticalLayers.Clipping.interior_avoids_face` | PCQ |
| [102](CriticalLayers/ClippedCells.lean#L102) | theorem | `CriticalLayers.Clipping.slot_middle` | PCQ |
| [113](CriticalLayers/ClippedCells.lean#L113) | theorem | `CriticalLayers.Clipping.wide_cell` | PCQ |
| [131](CriticalLayers/ClippedCells.lean#L131) | theorem | `CriticalLayers.Clipping.must_be_thin` | PCQ |
| [142](CriticalLayers/ClippedCells.lean#L142) | theorem | `CriticalLayers.Clipping.interior_iff_thin_cells` | PCQ |
| [158](CriticalLayers/ClippedCells.lean#L158) | theorem | `CriticalLayers.Clipping.distance_iff_thin_cells` | PCQ |
| [163](CriticalLayers/ClippedCells.lean#L163) | theorem | `CriticalLayers.Clipping.no_clipping_loss` | PCQ |
| [172](CriticalLayers/ClippedCells.lean#L172) | theorem | `CriticalLayers.Clipping.different_cube_touches_face` | PCQ |

### EndpointLoss　分歧半径唯一与任意实现的碰撞必要性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/EndpointLoss.lean#L16) | def | `CriticalLayers.Collision` | — |
| [19](CriticalLayers/EndpointLoss.lean#L19) | theorem | `CriticalLayers.gap_or_collision` | PCQ |
| [32](CriticalLayers/EndpointLoss.lean#L32) | theorem | `CriticalLayers.shift_path` | PCQ |
| [38](CriticalLayers/EndpointLoss.lean#L38) | theorem | `CriticalLayers.endpoint_loss` | PCQ |
| [52](CriticalLayers/EndpointLoss.lean#L52) | theorem | `CriticalLayers.shared_threshold` | PCQ |
| [64](CriticalLayers/EndpointLoss.lean#L64) | theorem | `CriticalLayers.loss_location` | PCQ |

### MandatoryContact　每条成功路径上的真实接触

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/MandatoryContact.lean#L17) | def | `CriticalLayers.Contact` | PCQ |
| [21](CriticalLayers/MandatoryContact.lean#L21) | theorem | `CriticalLayers.loss_cube` | PCQ |
| [37](CriticalLayers/MandatoryContact.lean#L37) | theorem | `CriticalLayers.cannot_avoid` | PCQ |
| [52](CriticalLayers/MandatoryContact.lean#L52) | theorem | `CriticalLayers.Station.Realization.forced_event` | PCQ |
| [66](CriticalLayers/MandatoryContact.lean#L66) | theorem | `CriticalLayers.Station.Realization.unavoidable` | PCQ |

### RegularDecoder　无碰撞处的两针解码与同场必然碰撞

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/RegularDecoder.lean#L16) | theorem | `CriticalLayers.Strong.arc_iff` | PCQ |
| [26](CriticalLayers/RegularDecoder.lean#L26) | theorem | `CriticalLayers.shared_model` | PCQ |
| [31](CriticalLayers/RegularDecoder.lean#L31) | theorem | `CriticalLayers.membership_decoder` | PCQ |
| [51](CriticalLayers/RegularDecoder.lean#L51) | theorem | `CriticalLayers.regular_decoder` | PCQ |
| [58](CriticalLayers/RegularDecoder.lean#L58) | theorem | `CriticalLayers.collision_of_shared_pins` | PCQ |
| [67](CriticalLayers/RegularDecoder.lean#L67) | theorem | `CriticalLayers.pin_table_decoder` | PCQ |

## B　舍入、字表与站点

### Binary32Ranks　相邻墙、锚秩、所有物理端点及有限性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Binary32Ranks.lean#L16) | abbrev | `CriticalLayers.Station.R32` | — |
| [17](CriticalLayers/Binary32Ranks.lean#L17) | abbrev | `CriticalLayers.Station.centre32` | — |
| [19](CriticalLayers/Binary32Ranks.lean#L19) | abbrev | `CriticalLayers.Station.anchorRank` | — |
| [20](CriticalLayers/Binary32Ranks.lean#L20) | abbrev | `CriticalLayers.Station.Sum32` | — |
| [23](CriticalLayers/Binary32Ranks.lean#L23) | structure | `CriticalLayers.Station.Band` | — |
| [28](CriticalLayers/Binary32Ranks.lean#L28) | def | `CriticalLayers.Station.Band.Has` | — |
| [29](CriticalLayers/Binary32Ranks.lean#L29) | def | `CriticalLayers.Station.Band.Good` | — |
| [30](CriticalLayers/Binary32Ranks.lean#L30) | def | `CriticalLayers.Station.Band.Physical` | PCQ |
| [33](CriticalLayers/Binary32Ranks.lean#L33) | def | `CriticalLayers.Station.low` | — |
| [34](CriticalLayers/Binary32Ranks.lean#L34) | def | `CriticalLayers.Station.high` | — |
| [35](CriticalLayers/Binary32Ranks.lean#L35) | def | `CriticalLayers.Station.freeX` | — |
| [36](CriticalLayers/Binary32Ranks.lean#L36) | def | `CriticalLayers.Station.freeY` | — |
| [37](CriticalLayers/Binary32Ranks.lean#L37) | def | `CriticalLayers.Station.plusY` | — |
| [38](CriticalLayers/Binary32Ranks.lean#L38) | def | `CriticalLayers.Station.minusY` | — |
| [39](CriticalLayers/Binary32Ranks.lean#L39) | def | `CriticalLayers.Station.evenW` | — |
| [40](CriticalLayers/Binary32Ranks.lean#L40) | def | `CriticalLayers.Station.oddW` | — |
| [42](CriticalLayers/Binary32Ranks.lean#L42) | theorem | `CriticalLayers.Station.physical_guards` | PCQ |
| [50](CriticalLayers/Binary32Ranks.lean#L50) | def | `CriticalLayers.Station.CutCert` | PCQ |
| [53](CriticalLayers/Binary32Ranks.lean#L53) | def | `CriticalLayers.Station.AddCert` | PCQ |
| [57](CriticalLayers/Binary32Ranks.lean#L57) | theorem | `CriticalLayers.Station.of_cuts` | PCQ |
| [65](CriticalLayers/Binary32Ranks.lean#L65) | theorem | `CriticalLayers.Station.of_sum` | PCQ |
| [71](CriticalLayers/Binary32Ranks.lean#L71) | theorem | `CriticalLayers.Station.round_unique` | PCQ |
| [74](CriticalLayers/Binary32Ranks.lean#L74) | theorem | `CriticalLayers.Station.anchor_value` | PCQ |
| [76](CriticalLayers/Binary32Ranks.lean#L76) | theorem | `CriticalLayers.Station.anchor_rounds` | PCQ |
| [81](CriticalLayers/Binary32Ranks.lean#L81) | theorem | `CriticalLayers.Station.y_low_tie` | PCQ |

### Binary32Gates　任意实输入的两次舍入与原像

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/Binary32Gates.lean#L15) | def | `CriticalLayers.Station.XResult` | — |
| [19](CriticalLayers/Binary32Gates.lean#L19) | def | `CriticalLayers.Station.YResult` | — |
| [22](CriticalLayers/Binary32Gates.lean#L22) | theorem | `CriticalLayers.Station.horizontal` | PCQ |
| [75](CriticalLayers/Binary32Gates.lean#L75) | def | `CriticalLayers.Station.openRoof` | — |
| [77](CriticalLayers/Binary32Gates.lean#L77) | theorem | `CriticalLayers.Station.roof_rank` | PCQ |
| [81](CriticalLayers/Binary32Gates.lean#L81) | theorem | `CriticalLayers.Station.vertical_full` | PCQ |
| [109](CriticalLayers/Binary32Gates.lean#L109) | theorem | `CriticalLayers.Station.vertical` | PCQ |

### StationAxes　无重复枚举和双向坐标编解码

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/StationAxes.lean#L14) | structure | `CriticalLayers.Station.Deck` | — |
| [20](CriticalLayers/StationAxes.lean#L20) | def | `CriticalLayers.Station.Deck.fin` | PQ |
| [23](CriticalLayers/StationAxes.lean#L23) | theorem | `CriticalLayers.Station.nodup_image` | PQ |
| [27](CriticalLayers/StationAxes.lean#L27) | def | `CriticalLayers.Station.Deck.sum` | PCQ |
| [36](CriticalLayers/StationAxes.lean#L36) | def | `CriticalLayers.Station.pairs` | — |
| [38](CriticalLayers/StationAxes.lean#L38) | theorem | `CriticalLayers.Station.mem_pairs` | PQ |
| [41](CriticalLayers/StationAxes.lean#L41) | theorem | `CriticalLayers.Station.pairs_length` | P |
| [49](CriticalLayers/StationAxes.lean#L49) | theorem | `CriticalLayers.Station.pairs_once` | PCQ |
| [58](CriticalLayers/StationAxes.lean#L58) | def | `CriticalLayers.Station.Deck.prod` | PCQ |
| [64](CriticalLayers/StationAxes.lean#L64) | def | `CriticalLayers.Station.Deck.decode` | — |
| [66](CriticalLayers/StationAxes.lean#L66) | def | `CriticalLayers.Station.Deck.encode` | PCQ |
| [69](CriticalLayers/StationAxes.lean#L69) | theorem | `CriticalLayers.Station.Deck.decode_encode` | PCQ |
| [72](CriticalLayers/StationAxes.lean#L72) | theorem | `CriticalLayers.Station.Deck.encode_decode` | PCQ |
| [75](CriticalLayers/StationAxes.lean#L75) | theorem | `CriticalLayers.Station.Deck.inj` | PCQ |
| [78](CriticalLayers/StationAxes.lean#L78) | structure | `CriticalLayers.Station.Layout` | — |
| [84](CriticalLayers/StationAxes.lean#L84) | def | `CriticalLayers.Station.Layout.axes` | PCQ |
| [85](CriticalLayers/StationAxes.lean#L85) | def | `CriticalLayers.Station.Layout.pack` | PCQ |
| [89](CriticalLayers/StationAxes.lean#L89) | def | `CriticalLayers.Station.Layout.X` | PCQ |
| [90](CriticalLayers/StationAxes.lean#L90) | def | `CriticalLayers.Station.Layout.Y` | PCQ |
| [93](CriticalLayers/StationAxes.lean#L93) | theorem | `CriticalLayers.Station.Layout.at_anchor` | PCQ |
| [95](CriticalLayers/StationAxes.lean#L95) | theorem | `CriticalLayers.Station.Layout.at_x` | PCQ |
| [97](CriticalLayers/StationAxes.lean#L97) | theorem | `CriticalLayers.Station.Layout.at_y` | PCQ |
| [100](CriticalLayers/StationAxes.lean#L100) | theorem | `CriticalLayers.Station.Layout.x_inj` | PCQ |
| [102](CriticalLayers/StationAxes.lean#L102) | theorem | `CriticalLayers.Station.Layout.y_inj` | PCQ |
| [104](CriticalLayers/StationAxes.lean#L104) | theorem | `CriticalLayers.Station.Layout.disjoint` | PCQ |
| [109](CriticalLayers/StationAxes.lean#L109) | theorem | `CriticalLayers.Station.Layout.split` | PCQ |
| [123](CriticalLayers/StationAxes.lean#L123) | theorem | `CriticalLayers.Station.Layout.coords` | PCQ |
| [131](CriticalLayers/StationAxes.lean#L131) | theorem | `CriticalLayers.Station.Layout.ext` | PCQ |

### Network　两种纵窗、有效边、局部安全集

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/Network.lean#L13) | structure | `CriticalLayers.Station.Net` | — |
| [25](CriticalLayers/Network.lean#L25) | def | `CriticalLayers.Station.Net.live` | — |
| [29](CriticalLayers/Network.lean#L29) | theorem | `CriticalLayers.Station.Net.live_rev` | — |
| [32](CriticalLayers/Network.lean#L32) | def | `CriticalLayers.Station.baseLo` | — |
| [33](CriticalLayers/Network.lean#L33) | def | `CriticalLayers.Station.baseHi` | — |
| [34](CriticalLayers/Network.lean#L34) | def | `CriticalLayers.Station.home` | — |
| [35](CriticalLayers/Network.lean#L35) | def | `CriticalLayers.Station.hub` | — |
| [36](CriticalLayers/Network.lean#L36) | def | `CriticalLayers.Station.rho` | — |
| [38](CriticalLayers/Network.lean#L38) | def | `CriticalLayers.Station.gateLo` | — |
| [39](CriticalLayers/Network.lean#L39) | def | `CriticalLayers.Station.gateHi` | — |
| [41](CriticalLayers/Network.lean#L41) | def | `CriticalLayers.Station.Window` | — |
| [45](CriticalLayers/Network.lean#L45) | def | `CriticalLayers.Station.active` | — |
| [49](CriticalLayers/Network.lean#L49) | def | `CriticalLayers.Station.Linked` | — |
| [51](CriticalLayers/Network.lean#L51) | def | `CriticalLayers.Station.InBox` | PCQ |
| [56](CriticalLayers/Network.lean#L56) | def | `CriticalLayers.Station.Room` | PCQ |
| [59](CriticalLayers/Network.lean#L59) | def | `CriticalLayers.Station.Lane` | PCQ |
| [63](CriticalLayers/Network.lean#L63) | def | `CriticalLayers.Station.Body` | PCQ |
| [66](CriticalLayers/Network.lean#L66) | def | `CriticalLayers.Station.Region` | PCQ |
| [69](CriticalLayers/Network.lean#L69) | def | `CriticalLayers.Station.pin` | PCQ |
| [72](CriticalLayers/Network.lean#L72) | def | `CriticalLayers.Station.node` | PCQ |
| [75](CriticalLayers/Network.lean#L75) | def | `CriticalLayers.Station.bend` | PCQ |
| [82](CriticalLayers/Network.lean#L82) | theorem | `CriticalLayers.Station.window_iff` | PCQ |
| [92](CriticalLayers/Network.lean#L92) | theorem | `CriticalLayers.Station.window_point` | PCQ |
| [96](CriticalLayers/Network.lean#L96) | theorem | `CriticalLayers.Station.window_limits` | PCQ |
| [99](CriticalLayers/Network.lean#L99) | theorem | `CriticalLayers.Station.window_bound` | PCQ |
| [105](CriticalLayers/Network.lean#L105) | theorem | `CriticalLayers.Station.hub_window` | PCQ |
| [111](CriticalLayers/Network.lean#L111) | theorem | `CriticalLayers.Station.window_between` | PCQ |

### Translation　绝对物理坐标、基准与探针精确嵌入

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/Translation.lean#L18) | theorem | `CriticalLayers.Station.castN67108896` | PCQ |
| [23](CriticalLayers/Translation.lean#L23) | theorem | `CriticalLayers.Station.cast50331648` | PCQ |
| [28](CriticalLayers/Translation.lean#L28) | theorem | `CriticalLayers.Station.cast33554429` | PCQ |
| [33](CriticalLayers/Translation.lean#L33) | theorem | `CriticalLayers.Station.cast50331668` | PCQ |
| [38](CriticalLayers/Translation.lean#L38) | theorem | `CriticalLayers.Station.castN3` | PCQ |
| [43](CriticalLayers/Translation.lean#L43) | theorem | `CriticalLayers.Station.cast3` | PCQ |
| [48](CriticalLayers/Translation.lean#L48) | theorem | `CriticalLayers.Station.castN8` | PCQ |
| [53](CriticalLayers/Translation.lean#L53) | theorem | `CriticalLayers.Station.cast8` | PCQ |
| [58](CriticalLayers/Translation.lean#L58) | theorem | `CriticalLayers.Station.cast12` | PCQ |
| [63](CriticalLayers/Translation.lean#L63) | theorem | `CriticalLayers.Station.cast24` | PCQ |
| [68](CriticalLayers/Translation.lean#L68) | theorem | `CriticalLayers.Station.cast16` | PCQ |
| [73](CriticalLayers/Translation.lean#L73) | theorem | `CriticalLayers.Station.cast6` | PCQ |
| [78](CriticalLayers/Translation.lean#L78) | theorem | `CriticalLayers.Station.cast5` | PCQ |
| [83](CriticalLayers/Translation.lean#L83) | theorem | `CriticalLayers.Station.cast2` | PCQ |
| [88](CriticalLayers/Translation.lean#L88) | theorem | `CriticalLayers.Station.cast_rho` | PCQ |
| [91](CriticalLayers/Translation.lean#L91) | def | `CriticalLayers.Station.originY` | — |
| [94](CriticalLayers/Translation.lean#L94) | def | `CriticalLayers.Station.origin` | PCQ |
| [97](CriticalLayers/Translation.lean#L97) | def | `CriticalLayers.Station.absolute` | PCQ |
| [100](CriticalLayers/Translation.lean#L100) | def | `CriticalLayers.Station.relative` | PCQ |
| [103](CriticalLayers/Translation.lean#L103) | def | `CriticalLayers.Station.lowerBox` | PCQ |
| [106](CriticalLayers/Translation.lean#L106) | def | `CriticalLayers.Station.upperBox` | PCQ |
| [109](CriticalLayers/Translation.lean#L109) | def | `CriticalLayers.Station.probe` | PCQ |
| [112](CriticalLayers/Translation.lean#L112) | theorem | `CriticalLayers.Station.rel_abs` | PCQ |
| [116](CriticalLayers/Translation.lean#L116) | theorem | `CriticalLayers.Station.abs_rel` | PCQ |
| [119](CriticalLayers/Translation.lean#L119) | theorem | `CriticalLayers.Station.lift_origin` | PCQ |
| [128](CriticalLayers/Translation.lean#L128) | theorem | `CriticalLayers.Station.lift_abs` | PCQ |
| [134](CriticalLayers/Translation.lean#L134) | theorem | `CriticalLayers.Station.lift_pin` | PCQ |
| [142](CriticalLayers/Translation.lean#L142) | theorem | `CriticalLayers.Station.embed_probe` | PCQ |
| [146](CriticalLayers/Translation.lean#L146) | theorem | `CriticalLayers.Station.clip_iff` | PCQ |

### GateReadout　求取真实输入与输出秩，以及门判定

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/GateReadout.lean#L16) | def | `CriticalLayers.Station.freePort` | — |
| [17](CriticalLayers/GateReadout.lean#L17) | def | `CriticalLayers.Station.testPort` | — |
| [20](CriticalLayers/GateReadout.lean#L20) | def | `CriticalLayers.Station.AuxRead` | — |
| [24](CriticalLayers/GateReadout.lean#L24) | theorem | `CriticalLayers.Station.port_read` | PCQ |
| [53](CriticalLayers/GateReadout.lean#L53) | structure | `CriticalLayers.Station.Readout` | PCQ |
| [61](CriticalLayers/GateReadout.lean#L61) | theorem | `CriticalLayers.Station.readout_exists` | PCQ |
| [86](CriticalLayers/GateReadout.lean#L86) | def | `CriticalLayers.Station.mkGate` | P |
| [89](CriticalLayers/GateReadout.lean#L89) | def | `CriticalLayers.Station.centres` | — |
| [92](CriticalLayers/GateReadout.lean#L92) | theorem | `CriticalLayers.Station.pass_iff` | PCQ |

### StationProgram　可执行字表与共享锚结构

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/StationProgram.lean#L15) | abbrev | `CriticalLayers.Station.Code` | — |
| [17](CriticalLayers/StationProgram.lean#L17) | def | `CriticalLayers.Station.choices` | — |
| [18](CriticalLayers/StationProgram.lean#L18) | def | `CriticalLayers.Station.codes` | — |
| [21](CriticalLayers/StationProgram.lean#L21) | def | `CriticalLayers.Station.xBand` | — |
| [23](CriticalLayers/StationProgram.lean#L23) | def | `CriticalLayers.Station.selector` | — |
| [26](CriticalLayers/StationProgram.lean#L26) | def | `CriticalLayers.Station.yBand` | — |
| [29](CriticalLayers/StationProgram.lean#L29) | def | `CriticalLayers.Station.bands` | PCQ |
| [32](CriticalLayers/StationProgram.lean#L32) | def | `CriticalLayers.Station.word` | PCQ |
| [35](CriticalLayers/StationProgram.lean#L35) | def | `CriticalLayers.Station.makeProgram` | PCQ |
| [39](CriticalLayers/StationProgram.lean#L39) | def | `CriticalLayers.Station.Star` | P |
| [45](CriticalLayers/StationProgram.lean#L45) | theorem | `CriticalLayers.Station.codes_iff` | PCQ |
| [51](CriticalLayers/StationProgram.lean#L51) | theorem | `CriticalLayers.Station.codes_once` | PCQ |
| [59](CriticalLayers/StationProgram.lean#L59) | theorem | `CriticalLayers.Station.word_count` | PCQ |
| [64](CriticalLayers/StationProgram.lean#L64) | theorem | `CriticalLayers.Station.good_band` | PCQ |
| [78](CriticalLayers/StationProgram.lean#L78) | theorem | `CriticalLayers.Station.star_shape` | PCQ |
| [87](CriticalLayers/StationProgram.lean#L87) | theorem | `CriticalLayers.Station.word_pass` | PCQ |

### ProgramRegion　原始程序与局部几何完全等价

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/ProgramRegion.lean#L17) | theorem | `CriticalLayers.Station.Readout.horizontal_iff` | PCQ |
| [39](CriticalLayers/ProgramRegion.lean#L39) | theorem | `CriticalLayers.Station.Readout.room_pass` | PCQ |
| [49](CriticalLayers/ProgramRegion.lean#L49) | theorem | `CriticalLayers.Station.Readout.port_iff` | PCQ |
| [80](CriticalLayers/ProgramRegion.lean#L80) | theorem | `CriticalLayers.Station.Readout.body_iff` | PCQ |
| [98](CriticalLayers/ProgramRegion.lean#L98) | theorem | `CriticalLayers.Station.region_iff` | PCQ |
| [111](CriticalLayers/ProgramRegion.lean#L111) | theorem | `CriticalLayers.Station.raw_region` | PCQ |

### StationErosion　逐点必要条件和充分性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/StationErosion.lean#L17) | theorem | `CriticalLayers.Station.Lane.flip` | PCQ |
| [22](CriticalLayers/StationErosion.lean#L22) | theorem | `CriticalLayers.Station.Lane.edge` | PCQ |
| [24](CriticalLayers/StationErosion.lean#L24) | theorem | `CriticalLayers.Station.forced_pair` | PCQ |
| [37](CriticalLayers/StationErosion.lean#L37) | theorem | `CriticalLayers.Station.in_box_iff` | PCQ |
| [49](CriticalLayers/StationErosion.lean#L49) | theorem | `CriticalLayers.Station.forced_high` | PCQ |
| [54](CriticalLayers/StationErosion.lean#L54) | def | `CriticalLayers.Station.corner` | PCQ |
| [57](CriticalLayers/StationErosion.lean#L57) | theorem | `CriticalLayers.Station.corner_near` | PCQ |
| [65](CriticalLayers/StationErosion.lean#L65) | theorem | `CriticalLayers.Station.forced_gate` | PCQ |
| [85](CriticalLayers/StationErosion.lean#L85) | theorem | `CriticalLayers.Station.at_most_one_other` | PCQ |
| [90](CriticalLayers/StationErosion.lean#L90) | theorem | `CriticalLayers.Station.erosion_iff` | PCQ |
| [112](CriticalLayers/StationErosion.lean#L112) | theorem | `CriticalLayers.Station.radius_cap` | PCQ |

### StationLegs　显式折线、房间和通道凸性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/StationLegs.lean#L15) | theorem | `CriticalLayers.Station.segment_affine` | PCQ |
| [23](CriticalLayers/StationLegs.lean#L23) | theorem | `CriticalLayers.Station.box_segment` | PCQ |
| [29](CriticalLayers/StationLegs.lean#L29) | theorem | `CriticalLayers.Station.room_segment` | PCQ |
| [34](CriticalLayers/StationLegs.lean#L34) | theorem | `CriticalLayers.Station.lane_segment` | PCQ |
| [40](CriticalLayers/StationLegs.lean#L40) | theorem | `CriticalLayers.Station.high_segment` | PCQ |
| [44](CriticalLayers/StationLegs.lean#L44) | def | `CriticalLayers.Station.RoomAt` | PCQ |
| [47](CriticalLayers/StationLegs.lean#L47) | def | `CriticalLayers.Station.LaneAt` | PCQ |
| [50](CriticalLayers/StationLegs.lean#L50) | theorem | `CriticalLayers.Station.room_leg` | PCQ |
| [58](CriticalLayers/StationLegs.lean#L58) | theorem | `CriticalLayers.Station.lane_leg` | PCQ |
| [66](CriticalLayers/StationLegs.lean#L66) | theorem | `CriticalLayers.Station.pin_room` | PCQ |
| [74](CriticalLayers/StationLegs.lean#L74) | theorem | `CriticalLayers.Station.pin_safe` | PCQ |
| [79](CriticalLayers/StationLegs.lean#L79) | theorem | `CriticalLayers.Station.node_room` | PCQ |
| [88](CriticalLayers/StationLegs.lean#L88) | theorem | `CriticalLayers.Station.node_lane` | PCQ |
| [95](CriticalLayers/StationLegs.lean#L95) | theorem | `CriticalLayers.Station.bend_lane` | PCQ |
| [108](CriticalLayers/StationLegs.lean#L108) | theorem | `CriticalLayers.Station.to_pin` | PCQ |
| [115](CriticalLayers/StationLegs.lean#L115) | theorem | `CriticalLayers.Station.active_rev` | — |
| [119](CriticalLayers/StationLegs.lean#L119) | theorem | `CriticalLayers.Station.edge_path` | PCQ |
| [129](CriticalLayers/StationLegs.lean#L129) | theorem | `CriticalLayers.Station.point_to_station` | PCQ |

### StationPaths　局部常值排除绕路及代表表

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/StationPaths.lean#L17) | theorem | `CriticalLayers.Station.pair_linked` | PCQ |
| [23](CriticalLayers/StationPaths.lean#L23) | theorem | `CriticalLayers.Station.colour_local` | PCQ |
| [32](CriticalLayers/StationPaths.lean#L32) | theorem | `CriticalLayers.Station.no_detour` | PCQ |
| [37](CriticalLayers/StationPaths.lean#L37) | theorem | `CriticalLayers.Station.linked_path` | PCQ |
| [45](CriticalLayers/StationPaths.lean#L45) | theorem | `CriticalLayers.Station.station_iff` | PCQ |
| [56](CriticalLayers/StationPaths.lean#L56) | theorem | `CriticalLayers.Station.station_arc` | PCQ |
| [63](CriticalLayers/StationPaths.lean#L63) | theorem | `CriticalLayers.Station.station_reps` | PCQ |
| [79](CriticalLayers/StationPaths.lean#L79) | theorem | `CriticalLayers.Station.station_count` | PCQ |
| [91](CriticalLayers/StationPaths.lean#L91) | theorem | `CriticalLayers.Station.above_cap` | PCQ |

### Isometry　等距保持三轨、路径、分量与距离

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/Isometry.lean#L15) | structure | `CriticalLayers.Isometry` | — |
| [22](CriticalLayers/Isometry.lean#L22) | theorem | `CriticalLayers.Isometry.symm` | P |
| [28](CriticalLayers/Isometry.lean#L28) | theorem | `CriticalLayers.Isometry.comp` | P |
| [34](CriticalLayers/Isometry.lean#L34) | theorem | `CriticalLayers.Isometry.continuous` | — |
| [37](CriticalLayers/Isometry.lean#L37) | structure | `CriticalLayers.Matches` | — |
| [42](CriticalLayers/Isometry.lean#L42) | theorem | `CriticalLayers.Matches.symm` | P |
| [46](CriticalLayers/Isometry.lean#L46) | theorem | `CriticalLayers.Matches.comp` | P |
| [51](CriticalLayers/Isometry.lean#L51) | theorem | `CriticalLayers.Matches.margin` | P |
| [61](CriticalLayers/Isometry.lean#L61) | theorem | `CriticalLayers.Matches.limit` | P |
| [71](CriticalLayers/Isometry.lean#L71) | theorem | `CriticalLayers.Matches.interior` | P |
| [75](CriticalLayers/Isometry.lean#L75) | theorem | `CriticalLayers.Matches.track` | PCQ |
| [86](CriticalLayers/Isometry.lean#L86) | theorem | `CriticalLayers.Matches.arc` | P |
| [93](CriticalLayers/Isometry.lean#L93) | theorem | `CriticalLayers.Matches.same` | PCQ |
| [106](CriticalLayers/Isometry.lean#L106) | theorem | `CriticalLayers.Matches.counts` | PCQ |
| [119](CriticalLayers/Isometry.lean#L119) | theorem | `CriticalLayers.Matches.clearance` | P |

### PhysicalStation　物理程序的侵蚀、路径和全部分量

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/PhysicalStation.lean#L18) | theorem | `CriticalLayers.Station.translation` | PCQ |
| [28](CriticalLayers/PhysicalStation.lean#L28) | theorem | `CriticalLayers.Station.physical` | PCQ |
| [32](CriticalLayers/PhysicalStation.lean#L32) | theorem | `CriticalLayers.Station.physical_erosion` | PCQ |
| [36](CriticalLayers/PhysicalStation.lean#L36) | theorem | `CriticalLayers.Station.physical_path` | PCQ |
| [43](CriticalLayers/PhysicalStation.lean#L43) | theorem | `CriticalLayers.Station.physical_safe` | PCQ |
| [48](CriticalLayers/PhysicalStation.lean#L48) | theorem | `CriticalLayers.Station.actual_count` | PCQ |
| [53](CriticalLayers/PhysicalStation.lean#L53) | theorem | `CriticalLayers.Station.program_grid` | PCQ |
| [58](CriticalLayers/PhysicalStation.lean#L58) | theorem | `CriticalLayers.Station.program_bound` | PCQ |
| [62](CriticalLayers/PhysicalStation.lean#L62) | theorem | `CriticalLayers.Station.program_test` | PCQ |

### CommonField　两种构造的共同内部和闭包

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/CommonField.lean#L17) | structure | `CriticalLayers.Station.Shared` | — |
| [23](CriticalLayers/CommonField.lean#L23) | theorem | `CriticalLayers.Station.Shared.symm` | — |
| [26](CriticalLayers/CommonField.lean#L26) | theorem | `CriticalLayers.Station.port_nudge` | PCQ |
| [36](CriticalLayers/CommonField.lean#L36) | theorem | `CriticalLayers.Station.strict_port` | PCQ |
| [51](CriticalLayers/CommonField.lean#L51) | theorem | `CriticalLayers.Station.Shared.move_interior` | PCQ |
| [66](CriticalLayers/CommonField.lean#L66) | theorem | `CriticalLayers.Station.Shared.interior` | PCQ |
| [70](CriticalLayers/CommonField.lean#L70) | theorem | `CriticalLayers.Station.Shared.common_field` | PCQ |
| [74](CriticalLayers/CommonField.lean#L74) | theorem | `CriticalLayers.Station.Shared.hazard_closure` | PCQ |
| [80](CriticalLayers/CommonField.lean#L80) | theorem | `CriticalLayers.Station.Shared.floor_absolute` | PCQ |
| [87](CriticalLayers/CommonField.lean#L87) | theorem | `CriticalLayers.Station.Shared.floor_interior` | PCQ |
| [98](CriticalLayers/CommonField.lean#L98) | theorem | `CriticalLayers.Station.Shared.approx` | PCQ |
| [144](CriticalLayers/CommonField.lean#L144) | theorem | `CriticalLayers.Station.Shared.safe_closure` | PCQ |

## B　划分、计数与实例

### Bipartite　完全二部图两种编译方式及双向边表

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/Bipartite.lean#L15) | def | `CriticalLayers.Station.cross` | PC |
| [19](CriticalLayers/Bipartite.lean#L19) | def | `CriticalLayers.Station.colour` | — |
| [21](CriticalLayers/Bipartite.lean#L21) | def | `CriticalLayers.Station.directed` | — |
| [25](CriticalLayers/Bipartite.lean#L25) | theorem | `CriticalLayers.Station.directed_iff` | PCQ |
| [30](CriticalLayers/Bipartite.lean#L30) | theorem | `CriticalLayers.Station.directed_once` | PCQ |
| [41](CriticalLayers/Bipartite.lean#L41) | theorem | `CriticalLayers.Station.directed_size` | PCQ |
| [48](CriticalLayers/Bipartite.lean#L48) | theorem | `CriticalLayers.Station.cross_ne` | PC |
| [52](CriticalLayers/Bipartite.lean#L52) | theorem | `CriticalLayers.Station.cross_rev` | PC |
| [55](CriticalLayers/Bipartite.lean#L55) | def | `CriticalLayers.Station.floorNet` | PCQ |
| [67](CriticalLayers/Bipartite.lean#L67) | def | `CriticalLayers.Station.floorLayout` | PCQ |
| [70](CriticalLayers/Bipartite.lean#L70) | def | `CriticalLayers.Station.edgePort` | PC |
| [74](CriticalLayers/Bipartite.lean#L74) | def | `CriticalLayers.Station.phaseNet` | PCQ |
| [87](CriticalLayers/Bipartite.lean#L87) | def | `CriticalLayers.Station.phaseLayout` | PCQ |
| [90](CriticalLayers/Bipartite.lean#L90) | structure | `CriticalLayers.Station.Fans` | PC |
| [95](CriticalLayers/Bipartite.lean#L95) | theorem | `CriticalLayers.Station.floor_fans` | PCQ |
| [100](CriticalLayers/Bipartite.lean#L100) | theorem | `CriticalLayers.Station.phase_fans` | PCQ |

### FanPaths　三段图连通关系与代表点

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [20](CriticalLayers/FanPaths.lean#L20) | theorem | `CriticalLayers.Station.Fans.lower` | PC |
| [34](CriticalLayers/FanPaths.lean#L34) | theorem | `CriticalLayers.Station.Fans.root` | PC |
| [43](CriticalLayers/FanPaths.lean#L43) | theorem | `CriticalLayers.Station.Fans.middle` | PCQ |
| [57](CriticalLayers/FanPaths.lean#L57) | theorem | `CriticalLayers.Station.upper_iff` | PCQ |
| [65](CriticalLayers/FanPaths.lean#L65) | theorem | `CriticalLayers.Station.Fans.all_links` | PCQ |
| [76](CriticalLayers/FanPaths.lean#L76) | theorem | `CriticalLayers.Station.Fans.reps_lower` | PCQ |
| [80](CriticalLayers/FanPaths.lean#L80) | theorem | `CriticalLayers.Station.Fans.reps_middle` | PCQ |
| [86](CriticalLayers/FanPaths.lean#L86) | theorem | `CriticalLayers.Station.reps_upper` | PCQ |
| [93](CriticalLayers/FanPaths.lean#L93) | theorem | `CriticalLayers.Station.Fans.physical_matrix` | PCQ |
| [101](CriticalLayers/FanPaths.lean#L101) | theorem | `CriticalLayers.Station.Fans.pair_spectrum` | PCQ |

### StationCounts　全部实半径三计数和代表表长度

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/StationCounts.lean#L15) | def | `CriticalLayers.Station.counts` | PCQ |
| [22](CriticalLayers/StationCounts.lean#L22) | theorem | `CriticalLayers.Station.rho_bounds` | PCQ |
| [26](CriticalLayers/StationCounts.lean#L26) | theorem | `CriticalLayers.Station.Fans.raw_counts` | PCQ |
| [48](CriticalLayers/StationCounts.lean#L48) | theorem | `CriticalLayers.Station.count_to_right` | PCQ |
| [63](CriticalLayers/StationCounts.lean#L63) | theorem | `CriticalLayers.Station.count_to_left` | PCQ |
| [78](CriticalLayers/StationCounts.lean#L78) | theorem | `CriticalLayers.Station.counts_from_closed` | PCQ |
| [103](CriticalLayers/StationCounts.lean#L103) | theorem | `CriticalLayers.Station.Fans.all_radii_counts` | PCQ |
| [110](CriticalLayers/StationCounts.lean#L110) | theorem | `CriticalLayers.Station.Fans.critical_three_counts` | PCQ |
| [125](CriticalLayers/StationCounts.lean#L125) | theorem | `CriticalLayers.Station.Fans.computed_counts` | PCQ |

### PartitionReports　实际求解器的唯一谱和端点位

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/PartitionReports.lean#L14) | theorem | `CriticalLayers.Station.answer_of_spectrum` | PCQ |
| [29](CriticalLayers/PartitionReports.lean#L29) | theorem | `CriticalLayers.Station.Fans.solver_pair_answer` | PCQ |
| [54](CriticalLayers/PartitionReports.lean#L54) | theorem | `CriticalLayers.Station.Fans.solver_matrix` | PCQ |
| [65](CriticalLayers/PartitionReports.lean#L65) | theorem | `CriticalLayers.Station.Fans.report_all` | PCQ |

### Partitions　任意等价关系的函数编码与固定字表模板

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/Partitions.lean#L15) | structure | `CriticalLayers.Station.Partition` | — |
| [22](CriticalLayers/Partitions.lean#L22) | theorem | `CriticalLayers.Station.Partition.ext` | PQ |
| [26](CriticalLayers/Partitions.lean#L26) | def | `CriticalLayers.Station.Partition.ofMap` | — |
| [29](CriticalLayers/Partitions.lean#L29) | def | `CriticalLayers.Station.Partition.diagonal` | — |
| [31](CriticalLayers/Partitions.lean#L31) | def | `CriticalLayers.Station.Partition.label` | C |
| [34](CriticalLayers/Partitions.lean#L34) | theorem | `CriticalLayers.Station.Partition.label_mem` | C |
| [37](CriticalLayers/Partitions.lean#L37) | theorem | `CriticalLayers.Station.Partition.label_iff` | PCQ |
| [49](CriticalLayers/Partitions.lean#L49) | theorem | `CriticalLayers.Station.Partition.recover` | PCQ |
| [53](CriticalLayers/Partitions.lean#L53) | def | `CriticalLayers.Station.unmark` | — |
| [56](CriticalLayers/Partitions.lean#L56) | def | `CriticalLayers.Station.template` | — |
| [59](CriticalLayers/Partitions.lean#L59) | def | `CriticalLayers.Station.floorProgram` | PCQ |
| [65](CriticalLayers/Partitions.lean#L65) | theorem | `CriticalLayers.Station.floor_shared` | PCQ |
| [68](CriticalLayers/Partitions.lean#L68) | theorem | `CriticalLayers.Station.fixed_template` | PCQ |
| [93](CriticalLayers/Partitions.lean#L93) | theorem | `CriticalLayers.Station.floor_size` | PCQ |
| [98](CriticalLayers/Partitions.lean#L98) | theorem | `CriticalLayers.Station.floor_fields` | PCQ |
| [103](CriticalLayers/Partitions.lean#L103) | theorem | `CriticalLayers.Station.floor_pins` | PCQ |

### Realization　B 的总入口及共同摘要

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Realization.lean#L16) | structure | `CriticalLayers.Station.Realization` | PCQ |
| [32](CriticalLayers/Realization.lean#L32) | def | `CriticalLayers.Station.pinTable` | PCQ |
| [35](CriticalLayers/Realization.lean#L35) | def | `CriticalLayers.Station.family` | PCQ |
| [38](CriticalLayers/Realization.lean#L38) | theorem | `CriticalLayers.Station.family_spec` | PCQ |
| [81](CriticalLayers/Realization.lean#L81) | def | `CriticalLayers.Station.build` | PCQ |
| [83](CriticalLayers/Realization.lean#L83) | theorem | `CriticalLayers.Station.realize_partition` | PCQ |
| [96](CriticalLayers/Realization.lean#L96) | theorem | `CriticalLayers.Station.Realization.fixed_summary` | PCQ |
| [115](CriticalLayers/Realization.lean#L115) | theorem | `CriticalLayers.Station.Realization.critical_labels` | PCQ |
| [123](CriticalLayers/Realization.lean#L123) | theorem | `CriticalLayers.Station.Realization.pair_exact` | PCQ |
| [129](CriticalLayers/Realization.lean#L129) | theorem | `CriticalLayers.Station.Realization.pin_injective` | PCQ |

### Examples　六维和九维实例及任意阶对照

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Examples.lean#L16) | def | `CriticalLayers.Station.Six.A` | PQ |
| [17](CriticalLayers/Examples.lean#L17) | def | `CriticalLayers.Station.Six.L` | PCQ |
| [18](CriticalLayers/Examples.lean#L18) | def | `CriticalLayers.Station.Six.single` | P |
| [19](CriticalLayers/Examples.lean#L19) | def | `CriticalLayers.Station.Six.together` | PCQ |
| [20](CriticalLayers/Examples.lean#L20) | def | `CriticalLayers.Station.Six.separate` | PCQ |
| [21](CriticalLayers/Examples.lean#L21) | def | `CriticalLayers.Station.Six.p` | PCQ |
| [23](CriticalLayers/Examples.lean#L23) | theorem | `CriticalLayers.Station.Six.six_words` | PCQ |
| [28](CriticalLayers/Examples.lean#L28) | theorem | `CriticalLayers.Station.Six.opposite_answers` | PCQ |
| [35](CriticalLayers/Examples.lean#L35) | theorem | `CriticalLayers.Station.Six.equal_counts` | PCQ |
| [45](CriticalLayers/Examples.lean#L45) | theorem | `CriticalLayers.Station.Six.equal_field` | PCQ |
| [50](CriticalLayers/Examples.lean#L50) | def | `CriticalLayers.Station.Six.I` | PCQ |
| [51](CriticalLayers/Examples.lean#L51) | def | `CriticalLayers.Station.Six.alt` | PCQ |
| [52](CriticalLayers/Examples.lean#L52) | def | `CriticalLayers.Station.Six.test` | PCQ |
| [53](CriticalLayers/Examples.lean#L53) | def | `CriticalLayers.Station.Six.pt` | PCQ |
| [55](CriticalLayers/Examples.lean#L55) | theorem | `CriticalLayers.Station.Six.interior_example` | PCQ |
| [67](CriticalLayers/Examples.lean#L67) | theorem | `CriticalLayers.Station.phase_realization` | PCQ |

### Five　五维、七字的等距反例

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Five.lean#L16) | def | `CriticalLayers.Station.Five.A` | PQ |
| [17](CriticalLayers/Five.lean#L17) | def | `CriticalLayers.Station.Five.B` | P |
| [18](CriticalLayers/Five.lean#L18) | def | `CriticalLayers.Station.Five.L` | PCQ |
| [19](CriticalLayers/Five.lean#L19) | def | `CriticalLayers.Station.Five.net` | PCQ |
| [20](CriticalLayers/Five.lean#L20) | def | `CriticalLayers.Station.Five.sample` | PCQ |
| [21](CriticalLayers/Five.lean#L21) | def | `CriticalLayers.Station.Five.p` | PCQ |
| [22](CriticalLayers/Five.lean#L22) | def | `CriticalLayers.Station.Five.q` | PCQ |
| [23](CriticalLayers/Five.lean#L23) | def | `CriticalLayers.Station.Five.aux` | PCQ |
| [24](CriticalLayers/Five.lean#L24) | def | `CriticalLayers.Station.Five.swap` | P |
| [28](CriticalLayers/Five.lean#L28) | theorem | `CriticalLayers.Station.Five.flip` | PCQ |
| [37](CriticalLayers/Five.lean#L37) | theorem | `CriticalLayers.Station.Five.iso` | PCQ |
| [45](CriticalLayers/Five.lean#L45) | theorem | `CriticalLayers.Station.Five.diagram` | PCQ |
| [62](CriticalLayers/Five.lean#L62) | theorem | `CriticalLayers.Station.Five.common` | PCQ |

## B　对称性、位置优化和信息量

### Permutations　逆置换、轴作用、最大范数等距

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/Permutations.lean#L14) | structure | `CriticalLayers.Station.Perm` | — |
| [22](CriticalLayers/Permutations.lean#L22) | def | `CriticalLayers.Station.Perm.symm` | — |
| [23](CriticalLayers/Permutations.lean#L23) | def | `CriticalLayers.Station.Perm.identity` | — |
| [24](CriticalLayers/Permutations.lean#L24) | def | `CriticalLayers.Station.Perm.comp` | P |
| [28](CriticalLayers/Permutations.lean#L28) | theorem | `CriticalLayers.Station.Perm.inj` | — |
| [31](CriticalLayers/Permutations.lean#L31) | theorem | `CriticalLayers.Station.Perm.inj_iff` | — |
| [34](CriticalLayers/Permutations.lean#L34) | def | `CriticalLayers.Station.Perm.onLeft` | P |
| [38](CriticalLayers/Permutations.lean#L38) | def | `CriticalLayers.Station.Perm.exchange` | PCQ |
| [43](CriticalLayers/Permutations.lean#L43) | theorem | `CriticalLayers.Station.Perm.exchange_first` | PCQ |
| [46](CriticalLayers/Permutations.lean#L46) | def | `CriticalLayers.Station.Perm.row` | P |
| [50](CriticalLayers/Permutations.lean#L50) | def | `CriticalLayers.Station.Perm.act` | — |
| [52](CriticalLayers/Permutations.lean#L52) | theorem | `CriticalLayers.Station.Perm.act_apply` | P |
| [56](CriticalLayers/Permutations.lean#L56) | theorem | `CriticalLayers.Station.Perm.isometry` | PQ |
| [68](CriticalLayers/Permutations.lean#L68) | def | `CriticalLayers.Station.Layout.shuffle` | PCQ |
| [70](CriticalLayers/Permutations.lean#L70) | theorem | `CriticalLayers.Station.Layout.shuffle_inv` | PCQ |
| [73](CriticalLayers/Permutations.lean#L73) | def | `CriticalLayers.Station.Layout.axesPerm` | PCQ |
| [76](CriticalLayers/Permutations.lean#L76) | theorem | `CriticalLayers.Station.Layout.anchor_map` | PCQ |
| [77](CriticalLayers/Permutations.lean#L77) | theorem | `CriticalLayers.Station.Layout.x_map` | PCQ |
| [79](CriticalLayers/Permutations.lean#L79) | theorem | `CriticalLayers.Station.Layout.y_map` | PCQ |
| [81](CriticalLayers/Permutations.lean#L81) | theorem | `CriticalLayers.Station.Layout.anchor_move` | PCQ |
| [82](CriticalLayers/Permutations.lean#L82) | theorem | `CriticalLayers.Station.Layout.x_move` | PCQ |
| [85](CriticalLayers/Permutations.lean#L85) | theorem | `CriticalLayers.Station.Layout.y_move` | PCQ |

### Relabel　字编码、门、物理安全集和所有轨道的置换

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/Relabel.lean#L17) | structure | `CriticalLayers.Station.Rename` | — |
| [25](CriticalLayers/Relabel.lean#L25) | theorem | `CriticalLayers.Station.Rename.symm` | — |
| [32](CriticalLayers/Relabel.lean#L32) | theorem | `CriticalLayers.Station.Rename.live` | — |
| [36](CriticalLayers/Relabel.lean#L36) | def | `CriticalLayers.Station.recode` | — |
| [39](CriticalLayers/Relabel.lean#L39) | theorem | `CriticalLayers.Station.Rename.code_iff` | PCQ |
| [44](CriticalLayers/Relabel.lean#L44) | theorem | `CriticalLayers.Station.Rename.gates` | PCQ |
| [51](CriticalLayers/Relabel.lean#L51) | theorem | `CriticalLayers.Station.Rename.words` | PCQ |
| [74](CriticalLayers/Relabel.lean#L74) | theorem | `CriticalLayers.Station.Rename.local_map` | PCQ |
| [92](CriticalLayers/Relabel.lean#L92) | theorem | `CriticalLayers.Station.Rename.absolute` | PCQ |
| [99](CriticalLayers/Relabel.lean#L99) | theorem | `CriticalLayers.Station.Rename.physical_map` | PCQ |
| [111](CriticalLayers/Relabel.lean#L111) | theorem | `CriticalLayers.Station.Rename.all_tracks` | PCQ |
| [117](CriticalLayers/Relabel.lean#L117) | theorem | `CriticalLayers.Station.Rename.probes` | PCQ |

### Symmetry　平衡构造与公共探针独立位

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Symmetry.lean#L16) | theorem | `CriticalLayers.Station.floor_rename` | PCQ |
| [29](CriticalLayers/Symmetry.lean#L29) | def | `CriticalLayers.Station.SameTower` | PCQ |
| [34](CriticalLayers/Symmetry.lean#L34) | def | `CriticalLayers.Station.rows` | PCQ |
| [37](CriticalLayers/Symmetry.lean#L37) | def | `CriticalLayers.Station.balanced` | PCQ |
| [40](CriticalLayers/Symmetry.lean#L40) | theorem | `CriticalLayers.Station.marked_row` | PCQ |
| [43](CriticalLayers/Symmetry.lean#L43) | def | `CriticalLayers.Station.pairRows` | PCQ |
| [46](CriticalLayers/Symmetry.lean#L46) | theorem | `CriticalLayers.Station.pairRows_ok` | PCQ |
| [53](CriticalLayers/Symmetry.lean#L53) | theorem | `CriticalLayers.Station.balanced_rename` | PCQ |
| [58](CriticalLayers/Symmetry.lean#L58) | theorem | `CriticalLayers.Station.balanced_isometry` | PCQ |
| [64](CriticalLayers/Symmetry.lean#L64) | theorem | `CriticalLayers.Station.balanced_fixes` | PCQ |
| [72](CriticalLayers/Symmetry.lean#L72) | def | `CriticalLayers.Station.expanded` | PCQ |
| [75](CriticalLayers/Symmetry.lean#L75) | theorem | `CriticalLayers.Station.balanced_realization` | PCQ |
| [87](CriticalLayers/Symmetry.lean#L87) | def | `CriticalLayers.Station.Bits.rights` | P |
| [88](CriticalLayers/Symmetry.lean#L88) | def | `CriticalLayers.Station.Bits.lefts` | PCQ |
| [89](CriticalLayers/Symmetry.lean#L89) | def | `CriticalLayers.Station.Bits.layout` | PCQ |
| [90](CriticalLayers/Symmetry.lean#L90) | def | `CriticalLayers.Station.Bits.net` | PCQ |
| [91](CriticalLayers/Symmetry.lean#L91) | def | `CriticalLayers.Station.Bits.instanceOf` | PCQ |
| [92](CriticalLayers/Symmetry.lean#L92) | def | `CriticalLayers.Station.Bits.common` | PCQ |
| [93](CriticalLayers/Symmetry.lean#L93) | def | `CriticalLayers.Station.Bits.label` | PCQ |
| [95](CriticalLayers/Symmetry.lean#L95) | theorem | `CriticalLayers.Station.Bits.independent_bits` | PCQ |

### Information　有限目录、消息单射与可达位数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/Information.lean#L16) | theorem | `CriticalLayers.Station.partitions_finite` | PCQ |
| [29](CriticalLayers/Information.lean#L29) | def | `CriticalLayers.Station.bell` | PCQ |
| [30](CriticalLayers/Information.lean#L30) | def | `CriticalLayers.Station.catalog` | PCQ |
| [34](CriticalLayers/Information.lean#L34) | theorem | `CriticalLayers.Station.bell_unique` | PCQ |
| [42](CriticalLayers/Information.lean#L42) | def | `CriticalLayers.Station.SameSummary` | PCQ |
| [58](CriticalLayers/Information.lean#L58) | theorem | `CriticalLayers.Station.Realization.summary` | PCQ |
| [74](CriticalLayers/Information.lean#L74) | theorem | `CriticalLayers.Station.Realization.program_injective` | PCQ |
| [82](CriticalLayers/Information.lean#L82) | theorem | `CriticalLayers.Station.Realization.message_injective` | PCQ |
| [90](CriticalLayers/Information.lean#L90) | theorem | `CriticalLayers.Station.Realization.message_bound` | PCQ |
| [102](CriticalLayers/Information.lean#L102) | theorem | `CriticalLayers.Station.Realization.cost_iff` | PCQ |
| [133](CriticalLayers/Information.lean#L133) | theorem | `CriticalLayers.Station.Realization.exact_bits` | PCQ |

### Capacity　降序类容量和位置单射

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [9](CriticalLayers/Capacity.lean#L9) | def | `CriticalLayers.Station.Capacity.size` | — |
| [10](CriticalLayers/Capacity.lean#L10) | abbrev | `CriticalLayers.Station.Capacity.Seat` | — |
| [11](CriticalLayers/Capacity.lean#L11) | def | `CriticalLayers.Station.Capacity.row` | — |
| [14](CriticalLayers/Capacity.lean#L14) | def | `CriticalLayers.Station.Capacity.seats` | PQ |
| [31](CriticalLayers/Capacity.lean#L31) | def | `CriticalLayers.Station.Capacity.designated` | PCQ |
| [33](CriticalLayers/Capacity.lean#L33) | theorem | `CriticalLayers.Station.Capacity.designated_inj` | PCQ |
| [36](CriticalLayers/Capacity.lean#L36) | def | `CriticalLayers.Station.Capacity.group` | — |
| [39](CriticalLayers/Capacity.lean#L39) | theorem | `CriticalLayers.Station.Capacity.member` | P |
| [42](CriticalLayers/Capacity.lean#L42) | theorem | `CriticalLayers.Station.Capacity.once` | P |
| [45](CriticalLayers/Capacity.lean#L45) | theorem | `CriticalLayers.Station.Capacity.disjoint_slots` | PCQ |
| [56](CriticalLayers/Capacity.lean#L56) | theorem | `CriticalLayers.Station.Capacity.long_enough` | PCQ |
| [66](CriticalLayers/Capacity.lean#L66) | def | `CriticalLayers.Station.Capacity.heavier` | — |
| [68](CriticalLayers/Capacity.lean#L68) | def | `CriticalLayers.Station.Capacity.sorted` | PCQ |
| [74](CriticalLayers/Capacity.lean#L74) | theorem | `CriticalLayers.Station.Capacity.prefix_bound` | PCQ |
| [91](CriticalLayers/Capacity.lean#L91) | def | `CriticalLayers.Station.Capacity.orderOf` | PCQ |
| [94](CriticalLayers/Capacity.lean#L94) | theorem | `CriticalLayers.Station.Capacity.ranked_size` | PCQ |
| [112](CriticalLayers/Capacity.lean#L112) | def | `CriticalLayers.Station.Capacity.place` | PCQ |
| [117](CriticalLayers/Capacity.lean#L117) | theorem | `CriticalLayers.Station.Capacity.place_inj` | PCQ |

### OptimalPacking　单射扩张和固定分组最少位置数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [10](CriticalLayers/OptimalPacking.lean#L10) | def | `CriticalLayers.Station.Capacity.extend` | PCQ |
| [16](CriticalLayers/OptimalPacking.lean#L16) | theorem | `CriticalLayers.Station.Capacity.extend_ok` | PCQ |
| [33](CriticalLayers/OptimalPacking.lean#L33) | def | `CriticalLayers.Station.Capacity.relocate` | PCQ |
| [36](CriticalLayers/OptimalPacking.lean#L36) | def | `CriticalLayers.Station.Capacity.assign` | PCQ |
| [38](CriticalLayers/OptimalPacking.lean#L38) | theorem | `CriticalLayers.Station.Capacity.assigned` | PCQ |
| [42](CriticalLayers/OptimalPacking.lean#L42) | theorem | `CriticalLayers.Station.Capacity.assigned_iff` | PCQ |
| [49](CriticalLayers/OptimalPacking.lean#L49) | def | `CriticalLayers.Station.Capacity.Universal` | — |
| [53](CriticalLayers/OptimalPacking.lean#L53) | theorem | `CriticalLayers.Station.Capacity.upper` | PCQ |
| [58](CriticalLayers/OptimalPacking.lean#L58) | def | `CriticalLayers.Station.Capacity.block` | PCQ |
| [64](CriticalLayers/OptimalPacking.lean#L64) | theorem | `CriticalLayers.Station.Capacity.block_num` | PCQ |
| [69](CriticalLayers/OptimalPacking.lean#L69) | theorem | `CriticalLayers.Station.Capacity.large_groups` | PCQ |
| [93](CriticalLayers/OptimalPacking.lean#L93) | theorem | `CriticalLayers.Station.Capacity.lower` | PCQ |

### PackedFans　保留右站点的容量压缩

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/PackedFans.lean#L16) | def | `CriticalLayers.Station.Capacity.move` | PCQ |
| [18](CriticalLayers/PackedFans.lean#L18) | theorem | `CriticalLayers.Station.Capacity.move_ok` | PCQ |
| [22](CriticalLayers/PackedFans.lean#L22) | theorem | `CriticalLayers.Station.Capacity.packed_rename` | PCQ |
| [27](CriticalLayers/PackedFans.lean#L27) | theorem | `CriticalLayers.Station.Capacity.packed_fans` | PCQ |

### Clique　完全候选图与等色临界边

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/Clique.lean#L19) | def | `CriticalLayers.Station.Clique.edges` | — |
| [21](CriticalLayers/Clique.lean#L21) | theorem | `CriticalLayers.Station.Clique.edge` | PQ |
| [24](CriticalLayers/Clique.lean#L24) | def | `CriticalLayers.Station.Clique.net` | PCQ |
| [36](CriticalLayers/Clique.lean#L36) | def | `CriticalLayers.Station.Clique.layout` | PQ |
| [37](CriticalLayers/Clique.lean#L37) | def | `CriticalLayers.Station.Clique.program` | PCQ |
| [39](CriticalLayers/Clique.lean#L39) | theorem | `CriticalLayers.Station.Clique.size` | PCQ |
| [51](CriticalLayers/Clique.lean#L51) | theorem | `CriticalLayers.Station.Clique.shared` | PCQ |
| [54](CriticalLayers/Clique.lean#L54) | theorem | `CriticalLayers.Station.Clique.rename` | PCQ |
| [60](CriticalLayers/Clique.lean#L60) | theorem | `CriticalLayers.Station.Clique.fixed` | PCQ |
| [85](CriticalLayers/Clique.lean#L85) | theorem | `CriticalLayers.Station.Clique.links` | PCQ |

### Compact　任意满射颜色分配的完整实现

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/Compact.lean#L18) | theorem | `CriticalLayers.Station.Clique.critical_reps` | PCQ |
| [35](CriticalLayers/Compact.lean#L35) | theorem | `CriticalLayers.Station.Clique.raw_counts` | PCQ |
| [59](CriticalLayers/Compact.lean#L59) | theorem | `CriticalLayers.Station.Clique.family` | PCQ |

### CompactFamilies　两种更小维数及适用模型内的下界

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/CompactFamilies.lean#L17) | theorem | `CriticalLayers.Station.Capacity.harmonic` | PCQ |
| [32](CriticalLayers/CompactFamilies.lean#L32) | def | `CriticalLayers.Station.Capacity.pad` | PCQ |
| [36](CriticalLayers/CompactFamilies.lean#L36) | theorem | `CriticalLayers.Station.Capacity.pad_onto` | PCQ |
| [41](CriticalLayers/CompactFamilies.lean#L41) | theorem | `CriticalLayers.Station.Capacity.linear` | PCQ |
| [54](CriticalLayers/CompactFamilies.lean#L54) | theorem | `CriticalLayers.Station.Capacity.linear_lower` | PCQ |

### Observation　无额外不敏感假设的明确观察与精确位数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/Observation.lean#L19) | structure | `CriticalLayers.Station.View` | — |
| [30](CriticalLayers/Observation.lean#L30) | def | `CriticalLayers.Station.view` | PCQ |
| [39](CriticalLayers/Observation.lean#L39) | def | `CriticalLayers.Station.enhanced` | PCQ |
| [43](CriticalLayers/Observation.lean#L43) | theorem | `CriticalLayers.Station.SameSummary.view_eq` | PCQ |
| [60](CriticalLayers/Observation.lean#L60) | theorem | `CriticalLayers.Station.SameTower.symm` | PCQ |
| [64](CriticalLayers/Observation.lean#L64) | theorem | `CriticalLayers.Station.SameTower.trans` | PCQ |
| [70](CriticalLayers/Observation.lean#L70) | theorem | `CriticalLayers.Station.orbit_eq` | PCQ |
| [74](CriticalLayers/Observation.lean#L74) | def | `CriticalLayers.Station.CanRead` | — |
| [81](CriticalLayers/Observation.lean#L81) | theorem | `CriticalLayers.Station.Realization.view_cost` | PCQ |
| [86](CriticalLayers/Observation.lean#L86) | theorem | `CriticalLayers.Station.Realization.enhanced_cost` | PCQ |
| [93](CriticalLayers/Observation.lean#L93) | theorem | `CriticalLayers.Station.enhanced_universality` | PCQ |

## B　盒内通道与相位

### InteriorGates　局部坐标共同场、共同字表与严格盒内路径

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/InteriorGates.lean#L17) | theorem | `CriticalLayers.Station.phase_shared` | PCQ |
| [20](CriticalLayers/InteriorGates.lean#L20) | theorem | `CriticalLayers.Station.phase_words` | PCQ |
| [30](CriticalLayers/InteriorGates.lean#L30) | theorem | `CriticalLayers.Station.phase_fields` | PCQ |
| [45](CriticalLayers/InteriorGates.lean#L45) | def | `CriticalLayers.Station.Internal.Central` | PCQ |
| [48](CriticalLayers/InteriorGates.lean#L48) | theorem | `CriticalLayers.Station.Internal.Central.away` | PCQ |
| [60](CriticalLayers/InteriorGates.lean#L60) | theorem | `CriticalLayers.Station.Internal.pin_central` | PCQ |
| [65](CriticalLayers/InteriorGates.lean#L65) | theorem | `CriticalLayers.Station.Internal.bend_central` | PCQ |
| [70](CriticalLayers/InteriorGates.lean#L70) | theorem | `CriticalLayers.Station.Internal.Central.segment` | PCQ |
| [76](CriticalLayers/InteriorGates.lean#L76) | theorem | `CriticalLayers.Station.Internal.edge_inside` | PCQ |
| [101](CriticalLayers/InteriorGates.lean#L101) | theorem | `CriticalLayers.Station.Internal.walk_inside` | PCQ |
| [114](CriticalLayers/InteriorGates.lean#L114) | def | `CriticalLayers.Station.Internal.PhysicalBox` | — |
| [117](CriticalLayers/InteriorGates.lean#L117) | theorem | `CriticalLayers.Station.Internal.critical_inside` | PCQ |

### BothAxes　同时置换站点轴与控制轴

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/BothAxes.lean#L18) | def | `CriticalLayers.Station.Layout.both` | PCQ |
| [20](CriticalLayers/BothAxes.lean#L20) | theorem | `CriticalLayers.Station.Layout.both_inv` | PCQ |
| [24](CriticalLayers/BothAxes.lean#L24) | def | `CriticalLayers.Station.Layout.coordPerm` | PCQ |
| [27](CriticalLayers/BothAxes.lean#L27) | theorem | `CriticalLayers.Station.Layout.both_anchor` | PCQ |
| [28](CriticalLayers/BothAxes.lean#L28) | theorem | `CriticalLayers.Station.Layout.both_x` | PCQ |
| [30](CriticalLayers/BothAxes.lean#L30) | theorem | `CriticalLayers.Station.Layout.both_y` | PCQ |
| [35](CriticalLayers/BothAxes.lean#L35) | structure | `CriticalLayers.Station.Reindex` | — |
| [45](CriticalLayers/BothAxes.lean#L45) | theorem | `CriticalLayers.Station.Reindex.symm` | — |
| [57](CriticalLayers/BothAxes.lean#L57) | theorem | `CriticalLayers.Station.Reindex.local_map` | PCQ |
| [75](CriticalLayers/BothAxes.lean#L75) | theorem | `CriticalLayers.Station.Reindex.absolute` | PCQ |
| [85](CriticalLayers/BothAxes.lean#L85) | theorem | `CriticalLayers.Station.Reindex.physical_map` | PCQ |

### PhaseSymmetry　盒内版的全轨等距与局部路径矩阵

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/PhaseSymmetry.lean#L18) | def | `CriticalLayers.Station.Phase.onPorts` | P |
| [23](CriticalLayers/PhaseSymmetry.lean#L23) | theorem | `CriticalLayers.Station.Phase.reindex` | PCQ |
| [36](CriticalLayers/PhaseSymmetry.lean#L36) | def | `CriticalLayers.Station.Phase.program` | PCQ |
| [39](CriticalLayers/PhaseSymmetry.lean#L39) | theorem | `CriticalLayers.Station.Phase.all_tracks` | PCQ |
| [47](CriticalLayers/PhaseSymmetry.lean#L47) | def | `CriticalLayers.Station.Phase.layout` | PCQ |
| [48](CriticalLayers/PhaseSymmetry.lean#L48) | def | `CriticalLayers.Station.Phase.net` | PCQ |
| [50](CriticalLayers/PhaseSymmetry.lean#L50) | def | `CriticalLayers.Station.Phase.build` | PCQ |
| [51](CriticalLayers/PhaseSymmetry.lean#L51) | def | `CriticalLayers.Station.Phase.pins` | PCQ |
| [52](CriticalLayers/PhaseSymmetry.lean#L52) | def | `CriticalLayers.Station.Phase.points` | PCQ |
| [55](CriticalLayers/PhaseSymmetry.lean#L55) | theorem | `CriticalLayers.Station.Phase.symmetry` | PCQ |
| [60](CriticalLayers/PhaseSymmetry.lean#L60) | theorem | `CriticalLayers.Station.Phase.relation` | PCQ |
| [64](CriticalLayers/PhaseSymmetry.lean#L64) | theorem | `CriticalLayers.Station.Phase.matrix` | PCQ |
| [76](CriticalLayers/PhaseSymmetry.lean#L76) | theorem | `CriticalLayers.Station.Phase.shifted` | PCQ |
| [80](CriticalLayers/PhaseSymmetry.lean#L80) | theorem | `CriticalLayers.Station.Phase.local_matrix` | PCQ |
| [87](CriticalLayers/PhaseSymmetry.lean#L87) | theorem | `CriticalLayers.Station.Phase.inside_path` | PCQ |

### PhaseInformation　局部观察含相同字表和轨道类型的位数判据

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [20](CriticalLayers/PhaseInformation.lean#L20) | theorem | `CriticalLayers.Station.Phase.local_counts` | PCQ |
| [28](CriticalLayers/PhaseInformation.lean#L28) | theorem | `CriticalLayers.Station.Phase.local_fields` | PCQ |
| [33](CriticalLayers/PhaseInformation.lean#L33) | abbrev | `CriticalLayers.Station.Phase.dim` | — |
| [34](CriticalLayers/PhaseInformation.lean#L34) | abbrev | `CriticalLayers.Station.Phase.Report` | — |
| [37](CriticalLayers/PhaseInformation.lean#L37) | def | `CriticalLayers.Station.Phase.pulled` | PCQ |
| [43](CriticalLayers/PhaseInformation.lean#L43) | def | `CriticalLayers.Station.Phase.observe` | PCQ |
| [48](CriticalLayers/PhaseInformation.lean#L48) | theorem | `CriticalLayers.Station.Phase.reported_words` | PCQ |
| [52](CriticalLayers/PhaseInformation.lean#L52) | theorem | `CriticalLayers.Station.Phase.pulled_equal` | PCQ |
| [86](CriticalLayers/PhaseInformation.lean#L86) | theorem | `CriticalLayers.Station.Phase.common_data` | PCQ |
| [95](CriticalLayers/PhaseInformation.lean#L95) | def | `CriticalLayers.Station.Phase.Recover` | PCQ |
| [102](CriticalLayers/PhaseInformation.lean#L102) | theorem | `CriticalLayers.Station.Phase.exact_bits` | PCQ |

## B　图的几何实现

### FiniteMax　有序域上有限最大值及扰动界

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/FiniteMax.lean#L13) | def | `CriticalLayers.Station.Graph.Near` | — |
| [16](CriticalLayers/FiniteMax.lean#L16) | def | `CriticalLayers.Station.Graph.smaller` | PCQ |
| [18](CriticalLayers/FiniteMax.lean#L18) | theorem | `CriticalLayers.Station.Graph.smaller_spec` | PCQ |
| [22](CriticalLayers/FiniteMax.lean#L22) | theorem | `CriticalLayers.Station.Graph.near_smaller` | PCQ |
| [29](CriticalLayers/FiniteMax.lean#L29) | def | `CriticalLayers.Station.Graph.peak` | PCQ |
| [33](CriticalLayers/FiniteMax.lean#L33) | theorem | `CriticalLayers.Station.Graph.peak_nil` | PCQ |
| [36](CriticalLayers/FiniteMax.lean#L36) | theorem | `CriticalLayers.Station.Graph.peak_cons` | PCQ |
| [39](CriticalLayers/FiniteMax.lean#L39) | theorem | `CriticalLayers.Station.Graph.peak_ge` | PCQ |
| [53](CriticalLayers/FiniteMax.lean#L53) | theorem | `CriticalLayers.Station.Graph.peak_le` | PCQ |
| [63](CriticalLayers/FiniteMax.lean#L63) | theorem | `CriticalLayers.Station.Graph.peak_pick` | PCQ |
| [74](CriticalLayers/FiniteMax.lean#L74) | theorem | `CriticalLayers.Station.Graph.near_peak` | PCQ |

### GraphProjection　无除法投影和空间 Lipschitz 常数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/GraphProjection.lean#L17) | def | `CriticalLayers.Station.Graph.Eligible` | — |
| [19](CriticalLayers/GraphProjection.lean#L19) | def | `CriticalLayers.Station.Graph.top` | PCQ |
| [22](CriticalLayers/GraphProjection.lean#L22) | def | `CriticalLayers.Station.Graph.rest` | PCQ |
| [26](CriticalLayers/GraphProjection.lean#L26) | def | `CriticalLayers.Station.Graph.score` | PCQ |
| [31](CriticalLayers/GraphProjection.lean#L31) | def | `CriticalLayers.Station.Graph.output` | PCQ |
| [36](CriticalLayers/GraphProjection.lean#L36) | def | `CriticalLayers.Station.Graph.level` | PCQ |
| [39](CriticalLayers/GraphProjection.lean#L39) | def | `CriticalLayers.Station.Graph.normal` | PCQ |
| [42](CriticalLayers/GraphProjection.lean#L42) | def | `CriticalLayers.Station.Graph.project` | PCQ |
| [45](CriticalLayers/GraphProjection.lean#L45) | theorem | `CriticalLayers.Station.Graph.top_ge` | PCQ |
| [48](CriticalLayers/GraphProjection.lean#L48) | theorem | `CriticalLayers.Station.Graph.rest_ge` | PCQ |
| [55](CriticalLayers/GraphProjection.lean#L55) | theorem | `CriticalLayers.Station.Graph.rest_bound` | PCQ |
| [63](CriticalLayers/GraphProjection.lean#L63) | theorem | `CriticalLayers.Station.Graph.output_bounds` | PCQ |
| [76](CriticalLayers/GraphProjection.lean#L76) | theorem | `CriticalLayers.Station.Graph.positive_secondary` | PCQ |
| [96](CriticalLayers/GraphProjection.lean#L96) | theorem | `CriticalLayers.Station.Graph.high_output` | PCQ |
| [116](CriticalLayers/GraphProjection.lean#L116) | theorem | `CriticalLayers.Station.Graph.maximum_station` | PCQ |
| [125](CriticalLayers/GraphProjection.lean#L125) | theorem | `CriticalLayers.Station.Graph.projection_lipschitz` | PCQ |

### GraphShape　折线图的像和逐点固定

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/GraphShape.lean#L17) | def | `CriticalLayers.Station.Graph.Base` | PCQ |
| [20](CriticalLayers/GraphShape.lean#L20) | def | `CriticalLayers.Station.Graph.Skeleton` | PCQ |
| [26](CriticalLayers/GraphShape.lean#L26) | theorem | `CriticalLayers.Station.Graph.eligible_rev` | — |
| [29](CriticalLayers/GraphShape.lean#L29) | theorem | `CriticalLayers.Station.Graph.selected_pair` | PCQ |
| [65](CriticalLayers/GraphShape.lean#L65) | theorem | `CriticalLayers.Station.Graph.project_graph` | PCQ |
| [73](CriticalLayers/GraphShape.lean#L73) | theorem | `CriticalLayers.Station.Graph.Skeleton.top_eq` | PCQ |
| [79](CriticalLayers/GraphShape.lean#L79) | theorem | `CriticalLayers.Station.Graph.output_fixed` | PCQ |
| [110](CriticalLayers/GraphShape.lean#L110) | theorem | `CriticalLayers.Station.Graph.normal_fixed` | PCQ |
| [115](CriticalLayers/GraphShape.lean#L115) | theorem | `CriticalLayers.Station.Graph.project_fixed` | PCQ |

### GraphMotion　两段直线形变均留在安全集内

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/GraphMotion.lean#L16) | theorem | `CriticalLayers.Station.Graph.level_box` | PCQ |
| [22](CriticalLayers/GraphMotion.lean#L22) | theorem | `CriticalLayers.Station.Graph.active_window` | PCQ |
| [28](CriticalLayers/GraphMotion.lean#L28) | theorem | `CriticalLayers.Station.Graph.normal_box` | PCQ |
| [33](CriticalLayers/GraphMotion.lean#L33) | theorem | `CriticalLayers.Station.Graph.Base.safe` | PCQ |
| [41](CriticalLayers/GraphMotion.lean#L41) | theorem | `CriticalLayers.Station.Graph.graph_box` | PCQ |
| [46](CriticalLayers/GraphMotion.lean#L46) | theorem | `CriticalLayers.Station.Graph.graph_inside` | PCQ |
| [52](CriticalLayers/GraphMotion.lean#L52) | theorem | `CriticalLayers.Station.Graph.first_stage` | PCQ |
| [68](CriticalLayers/GraphMotion.lean#L68) | theorem | `CriticalLayers.Station.Graph.second_stage` | PCQ |

### Homotopy　线性插值、拼接和等距搬运

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/Homotopy.lean#L17) | theorem | `CriticalLayers.constant_line` | PCQ |
| [21](CriticalLayers/Homotopy.lean#L21) | theorem | `CriticalLayers.line_zero` | PCQ |
| [25](CriticalLayers/Homotopy.lean#L25) | theorem | `CriticalLayers.line_one` | PCQ |
| [28](CriticalLayers/Homotopy.lean#L28) | theorem | `CriticalLayers.line_joint` | PCQ |
| [49](CriticalLayers/Homotopy.lean#L49) | def | `CriticalLayers.splice` | PCQ |
| [52](CriticalLayers/Homotopy.lean#L52) | theorem | `CriticalLayers.joint_splice` | PCQ |
| [82](CriticalLayers/Homotopy.lean#L82) | theorem | `CriticalLayers.double_time` | PCQ |
| [89](CriticalLayers/Homotopy.lean#L89) | def | `CriticalLayers.twoLegs` | PCQ |
| [92](CriticalLayers/Homotopy.lean#L92) | theorem | `CriticalLayers.two_leg_retraction` | PCQ |
| [116](CriticalLayers/Homotopy.lean#L116) | theorem | `CriticalLayers.Strong.transport` | P |

### GraphRetraction　局部图和物理图的强形变收缩

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/GraphRetraction.lean#L19) | theorem | `CriticalLayers.Station.Graph.normal_continuous` | PCQ |
| [30](CriticalLayers/GraphRetraction.lean#L30) | theorem | `CriticalLayers.Station.Graph.projection_continuous` | PCQ |
| [39](CriticalLayers/GraphRetraction.lean#L39) | theorem | `CriticalLayers.Station.Graph.station_graph_equiv` | PCQ |
| [48](CriticalLayers/GraphRetraction.lean#L48) | def | `CriticalLayers.Station.Graph.PhysicalGraph` | PCQ |
| [51](CriticalLayers/GraphRetraction.lean#L51) | theorem | `CriticalLayers.Station.Graph.physical_graph` | PCQ |
| [57](CriticalLayers/GraphRetraction.lean#L57) | theorem | `CriticalLayers.Station.Graph.above_graph` | PCQ |
| [84](CriticalLayers/GraphRetraction.lean#L84) | theorem | `CriticalLayers.Station.Graph.embedded_legs` | PCQ |

### Incidence　排除半边意外交叉

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/Incidence.lean#L17) | def | `CriticalLayers.Station.Graph.leg` | PCQ |
| [23](CriticalLayers/Incidence.lean#L23) | theorem | `CriticalLayers.Station.Graph.coord` | PCQ |
| [29](CriticalLayers/Incidence.lean#L29) | theorem | `CriticalLayers.Station.Graph.leg_zero` | PCQ |
| [34](CriticalLayers/Incidence.lean#L34) | theorem | `CriticalLayers.Station.Graph.leg_one` | PCQ |
| [38](CriticalLayers/Incidence.lean#L38) | theorem | `CriticalLayers.Station.Graph.node_inj` | PCQ |
| [43](CriticalLayers/Incidence.lean#L43) | theorem | `CriticalLayers.Station.Graph.leg_node_iff` | PCQ |
| [54](CriticalLayers/Incidence.lean#L54) | theorem | `CriticalLayers.Station.Graph.incidence` | PCQ |

### Contractible　临界值以上的每个物理分量可缩

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/Contractible.lean#L15) | theorem | `CriticalLayers.Strong.component` | PCQ |
| [43](CriticalLayers/Contractible.lean#L43) | theorem | `CriticalLayers.Station.Graph.contractible_above` | PCQ |

### GraphCompiler　两个对称布尔矩阵到真实程序

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/GraphCompiler.lean#L19) | structure | `CriticalLayers.Station.Simple.Matrices` | — |
| [27](CriticalLayers/GraphCompiler.lean#L27) | def | `CriticalLayers.Station.Simple.directed` | — |
| [30](CriticalLayers/GraphCompiler.lean#L30) | theorem | `CriticalLayers.Station.Simple.member` | PQ |
| [34](CriticalLayers/GraphCompiler.lean#L34) | def | `CriticalLayers.Station.Simple.net` | PCQ |
| [49](CriticalLayers/GraphCompiler.lean#L49) | def | `CriticalLayers.Station.Simple.layout` | PQ |
| [50](CriticalLayers/GraphCompiler.lean#L50) | def | `CriticalLayers.Station.Simple.compile` | PCQ |
| [53](CriticalLayers/GraphCompiler.lean#L53) | def | `CriticalLayers.Station.Simple.Edge` | — |
| [57](CriticalLayers/GraphCompiler.lean#L57) | theorem | `CriticalLayers.Station.Simple.activates` | PCQ |
| [62](CriticalLayers/GraphCompiler.lean#L62) | theorem | `CriticalLayers.Station.Simple.specification` | PCQ |

## 全半径编码　层间关系与消息数

### NestedPartitions　代表合并与折回弱类的抽象证明

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/NestedPartitions.lean#L12) | theorem | `CriticalLayers.FiltrationCode.minimum` | PCQ |
| [21](CriticalLayers/NestedPartitions.lean#L21) | def | `CriticalLayers.FiltrationCode.first` | PCQ |
| [23](CriticalLayers/NestedPartitions.lean#L23) | theorem | `CriticalLayers.FiltrationCode.first_mem` | PCQ |
| [26](CriticalLayers/NestedPartitions.lean#L26) | theorem | `CriticalLayers.FiltrationCode.first_le` | PCQ |
| [29](CriticalLayers/NestedPartitions.lean#L29) | def | `CriticalLayers.FiltrationCode.Refines` | — |
| [32](CriticalLayers/NestedPartitions.lean#L32) | theorem | `CriticalLayers.FiltrationCode.single_attachment` | PCQ |
| [39](CriticalLayers/NestedPartitions.lean#L39) | structure | `CriticalLayers.FiltrationCode.Nested` | — |
| [44](CriticalLayers/NestedPartitions.lean#L44) | def | `CriticalLayers.FiltrationCode.ConstantOnEdges` | PCQ |
| [48](CriticalLayers/NestedPartitions.lean#L48) | def | `CriticalLayers.FiltrationCode.pack` | PCQ |
| [53](CriticalLayers/NestedPartitions.lean#L53) | def | `CriticalLayers.FiltrationCode.unpack` | PCQ |
| [57](CriticalLayers/NestedPartitions.lean#L57) | def | `CriticalLayers.FiltrationCode.foldOutside` | PCQ |
| [60](CriticalLayers/NestedPartitions.lean#L60) | theorem | `CriticalLayers.FiltrationCode.fold_inside` | PCQ |
| [63](CriticalLayers/NestedPartitions.lean#L63) | theorem | `CriticalLayers.FiltrationCode.fold_outer` | PCQ |
| [70](CriticalLayers/NestedPartitions.lean#L70) | theorem | `CriticalLayers.FiltrationCode.fold_preserves` | PCQ |
| [80](CriticalLayers/NestedPartitions.lean#L80) | theorem | `CriticalLayers.FiltrationCode.Nested.edge` | PCQ |
| [92](CriticalLayers/NestedPartitions.lean#L92) | theorem | `CriticalLayers.FiltrationCode.Nested.decode` | PCQ |
| [109](CriticalLayers/NestedPartitions.lean#L109) | theorem | `CriticalLayers.FiltrationCode.pack_injective` | PCQ |

### AllRadii　同时读出全半径的非对角答案和对角位

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/AllRadii.lean#L18) | abbrev | `CriticalLayers.FiltrationCode.Radius` | — |
| [21](CriticalLayers/AllRadii.lean#L21) | def | `CriticalLayers.FiltrationCode.classes` | PCQ |
| [34](CriticalLayers/AllRadii.lean#L34) | theorem | `CriticalLayers.FiltrationCode.classes_mono` | PCQ |
| [39](CriticalLayers/AllRadii.lean#L39) | def | `CriticalLayers.FiltrationCode.above` | PCQ |
| [41](CriticalLayers/AllRadii.lean#L41) | def | `CriticalLayers.FiltrationCode.level` | PCQ |
| [43](CriticalLayers/AllRadii.lean#L43) | def | `CriticalLayers.FiltrationCode.atLeast` | PCQ |
| [46](CriticalLayers/AllRadii.lean#L46) | theorem | `CriticalLayers.FiltrationCode.nested` | PCQ |
| [57](CriticalLayers/AllRadii.lean#L57) | def | `CriticalLayers.FiltrationCode.message` | PCQ |
| [60](CriticalLayers/AllRadii.lean#L60) | def | `CriticalLayers.FiltrationCode.readPair` | PCQ |
| [63](CriticalLayers/AllRadii.lean#L63) | theorem | `CriticalLayers.FiltrationCode.off_diagonal` | PCQ |
| [70](CriticalLayers/AllRadii.lean#L70) | theorem | `CriticalLayers.FiltrationCode.diagonal` | PCQ |
| [76](CriticalLayers/AllRadii.lean#L76) | def | `CriticalLayers.FiltrationCode.membership` | — |
| [79](CriticalLayers/AllRadii.lean#L79) | def | `CriticalLayers.FiltrationCode.readMatrix` | PCQ |
| [83](CriticalLayers/AllRadii.lean#L83) | theorem | `CriticalLayers.FiltrationCode.all_radii` | PCQ |
| [96](CriticalLayers/AllRadii.lean#L96) | def | `CriticalLayers.FiltrationCode.flags` | — |
| [99](CriticalLayers/AllRadii.lean#L99) | def | `CriticalLayers.FiltrationCode.readFlags` | — |
| [103](CriticalLayers/AllRadii.lean#L103) | theorem | `CriticalLayers.FiltrationCode.diagonal_flags` | PCQ |

### MessageCount　一次选择读者与全半径消息上界

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/MessageCount.lean#L19) | theorem | `CriticalLayers.FiltrationCode.alphabet` | PCQ |
| [31](CriticalLayers/MessageCount.lean#L31) | theorem | `CriticalLayers.FiltrationCode.size_bound` | PCQ |
| [37](CriticalLayers/MessageCount.lean#L37) | theorem | `CriticalLayers.FiltrationCode.flag_deck` | PCQ |
| [57](CriticalLayers/MessageCount.lean#L57) | abbrev | `CriticalLayers.FiltrationCode.Token` | — |
| [59](CriticalLayers/MessageCount.lean#L59) | def | `CriticalLayers.FiltrationCode.tokens` | PCQ |
| [62](CriticalLayers/MessageCount.lean#L62) | def | `CriticalLayers.FiltrationCode.Recovery` | — |
| [69](CriticalLayers/MessageCount.lean#L69) | theorem | `CriticalLayers.FiltrationCode.off_upper` | PCQ |
| [78](CriticalLayers/MessageCount.lean#L78) | theorem | `CriticalLayers.FiltrationCode.full_upper` | PCQ |
| [95](CriticalLayers/MessageCount.lean#L95) | theorem | `CriticalLayers.FiltrationCode.off_exact` | PCQ |

## 全半径编码　两个端点的物理下界

### RoofProgram　在第二个舍入平局处裁出房间上墙

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/RoofProgram.lean#L19) | def | `CriticalLayers.Station.Roof.upper` | PCQ |
| [22](CriticalLayers/RoofProgram.lean#L22) | def | `CriticalLayers.Station.Roof.band` | PCQ |
| [26](CriticalLayers/RoofProgram.lean#L26) | def | `CriticalLayers.Station.Roof.row` | PCQ |
| [29](CriticalLayers/RoofProgram.lean#L29) | def | `CriticalLayers.Station.Roof.program` | PCQ |
| [34](CriticalLayers/RoofProgram.lean#L34) | theorem | `CriticalLayers.Station.Roof.star` | PCQ |
| [50](CriticalLayers/RoofProgram.lean#L50) | theorem | `CriticalLayers.Station.Roof.cast9` | PCQ |
| [55](CriticalLayers/RoofProgram.lean#L55) | theorem | `CriticalLayers.Station.Roof.clip` | PCQ |
| [91](CriticalLayers/RoofProgram.lean#L91) | theorem | `CriticalLayers.Station.Roof.read_upper` | PCQ |
| [102](CriticalLayers/RoofProgram.lean#L102) | theorem | `CriticalLayers.Station.Roof.row_iff` | PCQ |

### RoofRegion　上墙原像、公共内部与闭扰动公式

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/RoofRegion.lean#L16) | def | `CriticalLayers.Station.Roof.Space` | PCQ |
| [21](CriticalLayers/RoofRegion.lean#L21) | theorem | `CriticalLayers.Station.Roof.region` | PCQ |
| [55](CriticalLayers/RoofRegion.lean#L55) | theorem | `CriticalLayers.Station.Roof.shift` | PCQ |
| [59](CriticalLayers/RoofRegion.lean#L59) | theorem | `CriticalLayers.Station.Roof.transfer` | PCQ |
| [67](CriticalLayers/RoofRegion.lean#L67) | theorem | `CriticalLayers.Station.Roof.interior` | PCQ |
| [78](CriticalLayers/RoofRegion.lean#L78) | theorem | `CriticalLayers.Station.Roof.window` | PCQ |

### RoofMotion　纵向压缩给出同一核心

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [21](CriticalLayers/RoofMotion.lean#L21) | def | `CriticalLayers.Station.Roof.lower` | PCQ |
| [24](CriticalLayers/RoofMotion.lean#L24) | def | `CriticalLayers.Station.Roof.Core` | PCQ |
| [27](CriticalLayers/RoofMotion.lean#L27) | theorem | `CriticalLayers.Station.Roof.lower_continuous` | PCQ |
| [40](CriticalLayers/RoofMotion.lean#L40) | theorem | `CriticalLayers.Station.Roof.lower_fix` | PCQ |
| [47](CriticalLayers/RoofMotion.lean#L47) | theorem | `CriticalLayers.Station.Roof.below` | PCQ |
| [50](CriticalLayers/RoofMotion.lean#L50) | theorem | `CriticalLayers.Station.Roof.stay` | PCQ |
| [77](CriticalLayers/RoofMotion.lean#L77) | theorem | `CriticalLayers.Station.Roof.sub` | PCQ |
| [80](CriticalLayers/RoofMotion.lean#L80) | theorem | `CriticalLayers.Station.Roof.in_roof` | PCQ |
| [85](CriticalLayers/RoofMotion.lean#L85) | theorem | `CriticalLayers.Station.Roof.roof_stay` | PCQ |
| [98](CriticalLayers/RoofMotion.lean#L98) | theorem | `CriticalLayers.Station.Roof.common` | PCQ |
| [120](CriticalLayers/RoofMotion.lean#L120) | theorem | `CriticalLayers.Station.Roof.preserved` | PCQ |
| [126](CriticalLayers/RoofMotion.lean#L126) | theorem | `CriticalLayers.Station.Roof.paths` | PCQ |

### RoofSpectrum　自查询、不同标号、三轨计数与对称性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [21](CriticalLayers/RoofSpectrum.lean#L21) | theorem | `CriticalLayers.Station.Roof.pin_test` | PCQ |
| [38](CriticalLayers/RoofSpectrum.lean#L38) | theorem | `CriticalLayers.Station.Roof.diagonal` | PCQ |
| [46](CriticalLayers/RoofSpectrum.lean#L46) | theorem | `CriticalLayers.Station.Roof.off` | PCQ |
| [64](CriticalLayers/RoofSpectrum.lean#L64) | theorem | `CriticalLayers.Station.Roof.count_transfer` | PCQ |
| [71](CriticalLayers/RoofSpectrum.lean#L71) | theorem | `CriticalLayers.Station.Roof.tower` | PCQ |

### RoofFamily　任意划分和上墙状态的共同安放与求解

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/RoofFamily.lean#L17) | abbrev | `CriticalLayers.Station.Roof.Position` | — |
| [18](CriticalLayers/RoofFamily.lean#L18) | def | `CriticalLayers.Station.Roof.positions` | PCQ |
| [19](CriticalLayers/RoofFamily.lean#L19) | def | `CriticalLayers.Station.Roof.mark` | PCQ |
| [20](CriticalLayers/RoofFamily.lean#L20) | def | `CriticalLayers.Station.Roof.target` | PCQ |
| [23](CriticalLayers/RoofFamily.lean#L23) | theorem | `CriticalLayers.Station.Roof.mark_inj` | PCQ |
| [26](CriticalLayers/RoofFamily.lean#L26) | theorem | `CriticalLayers.Station.Roof.target_inj` | PCQ |
| [29](CriticalLayers/RoofFamily.lean#L29) | def | `CriticalLayers.Station.Roof.arrange` | PCQ |
| [32](CriticalLayers/RoofFamily.lean#L32) | theorem | `CriticalLayers.Station.Roof.arrange_ok` | PCQ |
| [36](CriticalLayers/RoofFamily.lean#L36) | def | `CriticalLayers.Station.Roof.network` | PCQ |
| [39](CriticalLayers/RoofFamily.lean#L39) | def | `CriticalLayers.Station.Roof.table` | PCQ |
| [42](CriticalLayers/RoofFamily.lean#L42) | def | `CriticalLayers.Station.Roof.compile` | PCQ |
| [44](CriticalLayers/RoofFamily.lean#L44) | def | `CriticalLayers.Station.Roof.make` | PCQ |
| [45](CriticalLayers/RoofFamily.lean#L45) | def | `CriticalLayers.Station.Roof.perm` | PCQ |
| [47](CriticalLayers/RoofFamily.lean#L47) | def | `CriticalLayers.Station.Roof.pins` | PCQ |
| [50](CriticalLayers/RoofFamily.lean#L50) | theorem | `CriticalLayers.Station.Roof.tower_fixed` | PCQ |
| [58](CriticalLayers/RoofFamily.lean#L58) | theorem | `CriticalLayers.Station.Roof.number` | PCQ |
| [69](CriticalLayers/RoofFamily.lean#L69) | def | `CriticalLayers.Station.Roof.truth` | — |
| [73](CriticalLayers/RoofFamily.lean#L73) | theorem | `CriticalLayers.Station.Roof.matrix` | PCQ |
| [99](CriticalLayers/RoofFamily.lean#L99) | theorem | `CriticalLayers.Station.Roof.solve` | PCQ |
| [114](CriticalLayers/RoofFamily.lean#L114) | theorem | `CriticalLayers.Station.Roof.global_field` | PCQ |

### TwoEvents　两个端点的独立性与精确消息数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/TwoEvents.lean#L18) | def | `CriticalLayers.Station.Roof.visible` | — |
| [20](CriticalLayers/TwoEvents.lean#L20) | theorem | `CriticalLayers.Station.Roof.elsewhere` | PCQ |
| [29](CriticalLayers/TwoEvents.lean#L29) | theorem | `CriticalLayers.Station.Roof.separate` | PCQ |
| [46](CriticalLayers/TwoEvents.lean#L46) | theorem | `CriticalLayers.Station.Roof.messages` | PCQ |
| [58](CriticalLayers/TwoEvents.lean#L58) | theorem | `CriticalLayers.Station.Roof.injective` | PCQ |
| [63](CriticalLayers/TwoEvents.lean#L63) | theorem | `CriticalLayers.Station.Roof.distinct` | PCQ |
| [72](CriticalLayers/TwoEvents.lean#L72) | theorem | `CriticalLayers.Station.Roof.simultaneous` | PCQ |
| [105](CriticalLayers/TwoEvents.lean#L105) | theorem | `CriticalLayers.FiltrationCode.full_exact` | PCQ |
| [121](CriticalLayers/TwoEvents.lean#L121) | theorem | `CriticalLayers.FiltrationCode.exact_costs` | PCQ |

### MarkedPacking　带固定标记的分组模型最少位置数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [10](CriticalLayers/MarkedPacking.lean#L10) | def | `CriticalLayers.Station.Capacity.MarkedUniversal` | — |
| [15](CriticalLayers/MarkedPacking.lean#L15) | theorem | `CriticalLayers.Station.Capacity.marked_upper` | PCQ |
| [21](CriticalLayers/MarkedPacking.lean#L21) | def | `CriticalLayers.Station.Capacity.subdeck` | PQ |
| [34](CriticalLayers/MarkedPacking.lean#L34) | theorem | `CriticalLayers.Station.Capacity.marked_lower` | PCQ |

## 全半径编码　数值表与最短整数

### SolverHeights　数值高度由距离场确定，含空谱与零半径

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/SolverHeights.lean#L19) | abbrev | `CriticalLayers.FiltrationCode.Solver.Answer` | — |
| [20](CriticalLayers/SolverHeights.lean#L20) | abbrev | `CriticalLayers.FiltrationCode.Solver.Table` | — |
| [21](CriticalLayers/SolverHeights.lean#L21) | abbrev | `CriticalLayers.FiltrationCode.Solver.Heights` | — |
| [23](CriticalLayers/SolverHeights.lean#L23) | def | `CriticalLayers.FiltrationCode.Solver.value` | PCQ |
| [27](CriticalLayers/SolverHeights.lean#L27) | def | `CriticalLayers.FiltrationCode.Solver.hit` | — |
| [31](CriticalLayers/SolverHeights.lean#L31) | def | `CriticalLayers.FiltrationCode.Solver.restore` | PCQ |
| [34](CriticalLayers/SolverHeights.lean#L34) | def | `CriticalLayers.FiltrationCode.Solver.heights` | PCQ |
| [38](CriticalLayers/SolverHeights.lean#L38) | theorem | `CriticalLayers.FiltrationCode.Solver.nonnegative` | PCQ |
| [43](CriticalLayers/SolverHeights.lean#L43) | theorem | `CriticalLayers.FiltrationCode.Solver.at_height` | PCQ |
| [51](CriticalLayers/SolverHeights.lean#L51) | theorem | `CriticalLayers.FiltrationCode.Solver.upper` | PCQ |
| [60](CriticalLayers/SolverHeights.lean#L60) | theorem | `CriticalLayers.FiltrationCode.Solver.recover_answer` | PCQ |
| [76](CriticalLayers/SolverHeights.lean#L76) | theorem | `CriticalLayers.FiltrationCode.Solver.above_iff` | PCQ |
| [92](CriticalLayers/SolverHeights.lean#L92) | theorem | `CriticalLayers.FiltrationCode.Solver.weak_height` | PCQ |
| [108](CriticalLayers/SolverHeights.lean#L108) | theorem | `CriticalLayers.FiltrationCode.Solver.height_unique` | PCQ |
| [118](CriticalLayers/SolverHeights.lean#L118) | def | `CriticalLayers.FiltrationCode.Solver.answers` | PCQ |
| [121](CriticalLayers/SolverHeights.lean#L121) | theorem | `CriticalLayers.FiltrationCode.Solver.same_heights` | PCQ |

### FiniteCode　扫描端点成功项，按严格代表合并

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/FiniteCode.lean#L18) | def | `CriticalLayers.FiltrationCode.Solver.least` | PCQ |
| [21](CriticalLayers/FiniteCode.lean#L21) | theorem | `CriticalLayers.FiltrationCode.Solver.least_eq` | PCQ |
| [31](CriticalLayers/FiniteCode.lean#L31) | def | `CriticalLayers.FiltrationCode.Solver.child` | PCQ |
| [34](CriticalLayers/FiniteCode.lean#L34) | def | `CriticalLayers.FiltrationCode.Solver.edge` | PCQ |
| [38](CriticalLayers/FiniteCode.lean#L38) | def | `CriticalLayers.FiltrationCode.Solver.links` | PCQ |
| [43](CriticalLayers/FiniteCode.lean#L43) | def | `CriticalLayers.FiltrationCode.Solver.buckets` | PCQ |
| [49](CriticalLayers/FiniteCode.lean#L49) | def | `CriticalLayers.FiltrationCode.Solver.joinLabels` | PCQ |
| [51](CriticalLayers/FiniteCode.lean#L51) | theorem | `CriticalLayers.FiltrationCode.Solver.nil_join` | PCQ |
| [54](CriticalLayers/FiniteCode.lean#L54) | theorem | `CriticalLayers.FiltrationCode.Solver.next_join` | PCQ |
| [60](CriticalLayers/FiniteCode.lean#L60) | theorem | `CriticalLayers.FiltrationCode.Solver.joins` | PCQ |
| [72](CriticalLayers/FiniteCode.lean#L72) | theorem | `CriticalLayers.FiltrationCode.Solver.no_extra` | PCQ |
| [94](CriticalLayers/FiniteCode.lean#L94) | structure | `CriticalLayers.FiltrationCode.Solver.Packet` | — |
| [98](CriticalLayers/FiniteCode.lean#L98) | def | `CriticalLayers.FiltrationCode.Solver.encode` | PCQ |
| [102](CriticalLayers/FiniteCode.lean#L102) | def | `CriticalLayers.FiltrationCode.Solver.bit` | PCQ |
| [106](CriticalLayers/FiniteCode.lean#L106) | def | `CriticalLayers.FiltrationCode.Solver.decode` | PCQ |
| [109](CriticalLayers/FiniteCode.lean#L109) | theorem | `CriticalLayers.FiltrationCode.Solver.event` | PCQ |

### FiniteCorrect　可执行合并与抽象划分一致

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [19](CriticalLayers/FiniteCorrect.lean#L19) | def | `CriticalLayers.FiltrationCode.Solver.Exact` | — |
| [22](CriticalLayers/FiniteCorrect.lean#L22) | theorem | `CriticalLayers.FiltrationCode.Solver.first_iff` | PCQ |
| [33](CriticalLayers/FiniteCorrect.lean#L33) | theorem | `CriticalLayers.FiltrationCode.Solver.child_eq` | PCQ |
| [43](CriticalLayers/FiniteCorrect.lean#L43) | theorem | `CriticalLayers.FiltrationCode.Solver.join_iff` | PCQ |
| [77](CriticalLayers/FiniteCorrect.lean#L77) | theorem | `CriticalLayers.FiltrationCode.Solver.canonical` | PCQ |
| [83](CriticalLayers/FiniteCorrect.lean#L83) | theorem | `CriticalLayers.FiltrationCode.Solver.bit_correct` | PCQ |
| [96](CriticalLayers/FiniteCorrect.lean#L96) | theorem | `CriticalLayers.FiltrationCode.Solver.roundtrip` | PCQ |
| [103](CriticalLayers/FiniteCorrect.lean#L103) | theorem | `CriticalLayers.FiltrationCode.Solver.program_roundtrip` | PCQ |
| [111](CriticalLayers/FiniteCorrect.lean#L111) | theorem | `CriticalLayers.FiltrationCode.Solver.interchange` | PCQ |

### GrowthStrings　首次出现次序与受限增长串唯一性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/GrowthStrings.lean#L12) | def | `CriticalLayers.FiltrationCode.Numbering.Growth` | — |
| [15](CriticalLayers/GrowthStrings.lean#L15) | def | `CriticalLayers.FiltrationCode.Numbering.tail` | — |
| [17](CriticalLayers/GrowthStrings.lean#L17) | def | `CriticalLayers.FiltrationCode.Numbering.cons` | P |
| [20](CriticalLayers/GrowthStrings.lean#L20) | theorem | `CriticalLayers.FiltrationCode.Numbering.growth_cons` | PCQ |
| [46](CriticalLayers/GrowthStrings.lean#L46) | theorem | `CriticalLayers.FiltrationCode.Numbering.cons_growth` | PCQ |
| [50](CriticalLayers/GrowthStrings.lean#L50) | theorem | `CriticalLayers.FiltrationCode.Numbering.growth_unique` | PCQ |
| [70](CriticalLayers/GrowthStrings.lean#L70) | def | `CriticalLayers.FiltrationCode.Numbering.leaders` | — |
| [73](CriticalLayers/GrowthStrings.lean#L73) | def | `CriticalLayers.FiltrationCode.Numbering.colours` | PCQ |
| [75](CriticalLayers/GrowthStrings.lean#L75) | theorem | `CriticalLayers.FiltrationCode.Numbering.leader` | PCQ |
| [78](CriticalLayers/GrowthStrings.lean#L78) | theorem | `CriticalLayers.FiltrationCode.Numbering.fixed` | PCQ |
| [81](CriticalLayers/GrowthStrings.lean#L81) | theorem | `CriticalLayers.FiltrationCode.Numbering.index_lt` | PCQ |
| [85](CriticalLayers/GrowthStrings.lean#L85) | theorem | `CriticalLayers.FiltrationCode.Numbering.colours_iff` | PCQ |
| [96](CriticalLayers/GrowthStrings.lean#L96) | theorem | `CriticalLayers.FiltrationCode.Numbering.colours_growth` | PCQ |
| [114](CriticalLayers/GrowthStrings.lean#L114) | theorem | `CriticalLayers.FiltrationCode.Numbering.renumber` | PCQ |

### BellRecursion　动态规划、排名与反排名

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [11](CriticalLayers/BellRecursion.lean#L11) | def | `CriticalLayers.FiltrationCode.Numbering.count` | — |
| [15](CriticalLayers/BellRecursion.lean#L15) | theorem | `CriticalLayers.FiltrationCode.Numbering.positive` | PCQ |
| [20](CriticalLayers/BellRecursion.lean#L20) | def | `CriticalLayers.FiltrationCode.Numbering.row` | P |
| [27](CriticalLayers/BellRecursion.lean#L27) | theorem | `CriticalLayers.FiltrationCode.Numbering.row_correct` | PCQ |
| [42](CriticalLayers/BellRecursion.lean#L42) | def | `CriticalLayers.FiltrationCode.Numbering.ways` | P |
| [44](CriticalLayers/BellRecursion.lean#L44) | theorem | `CriticalLayers.FiltrationCode.Numbering.ways_eq` | PCQ |
| [47](CriticalLayers/BellRecursion.lean#L47) | def | `CriticalLayers.FiltrationCode.Numbering.number` | P |
| [52](CriticalLayers/BellRecursion.lean#L52) | def | `CriticalLayers.FiltrationCode.Numbering.stringOf` | P |
| [59](CriticalLayers/BellRecursion.lean#L59) | theorem | `CriticalLayers.FiltrationCode.Numbering.small_index` | PCQ |
| [65](CriticalLayers/BellRecursion.lean#L65) | theorem | `CriticalLayers.FiltrationCode.Numbering.number_bound` | PCQ |
| [80](CriticalLayers/BellRecursion.lean#L80) | theorem | `CriticalLayers.FiltrationCode.Numbering.cons_tail` | PQ |
| [84](CriticalLayers/BellRecursion.lean#L84) | theorem | `CriticalLayers.FiltrationCode.Numbering.read_number` | PCQ |
| [103](CriticalLayers/BellRecursion.lean#L103) | theorem | `CriticalLayers.FiltrationCode.Numbering.write_number` | PCQ |

### BellRanking　计数等于 Bell 数，划分编号与标记位可逆

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/BellRanking.lean#L12) | def | `CriticalLayers.FiltrationCode.Numbering.index` | PCQ |
| [14](CriticalLayers/BellRanking.lean#L14) | def | `CriticalLayers.FiltrationCode.Numbering.labels` | PCQ |
| [17](CriticalLayers/BellRanking.lean#L17) | theorem | `CriticalLayers.FiltrationCode.Numbering.labels_eq` | PCQ |
| [21](CriticalLayers/BellRanking.lean#L21) | theorem | `CriticalLayers.FiltrationCode.Numbering.labels_index` | PCQ |
| [26](CriticalLayers/BellRanking.lean#L26) | theorem | `CriticalLayers.FiltrationCode.Numbering.index_labels` | PCQ |
| [30](CriticalLayers/BellRanking.lean#L30) | theorem | `CriticalLayers.FiltrationCode.Numbering.count_bell` | PCQ |
| [53](CriticalLayers/BellRanking.lean#L53) | theorem | `CriticalLayers.FiltrationCode.Numbering.bell_algorithm` | PCQ |
| [55](CriticalLayers/BellRanking.lean#L55) | theorem | `CriticalLayers.FiltrationCode.Numbering.index_lt_bell` | PCQ |
| [59](CriticalLayers/BellRanking.lean#L59) | def | `CriticalLayers.FiltrationCode.Numbering.flagsNumber` | P |
| [63](CriticalLayers/BellRanking.lean#L63) | theorem | `CriticalLayers.FiltrationCode.Numbering.flags_bound` | PCQ |
| [71](CriticalLayers/BellRanking.lean#L71) | theorem | `CriticalLayers.FiltrationCode.Numbering.flags_read` | PCQ |
| [87](CriticalLayers/BellRanking.lean#L87) | def | `CriticalLayers.FiltrationCode.Numbering.serial` | PCQ |
| [89](CriticalLayers/BellRanking.lean#L89) | def | `CriticalLayers.FiltrationCode.Numbering.prepend` | PCQ |
| [93](CriticalLayers/BellRanking.lean#L93) | def | `CriticalLayers.FiltrationCode.Numbering.digits` | PCQ |
| [100](CriticalLayers/BellRanking.lean#L100) | theorem | `CriticalLayers.FiltrationCode.Numbering.digits_correct` | PCQ |
| [110](CriticalLayers/BellRanking.lean#L110) | def | `CriticalLayers.FiltrationCode.Numbering.labelData` | PCQ |
| [114](CriticalLayers/BellRanking.lean#L114) | def | `CriticalLayers.FiltrationCode.Numbering.lookupNames` | PCQ |
| [116](CriticalLayers/BellRanking.lean#L116) | theorem | `CriticalLayers.FiltrationCode.Numbering.lookup_correct` | PCQ |
| [121](CriticalLayers/BellRanking.lean#L121) | def | `CriticalLayers.FiltrationCode.Numbering.packet` | PCQ |
| [124](CriticalLayers/BellRanking.lean#L124) | theorem | `CriticalLayers.FiltrationCode.Numbering.serial_bound` | PCQ |
| [131](CriticalLayers/BellRanking.lean#L131) | theorem | `CriticalLayers.FiltrationCode.Numbering.packet_serial` | PCQ |

### OptimalCodec　最小整数位数和跨程序的整数编解码

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [21](CriticalLayers/OptimalCodec.lean#L21) | def | `CriticalLayers.FiltrationCode.Solver.width` | — |
| [23](CriticalLayers/OptimalCodec.lean#L23) | theorem | `CriticalLayers.FiltrationCode.Solver.width_iff` | PCQ |
| [32](CriticalLayers/OptimalCodec.lean#L32) | def | `CriticalLayers.FiltrationCode.Solver.offWidth` | P |
| [33](CriticalLayers/OptimalCodec.lean#L33) | def | `CriticalLayers.FiltrationCode.Solver.fullWidth` | P |
| [35](CriticalLayers/OptimalCodec.lean#L35) | theorem | `CriticalLayers.FiltrationCode.Solver.off_width` | PCQ |
| [38](CriticalLayers/OptimalCodec.lean#L38) | theorem | `CriticalLayers.FiltrationCode.Solver.full_width` | PCQ |
| [61](CriticalLayers/OptimalCodec.lean#L61) | theorem | `CriticalLayers.FiltrationCode.Solver.minimal` | PCQ |
| [67](CriticalLayers/OptimalCodec.lean#L67) | def | `CriticalLayers.FiltrationCode.Solver.sendOff` | PCQ |
| [68](CriticalLayers/OptimalCodec.lean#L68) | def | `CriticalLayers.FiltrationCode.Solver.send` | PCQ |
| [69](CriticalLayers/OptimalCodec.lean#L69) | def | `CriticalLayers.FiltrationCode.Solver.packetOff` | PCQ |
| [70](CriticalLayers/OptimalCodec.lean#L70) | def | `CriticalLayers.FiltrationCode.Solver.readOff` | PCQ |
| [71](CriticalLayers/OptimalCodec.lean#L71) | def | `CriticalLayers.FiltrationCode.Solver.read` | PCQ |
| [73](CriticalLayers/OptimalCodec.lean#L73) | theorem | `CriticalLayers.FiltrationCode.Solver.transport` | PCQ |
| [100](CriticalLayers/OptimalCodec.lean#L100) | theorem | `CriticalLayers.FiltrationCode.Solver.solver_codec` | PCQ |

### TableRecovery　仅给高度表时任意解码器的最小代价

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/TableRecovery.lean#L13) | theorem | `CriticalLayers.FiltrationCode.off_exact_all` | PCQ |
| [39](CriticalLayers/TableRecovery.lean#L39) | def | `CriticalLayers.FiltrationCode.Solver.TableRecovery` | PCQ |
| [45](CriticalLayers/TableRecovery.lean#L45) | def | `CriticalLayers.FiltrationCode.Solver.alphabetSize` | PCQ |
| [48](CriticalLayers/TableRecovery.lean#L48) | theorem | `CriticalLayers.FiltrationCode.Solver.table_upper` | PCQ |
| [60](CriticalLayers/TableRecovery.lean#L60) | def | `CriticalLayers.FiltrationCode.Solver.roofTable` | PCQ |
| [62](CriticalLayers/TableRecovery.lean#L62) | def | `CriticalLayers.FiltrationCode.Solver.fixedHeights` | PCQ |
| [64](CriticalLayers/TableRecovery.lean#L64) | theorem | `CriticalLayers.FiltrationCode.Solver.fixed_heights` | PCQ |
| [72](CriticalLayers/TableRecovery.lean#L72) | theorem | `CriticalLayers.FiltrationCode.Solver.roof_labels` | PCQ |
| [83](CriticalLayers/TableRecovery.lean#L83) | theorem | `CriticalLayers.FiltrationCode.Solver.roof_bits` | PCQ |
| [90](CriticalLayers/TableRecovery.lean#L90) | theorem | `CriticalLayers.FiltrationCode.Solver.table_lower` | PCQ |
| [115](CriticalLayers/TableRecovery.lean#L115) | theorem | `CriticalLayers.FiltrationCode.Solver.table_exact` | PCQ |
| [119](CriticalLayers/TableRecovery.lean#L119) | theorem | `CriticalLayers.FiltrationCode.Solver.same_cost` | PCQ |
| [126](CriticalLayers/TableRecovery.lean#L126) | theorem | `CriticalLayers.FiltrationCode.Solver.widths` | PCQ |

## 指定高度表　路径谱的可实现性

### Profile　可行性与同场实现的原始集合

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [11](CriticalLayers/Profile.lean#L11) | abbrev | `CriticalLayers.Profile.Matrix` | — |
| [12](CriticalLayers/Profile.lean#L12) | abbrev | `CriticalLayers.Profile.Bits` | — |
| [14](CriticalLayers/Profile.lean#L14) | def | `CriticalLayers.Profile.within` | — |
| [17](CriticalLayers/Profile.lean#L17) | def | `CriticalLayers.Profile.link` | — |
| [22](CriticalLayers/Profile.lean#L22) | structure | `CriticalLayers.Profile.Coherent` | — |
| [26](CriticalLayers/Profile.lean#L26) | def | `CriticalLayers.Profile.Realizes` | — |
| [34](CriticalLayers/Profile.lean#L34) | theorem | `CriticalLayers.Profile.within.le` | PCQ |
| [38](CriticalLayers/Profile.lean#L38) | theorem | `CriticalLayers.Profile.within.down` | PCQ |
| [42](CriticalLayers/Profile.lean#L42) | theorem | `CriticalLayers.Profile.link.le` | PCQ |
| [45](CriticalLayers/Profile.lean#L45) | theorem | `CriticalLayers.Profile.Coherent.source` | — |
| [48](CriticalLayers/Profile.lean#L48) | theorem | `CriticalLayers.Profile.Realizes.necessary` | PCQ |
| [57](CriticalLayers/Profile.lean#L57) | structure | `CriticalLayers.Profile.Scale` | — |
| [62](CriticalLayers/Profile.lean#L62) | theorem | `CriticalLayers.Profile.scale_exists` | PCQ |
| [72](CriticalLayers/Profile.lean#L72) | def | `CriticalLayers.Profile.lift` | P |
| [76](CriticalLayers/Profile.lean#L76) | theorem | `CriticalLayers.Profile.lift_zero` | P |
| [79](CriticalLayers/Profile.lean#L79) | theorem | `CriticalLayers.Profile.lift_succ` | P |
| [81](CriticalLayers/Profile.lean#L81) | def | `CriticalLayers.Profile.pinAt` | P |
| [84](CriticalLayers/Profile.lean#L84) | def | `CriticalLayers.Profile.pins` | P |
| [86](CriticalLayers/Profile.lean#L86) | theorem | `CriticalLayers.Profile.distinct` | PCQ |
| [93](CriticalLayers/Profile.lean#L93) | def | `CriticalLayers.Profile.space` | P |
| [101](CriticalLayers/Profile.lean#L101) | theorem | `CriticalLayers.Profile.bounded` | P |

### ProfileGrid　同一组墙、共同内部与距离场

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/ProfileGrid.lean#L14) | def | `CriticalLayers.Profile.cuts` | — |
| [19](CriticalLayers/ProfileGrid.lean#L19) | theorem | `CriticalLayers.Profile.recorded` | PQ |
| [24](CriticalLayers/ProfileGrid.lean#L24) | theorem | `CriticalLayers.Profile.copy_upper` | PCQ |
| [29](CriticalLayers/ProfileGrid.lean#L29) | theorem | `CriticalLayers.Profile.grid` | PCQ |
| [45](CriticalLayers/ProfileGrid.lean#L45) | theorem | `CriticalLayers.Profile.move_up` | PCQ |
| [52](CriticalLayers/ProfileGrid.lean#L52) | theorem | `CriticalLayers.Profile.transfer` | PCQ |
| [65](CriticalLayers/ProfileGrid.lean#L65) | theorem | `CriticalLayers.Profile.common` | PCQ |
| [69](CriticalLayers/ProfileGrid.lean#L69) | theorem | `CriticalLayers.Profile.common_field` | PCQ |

### ProfilePaths　自查询判据与经过纵窗的折线路径

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/ProfilePaths.lean#L14) | theorem | `CriticalLayers.Profile.pin_safe` | PCQ |
| [40](CriticalLayers/ProfilePaths.lean#L40) | theorem | `CriticalLayers.Profile.pin_iff` | PCQ |
| [52](CriticalLayers/ProfilePaths.lean#L52) | theorem | `CriticalLayers.Profile.vertical` | PCQ |
| [79](CriticalLayers/ProfilePaths.lean#L79) | def | `CriticalLayers.Profile.crossing` | P |
| [83](CriticalLayers/ProfilePaths.lean#L83) | theorem | `CriticalLayers.Profile.crossing_comm` | PQ |
| [86](CriticalLayers/ProfilePaths.lean#L86) | theorem | `CriticalLayers.Profile.arm` | PCQ |
| [129](CriticalLayers/ProfilePaths.lean#L129) | theorem | `CriticalLayers.Profile.path` | PCQ |

### ProfileRealization　任意连续路径的逆向排除与一般网格实现

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/ProfileRealization.lean#L14) | theorem | `CriticalLayers.Profile.colour` | PCQ |
| [17](CriticalLayers/ProfileRealization.lean#L17) | def | `CriticalLayers.Profile.together` | — |
| [20](CriticalLayers/ProfileRealization.lean#L20) | theorem | `CriticalLayers.Profile.cooccur` | PCQ |
| [39](CriticalLayers/ProfileRealization.lean#L39) | theorem | `CriticalLayers.Profile.necessary` | PCQ |
| [64](CriticalLayers/ProfileRealization.lean#L64) | theorem | `CriticalLayers.Profile.realizes` | PCQ |
| [70](CriticalLayers/ProfileRealization.lean#L70) | theorem | `CriticalLayers.Profile.universal` | PCQ |

### ProfileOrder　消去连续半径，改用有限的端点序

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/ProfileOrder.lean#L13) | def | `CriticalLayers.Profile.below` | — |
| [16](CriticalLayers/ProfileOrder.lean#L16) | def | `CriticalLayers.Profile.Tests` | — |
| [23](CriticalLayers/ProfileOrder.lean#L23) | theorem | `CriticalLayers.Profile.below_total` | PCQ |
| [26](CriticalLayers/ProfileOrder.lean#L26) | theorem | `CriticalLayers.Profile.below_imp` | PCQ |
| [30](CriticalLayers/ProfileOrder.lean#L30) | theorem | `CriticalLayers.Profile.below_iff` | PCQ |
| [46](CriticalLayers/ProfileOrder.lean#L46) | theorem | `CriticalLayers.Profile.tests_iff` | PCQ |
| [65](CriticalLayers/ProfileOrder.lean#L65) | theorem | `CriticalLayers.Profile.feasible_iff` | PCQ |
| [70](CriticalLayers/ProfileOrder.lean#L70) | theorem | `CriticalLayers.Profile.realizes_iff` | PCQ |

### ProfileReadout　把一般路径谱与规范的求解器报告互译

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/ProfileReadout.lean#L18) | def | `CriticalLayers.Profile.sound` | PCQ |
| [20](CriticalLayers/ProfileReadout.lean#L20) | def | `CriticalLayers.Profile.flagsOf` | — |
| [22](CriticalLayers/ProfileReadout.lean#L22) | def | `CriticalLayers.Profile.actual` | PCQ |
| [25](CriticalLayers/ProfileReadout.lean#L25) | def | `CriticalLayers.Profile.Valid` | PCQ |
| [28](CriticalLayers/ProfileReadout.lean#L28) | theorem | `CriticalLayers.Profile.rat_nonneg` | PCQ |
| [32](CriticalLayers/ProfileReadout.lean#L32) | theorem | `CriticalLayers.Profile.rat_equal` | PCQ |
| [37](CriticalLayers/ProfileReadout.lean#L37) | theorem | `CriticalLayers.Profile.rat_below` | PCQ |
| [41](CriticalLayers/ProfileReadout.lean#L41) | theorem | `CriticalLayers.Profile.lift_tests` | PCQ |
| [44](CriticalLayers/ProfileReadout.lean#L44) | theorem | `CriticalLayers.Profile.readout_iff` | PCQ |
| [92](CriticalLayers/ProfileReadout.lean#L92) | theorem | `CriticalLayers.Profile.table_iff` | PCQ |
| [100](CriticalLayers/ProfileReadout.lean#L100) | theorem | `CriticalLayers.Profile.actual_nonneg` | PCQ |
| [103](CriticalLayers/ProfileReadout.lean#L103) | theorem | `CriticalLayers.Profile.valid_of_exact` | PCQ |

### ProfileCheck　可执行的判定及任意合格表的通用往返

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [18](CriticalLayers/ProfileCheck.lean#L18) | def | `CriticalLayers.Profile.testOrder` | PCQ |
| [21](CriticalLayers/ProfileCheck.lean#L21) | def | `CriticalLayers.Profile.check` | PCQ |
| [27](CriticalLayers/ProfileCheck.lean#L27) | theorem | `CriticalLayers.Profile.order_iff` | PCQ |
| [31](CriticalLayers/ProfileCheck.lean#L31) | theorem | `CriticalLayers.Profile.check_iff` | PCQ |
| [40](CriticalLayers/ProfileCheck.lean#L40) | theorem | `CriticalLayers.Profile.check_program` | PCQ |
| [45](CriticalLayers/ProfileCheck.lean#L45) | theorem | `CriticalLayers.Profile.realize_checked` | PCQ |
| [54](CriticalLayers/ProfileCheck.lean#L54) | theorem | `CriticalLayers.Profile.exact_test` | PCQ |
| [61](CriticalLayers/ProfileCheck.lean#L61) | theorem | `CriticalLayers.Profile.checked_codec` | PCQ |

## 指定高度表　独立选择和精确消息数

### LocalDeck　依赖索引的有限乘积及事件去重

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/LocalDeck.lean#L12) | def | `CriticalLayers.Profile.via` | PQ |
| [18](CriticalLayers/LocalDeck.lean#L18) | def | `CriticalLayers.Profile.single` | P |
| [21](CriticalLayers/LocalDeck.lean#L21) | abbrev | `CriticalLayers.Profile.Sections` | — |
| [25](CriticalLayers/LocalDeck.lean#L25) | def | `CriticalLayers.Profile.attach` | P |
| [29](CriticalLayers/LocalDeck.lean#L29) | def | `CriticalLayers.Profile.splitSection` | — |
| [32](CriticalLayers/LocalDeck.lean#L32) | theorem | `CriticalLayers.Profile.split_attach` | PQ |
| [40](CriticalLayers/LocalDeck.lean#L40) | theorem | `CriticalLayers.Profile.attach_split` | PQ |
| [47](CriticalLayers/LocalDeck.lean#L47) | theorem | `CriticalLayers.Profile.bundle` | PCQ |
| [63](CriticalLayers/LocalDeck.lean#L63) | def | `CriticalLayers.Profile.uniqueList` | P |
| [68](CriticalLayers/LocalDeck.lean#L68) | theorem | `CriticalLayers.Profile.unique_mem` | PCQ |
| [76](CriticalLayers/LocalDeck.lean#L76) | theorem | `CriticalLayers.Profile.unique_nodup` | P |

### LocalSelection　子类代表上的部分等价关系

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [11](CriticalLayers/LocalSelection.lean#L11) | structure | `CriticalLayers.Profile.Selection` | — |
| [20](CriticalLayers/LocalSelection.lean#L20) | theorem | `CriticalLayers.Profile.Selection.ext` | PQ |
| [24](CriticalLayers/LocalSelection.lean#L24) | theorem | `CriticalLayers.Profile.Selection.loop` | — |
| [28](CriticalLayers/LocalSelection.lean#L28) | def | `CriticalLayers.Profile.Selection.whereIn` | PCQ |
| [31](CriticalLayers/LocalSelection.lean#L31) | theorem | `CriticalLayers.Profile.Selection.where_get` | PCQ |
| [34](CriticalLayers/LocalSelection.lean#L34) | def | `CriticalLayers.Profile.Selection.fromPartition` | PCQ |
| [41](CriticalLayers/LocalSelection.lean#L41) | def | `CriticalLayers.Profile.Selection.extract` | PCQ |
| [45](CriticalLayers/LocalSelection.lean#L45) | theorem | `CriticalLayers.Profile.Selection.to_from` | PCQ |
| [58](CriticalLayers/LocalSelection.lean#L58) | theorem | `CriticalLayers.Profile.Selection.from_to` | PCQ |
| [70](CriticalLayers/LocalSelection.lean#L70) | theorem | `CriticalLayers.Profile.Selection.mandatory` | PCQ |

### LocalFactor　代表在场或缺席的互逆分解与计数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [11](CriticalLayers/LocalFactor.lean#L11) | def | `CriticalLayers.Profile.factor` | PCQ |
| [18](CriticalLayers/LocalFactor.lean#L18) | def | `CriticalLayers.Profile.Selection.relax` | — |
| [25](CriticalLayers/LocalFactor.lean#L25) | def | `CriticalLayers.Profile.Selection.skip` | PCQ |
| [36](CriticalLayers/LocalFactor.lean#L36) | def | `CriticalLayers.Profile.Selection.takeHead` | P |
| [47](CriticalLayers/LocalFactor.lean#L47) | def | `CriticalLayers.Profile.Selection.dropHead` | PCQ |
| [64](CriticalLayers/LocalFactor.lean#L64) | def | `CriticalLayers.Profile.Selection.separate` | PCQ |
| [68](CriticalLayers/LocalFactor.lean#L68) | theorem | `CriticalLayers.Profile.Selection.merge_split` | PCQ |
| [73](CriticalLayers/LocalFactor.lean#L73) | theorem | `CriticalLayers.Profile.Selection.split_merge` | PCQ |
| [91](CriticalLayers/LocalFactor.lean#L91) | theorem | `CriticalLayers.Profile.Selection.capacity` | PCQ |

### HeightClasses　数值高度可行性与严格、弱类最小代表

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/HeightClasses.lean#L12) | structure | `CriticalLayers.Profile.Good` | — |
| [19](CriticalLayers/HeightClasses.lean#L19) | theorem | `CriticalLayers.Profile.Good.exists_bits` | PCQ |
| [42](CriticalLayers/HeightClasses.lean#L42) | theorem | `CriticalLayers.Profile.Good.diagonal` | PCQ |
| [47](CriticalLayers/HeightClasses.lean#L47) | theorem | `CriticalLayers.Profile.Good.step` | PCQ |
| [51](CriticalLayers/HeightClasses.lean#L51) | theorem | `CriticalLayers.Profile.Good.step_lt` | PCQ |
| [55](CriticalLayers/HeightClasses.lean#L55) | def | `CriticalLayers.Profile.Good.weak` | PCQ |
| [66](CriticalLayers/HeightClasses.lean#L66) | def | `CriticalLayers.Profile.Good.strict` | PCQ |
| [81](CriticalLayers/HeightClasses.lean#L81) | def | `CriticalLayers.Profile.parent` | PCQ |
| [84](CriticalLayers/HeightClasses.lean#L84) | def | `CriticalLayers.Profile.leaderAt` | PCQ |
| [88](CriticalLayers/HeightClasses.lean#L88) | theorem | `CriticalLayers.Profile.Good.parent_eq` | PCQ |
| [93](CriticalLayers/HeightClasses.lean#L93) | theorem | `CriticalLayers.Profile.Good.leader_eq` | PCQ |
| [98](CriticalLayers/HeightClasses.lean#L98) | theorem | `CriticalLayers.Profile.Good.parents` | PCQ |
| [104](CriticalLayers/HeightClasses.lean#L104) | theorem | `CriticalLayers.Profile.Good.leaders` | PCQ |
| [110](CriticalLayers/HeightClasses.lean#L110) | theorem | `CriticalLayers.Profile.Good.own` | PCQ |
| [116](CriticalLayers/HeightClasses.lean#L116) | theorem | `CriticalLayers.Profile.Good.fixed` | PCQ |
| [120](CriticalLayers/HeightClasses.lean#L120) | theorem | `CriticalLayers.Profile.Good.same_parent` | PCQ |
| [126](CriticalLayers/HeightClasses.lean#L126) | theorem | `CriticalLayers.Profile.Good.above` | PCQ |

### HeightEvents　候选高度与所属弱类组成事件，计算各因子

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/HeightEvents.lean#L15) | def | `CriticalLayers.Profile.node` | PCQ |
| [17](CriticalLayers/HeightEvents.lean#L17) | def | `CriticalLayers.Profile.events` | PCQ |
| [20](CriticalLayers/HeightEvents.lean#L20) | def | `CriticalLayers.Profile.children` | PCQ |
| [24](CriticalLayers/HeightEvents.lean#L24) | def | `CriticalLayers.Profile.optional` | PCQ |
| [27](CriticalLayers/HeightEvents.lean#L27) | abbrev | `CriticalLayers.Profile.Options` | PCQ |
| [30](CriticalLayers/HeightEvents.lean#L30) | abbrev | `CriticalLayers.Profile.Schedule` | PCQ |
| [32](CriticalLayers/HeightEvents.lean#L32) | def | `CriticalLayers.Profile.localCount` | PCQ |
| [35](CriticalLayers/HeightEvents.lean#L35) | def | `CriticalLayers.Profile.cost` | PCQ |
| [39](CriticalLayers/HeightEvents.lean#L39) | theorem | `CriticalLayers.Profile.in_events` | PCQ |
| [44](CriticalLayers/HeightEvents.lean#L44) | theorem | `CriticalLayers.Profile.event_origin` | PCQ |
| [49](CriticalLayers/HeightEvents.lean#L49) | theorem | `CriticalLayers.Profile.mem_child` | PCQ |
| [54](CriticalLayers/HeightEvents.lean#L54) | theorem | `CriticalLayers.Profile.mem_optional` | PCQ |
| [58](CriticalLayers/HeightEvents.lean#L58) | theorem | `CriticalLayers.Profile.Good.child` | PCQ |
| [63](CriticalLayers/HeightEvents.lean#L63) | theorem | `CriticalLayers.Profile.Good.living` | PCQ |
| [72](CriticalLayers/HeightEvents.lean#L72) | theorem | `CriticalLayers.Profile.options_count` | PCQ |
| [78](CriticalLayers/HeightEvents.lean#L78) | theorem | `CriticalLayers.Profile.product_count` | PCQ |

### HeightDecode　从每一事件的选择组装全表

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/HeightDecode.lean#L14) | def | `CriticalLayers.Profile.on` | PCQ |
| [19](CriticalLayers/HeightDecode.lean#L19) | def | `CriticalLayers.Profile.combine` | PCQ |
| [23](CriticalLayers/HeightDecode.lean#L23) | theorem | `CriticalLayers.Profile.at_event` | PCQ |
| [28](CriticalLayers/HeightDecode.lean#L28) | theorem | `CriticalLayers.Profile.test_bit` | PCQ |
| [31](CriticalLayers/HeightDecode.lean#L31) | theorem | `CriticalLayers.Profile.own_link` | PCQ |
| [39](CriticalLayers/HeightDecode.lean#L39) | theorem | `CriticalLayers.Profile.local_link` | PCQ |
| [53](CriticalLayers/HeightDecode.lean#L53) | theorem | `CriticalLayers.Profile.combine_valid` | PCQ |
| [83](CriticalLayers/HeightDecode.lean#L83) | def | `CriticalLayers.Profile.Standard` | — |
| [86](CriticalLayers/HeightDecode.lean#L86) | theorem | `CriticalLayers.Profile.combine_standard` | PCQ |

### HeightEncode　把全表限制到各事件，两个方向互逆

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/HeightEncode.lean#L14) | abbrev | `CriticalLayers.Profile.Completion` | — |
| [20](CriticalLayers/HeightEncode.lean#L20) | theorem | `CriticalLayers.Profile.nonnegative_event` | PCQ |
| [25](CriticalLayers/HeightEncode.lean#L25) | def | `CriticalLayers.Profile.separateAt` | PCQ |
| [45](CriticalLayers/HeightEncode.lean#L45) | theorem | `CriticalLayers.Profile.from_children` | PCQ |
| [56](CriticalLayers/HeightEncode.lean#L56) | theorem | `CriticalLayers.Profile.combine_separate` | PCQ |
| [70](CriticalLayers/HeightEncode.lean#L70) | theorem | `CriticalLayers.Profile.separate_combine` | PCQ |
| [98](CriticalLayers/HeightEncode.lean#L98) | theorem | `CriticalLayers.Profile.completion_count` | PCQ |

### HeightCost　同一场与同一组针上固定高度表的最少消息数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/HeightCost.lean#L16) | def | `CriticalLayers.Profile.fill` | — |
| [20](CriticalLayers/HeightCost.lean#L20) | theorem | `CriticalLayers.Profile.fill_standard` | PCQ |
| [40](CriticalLayers/HeightCost.lean#L40) | def | `CriticalLayers.Profile.CanRecover` | — |
| [44](CriticalLayers/HeightCost.lean#L44) | def | `CriticalLayers.Profile.CanQuery` | — |
| [53](CriticalLayers/HeightCost.lean#L53) | theorem | `CriticalLayers.Profile.recover_iff` | PCQ |
| [81](CriticalLayers/HeightCost.lean#L81) | theorem | `CriticalLayers.Profile.query_iff` | PCQ |
| [106](CriticalLayers/HeightCost.lean#L106) | theorem | `CriticalLayers.Profile.sharp` | PCQ |
| [118](CriticalLayers/HeightCost.lean#L118) | theorem | `CriticalLayers.Profile.bound` | PCQ |

### HeightAlgorithm　动态规划与有理数向有序域传递计数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/HeightAlgorithm.lean#L15) | def | `CriticalLayers.Profile.accumulate` | P |
| [21](CriticalLayers/HeightAlgorithm.lean#L21) | theorem | `CriticalLayers.Profile.accumulate_eq` | PCQ |
| [38](CriticalLayers/HeightAlgorithm.lean#L38) | def | `CriticalLayers.Profile.factorDP` | P |
| [40](CriticalLayers/HeightAlgorithm.lean#L40) | theorem | `CriticalLayers.Profile.factorDP_eq` | PCQ |
| [43](CriticalLayers/HeightAlgorithm.lean#L43) | def | `CriticalLayers.Profile.childCount` | PCQ |
| [46](CriticalLayers/HeightAlgorithm.lean#L46) | def | `CriticalLayers.Profile.messages` | PCQ |
| [50](CriticalLayers/HeightAlgorithm.lean#L50) | theorem | `CriticalLayers.Profile.messages_eq` | PCQ |
| [56](CriticalLayers/HeightAlgorithm.lean#L56) | theorem | `CriticalLayers.Profile.sharp_width` | PCQ |
| [60](CriticalLayers/HeightAlgorithm.lean#L60) | def | `CriticalLayers.Profile.checkHeight` | PCQ |
| [63](CriticalLayers/HeightAlgorithm.lean#L63) | theorem | `CriticalLayers.Profile.checked_height` | PCQ |
| [80](CriticalLayers/HeightAlgorithm.lean#L80) | def | `CriticalLayers.Profile.embed` | — |
| [86](CriticalLayers/HeightAlgorithm.lean#L86) | theorem | `CriticalLayers.Profile.embed_good` | PCQ |
| [94](CriticalLayers/HeightAlgorithm.lean#L94) | theorem | `CriticalLayers.Profile.embed_bits` | PCQ |
| [99](CriticalLayers/HeightAlgorithm.lean#L99) | theorem | `CriticalLayers.Profile.embed_cost` | PCQ |

## 指定高度表　实际最优编号

### LocalWord　局部的可选代表、编号与恢复

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [13](CriticalLayers/LocalWord.lean#L13) | def | `CriticalLayers.Profile.Matches` | — |
| [16](CriticalLayers/LocalWord.lean#L16) | def | `CriticalLayers.Profile.activeNames` | PCQ |
| [19](CriticalLayers/LocalWord.lean#L19) | def | `CriticalLayers.Profile.fixedRead` | PCQ |
| [27](CriticalLayers/LocalWord.lean#L27) | theorem | `CriticalLayers.Profile.active_eq` | PCQ |
| [32](CriticalLayers/LocalWord.lean#L32) | theorem | `CriticalLayers.Profile.fixed_iff` | PCQ |
| [49](CriticalLayers/LocalWord.lean#L49) | def | `CriticalLayers.Profile.localRank` | PCQ |
| [55](CriticalLayers/LocalWord.lean#L55) | structure | `CriticalLayers.Profile.Word` | — |
| [59](CriticalLayers/LocalWord.lean#L59) | def | `CriticalLayers.Profile.localRead` | PCQ |
| [66](CriticalLayers/LocalWord.lean#L66) | def | `CriticalLayers.Profile.Word.related` | PCQ |
| [68](CriticalLayers/LocalWord.lean#L68) | theorem | `CriticalLayers.Profile.local_correct` | PCQ |

### MixedRadix　混合进位与编号范围占满

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [12](CriticalLayers/MixedRadix.lean#L12) | def | `CriticalLayers.Profile.mix` | — |
| [16](CriticalLayers/MixedRadix.lean#L16) | def | `CriticalLayers.Profile.unmix` | — |
| [20](CriticalLayers/MixedRadix.lean#L20) | theorem | `CriticalLayers.Profile.mix_lt` | PCQ |
| [31](CriticalLayers/MixedRadix.lean#L31) | theorem | `CriticalLayers.Profile.unmix_mix` | PCQ |
| [46](CriticalLayers/MixedRadix.lean#L46) | theorem | `CriticalLayers.Profile.fills_alphabet` | PCQ |

### AdaptiveCode　按高度表的实际编号和顺序反编号

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/AdaptiveCode.lean#L14) | def | `CriticalLayers.Profile.atChild` | PCQ |
| [18](CriticalLayers/AdaptiveCode.lean#L18) | def | `CriticalLayers.Profile.digitOf` | PCQ |
| [24](CriticalLayers/AdaptiveCode.lean#L24) | def | `CriticalLayers.Profile.rank` | PCQ |
| [27](CriticalLayers/AdaptiveCode.lean#L27) | def | `CriticalLayers.Profile.wordOf` | PCQ |
| [31](CriticalLayers/AdaptiveCode.lean#L31) | abbrev | `CriticalLayers.Profile.Words` | — |
| [35](CriticalLayers/AdaptiveCode.lean#L35) | def | `CriticalLayers.Profile.readWords` | PCQ |
| [43](CriticalLayers/AdaptiveCode.lean#L43) | def | `CriticalLayers.Profile.expand` | PCQ |
| [47](CriticalLayers/AdaptiveCode.lean#L47) | theorem | `CriticalLayers.Profile.readWords_eq` | PCQ |
| [65](CriticalLayers/AdaptiveCode.lean#L65) | theorem | `CriticalLayers.Profile.expand_eq` | PCQ |
| [69](CriticalLayers/AdaptiveCode.lean#L69) | def | `CriticalLayers.Profile.lookup` | — |
| [73](CriticalLayers/AdaptiveCode.lean#L73) | def | `CriticalLayers.Profile.extractBit` | PCQ |
| [76](CriticalLayers/AdaptiveCode.lean#L76) | def | `CriticalLayers.Profile.unrank` | PCQ |
| [81](CriticalLayers/AdaptiveCode.lean#L81) | theorem | `CriticalLayers.Profile.lookup_map` | P |
| [91](CriticalLayers/AdaptiveCode.lean#L91) | theorem | `CriticalLayers.Profile.digit_correct` | PCQ |
| [100](CriticalLayers/AdaptiveCode.lean#L100) | theorem | `CriticalLayers.Profile.smaller` | PCQ |
| [104](CriticalLayers/AdaptiveCode.lean#L104) | theorem | `CriticalLayers.Profile.round_trip` | PCQ |

### AdaptiveCorrect　每个合法编号都有效，两个方向往返

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/AdaptiveCorrect.lean#L16) | theorem | `CriticalLayers.Profile.unchanged` | Q |
| [23](CriticalLayers/AdaptiveCorrect.lean#L23) | theorem | `CriticalLayers.Profile.full_range` | PCQ |
| [42](CriticalLayers/AdaptiveCorrect.lean#L42) | def | `CriticalLayers.Profile.sendLocal` | PCQ |
| [45](CriticalLayers/AdaptiveCorrect.lean#L45) | def | `CriticalLayers.Profile.reportAt` | PCQ |
| [48](CriticalLayers/AdaptiveCorrect.lean#L48) | def | `CriticalLayers.Profile.readLocal` | PCQ |
| [53](CriticalLayers/AdaptiveCorrect.lean#L53) | theorem | `CriticalLayers.Profile.table_properties` | PCQ |
| [60](CriticalLayers/AdaptiveCorrect.lean#L60) | theorem | `CriticalLayers.Profile.local_codec` | PCQ |
| [72](CriticalLayers/AdaptiveCorrect.lean#L72) | theorem | `CriticalLayers.Profile.report_eq` | PCQ |
| [85](CriticalLayers/AdaptiveCorrect.lean#L85) | theorem | `CriticalLayers.Profile.local_inverse` | PCQ |
| [98](CriticalLayers/AdaptiveCorrect.lean#L98) | theorem | `CriticalLayers.Profile.local_program` | PCQ |

### AdaptiveTheorem　可执行最小位数、统一几何族及读取定理

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/AdaptiveTheorem.lean#L15) | theorem | `CriticalLayers.Profile.complete_family` | PCQ |
| [43](CriticalLayers/AdaptiveTheorem.lean#L43) | theorem | `CriticalLayers.Profile.adaptive` | PCQ |

## 指定高度表　同一无标号过滤族与实际分量数

### GridCounts　任意实墙网格的每层确有有限分量数

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [10](CriticalLayers/GridCounts.lean#L10) | theorem | `CriticalLayers.finite_tests` | PCQ |
| [42](CriticalLayers/GridCounts.lean#L42) | theorem | `CriticalLayers.cell_samples` | PCQ |
| [58](CriticalLayers/GridCounts.lean#L58) | theorem | `CriticalLayers.grid_count` | PCQ |
| [72](CriticalLayers/GridCounts.lean#L72) | theorem | `CriticalLayers.track_count` | PCQ |

### OrthantAxes　坐标拼接、符号翻转及最大范数等距

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [14](CriticalLayers/OrthantAxes.lean#L14) | abbrev | `CriticalLayers.Profile.Orthant.Address` | — |
| [16](CriticalLayers/OrthantAxes.lean#L16) | def | `CriticalLayers.Profile.Orthant.join` | PQ |
| [19](CriticalLayers/OrthantAxes.lean#L19) | theorem | `CriticalLayers.Profile.Orthant.first_join` | PQ |
| [22](CriticalLayers/OrthantAxes.lean#L22) | theorem | `CriticalLayers.Profile.Orthant.last_join` | PQ |
| [25](CriticalLayers/OrthantAxes.lean#L25) | def | `CriticalLayers.Profile.Orthant.tag` | — |
| [26](CriticalLayers/OrthantAxes.lean#L26) | def | `CriticalLayers.Profile.Orthant.point` | — |
| [29](CriticalLayers/OrthantAxes.lean#L29) | theorem | `CriticalLayers.Profile.Orthant.tag_join` | PQ |
| [33](CriticalLayers/OrthantAxes.lean#L33) | theorem | `CriticalLayers.Profile.Orthant.point_join` | PQ |
| [37](CriticalLayers/OrthantAxes.lean#L37) | theorem | `CriticalLayers.Profile.Orthant.join_parts` | PQ |
| [44](CriticalLayers/OrthantAxes.lean#L44) | theorem | `CriticalLayers.Profile.Orthant.cube_iff` | PQ |
| [53](CriticalLayers/OrthantAxes.lean#L53) | theorem | `CriticalLayers.Profile.Orthant.open_iff` | PQ |
| [61](CriticalLayers/OrthantAxes.lean#L61) | def | `CriticalLayers.Profile.Orthant.shift` | — |
| [63](CriticalLayers/OrthantAxes.lean#L63) | def | `CriticalLayers.Profile.Orthant.flip` | — |
| [66](CriticalLayers/OrthantAxes.lean#L66) | def | `CriticalLayers.Profile.Orthant.reflect` | PQ |
| [70](CriticalLayers/OrthantAxes.lean#L70) | theorem | `CriticalLayers.Profile.Orthant.twice` | PCQ |
| [78](CriticalLayers/OrthantAxes.lean#L78) | theorem | `CriticalLayers.Profile.Orthant.reflection` | PCQ |

### OrthantGrid　格点符号区域及同场等距性

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/OrthantGrid.lean#L15) | def | `CriticalLayers.Profile.Orthant.band` | — |
| [18](CriticalLayers/OrthantGrid.lean#L18) | def | `CriticalLayers.Profile.Orthant.address` | — |
| [20](CriticalLayers/OrthantGrid.lean#L20) | def | `CriticalLayers.Profile.Orthant.region` | — |
| [23](CriticalLayers/OrthantGrid.lean#L23) | def | `CriticalLayers.Profile.Orthant.walls` | PQ |
| [27](CriticalLayers/OrthantGrid.lean#L27) | theorem | `CriticalLayers.Profile.Orthant.flip_band` | PCQ |
| [33](CriticalLayers/OrthantGrid.lean#L33) | theorem | `CriticalLayers.Profile.Orthant.change` | PCQ |
| [41](CriticalLayers/OrthantGrid.lean#L41) | theorem | `CriticalLayers.Profile.Orthant.congruent` | PCQ |
| [48](CriticalLayers/OrthantGrid.lean#L48) | theorem | `CriticalLayers.Profile.Orthant.on_grid` | PCQ |
| [74](CriticalLayers/OrthantGrid.lean#L74) | theorem | `CriticalLayers.Profile.Orthant.inside` | PQ |
| [86](CriticalLayers/OrthantGrid.lean#L86) | theorem | `CriticalLayers.Profile.Orthant.forget_address` | PCQ |
| [100](CriticalLayers/OrthantGrid.lean#L100) | theorem | `CriticalLayers.Profile.Orthant.common_interior` | PCQ |

### OrthantPaths　固定全正区域，投影排除绕路

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [15](CriticalLayers/OrthantPaths.lean#L15) | def | `CriticalLayers.Profile.Orthant.axis` | — |
| [16](CriticalLayers/OrthantPaths.lean#L16) | def | `CriticalLayers.Profile.Orthant.embedPin` | PQ |
| [17](CriticalLayers/OrthantPaths.lean#L17) | def | `CriticalLayers.Profile.Orthant.zeroTag` | — |
| [19](CriticalLayers/OrthantPaths.lean#L19) | theorem | `CriticalLayers.Profile.Orthant.shift_zero` | Q |
| [22](CriticalLayers/OrthantPaths.lean#L22) | theorem | `CriticalLayers.Profile.Orthant.fixed` | PCQ |
| [25](CriticalLayers/OrthantPaths.lean#L25) | theorem | `CriticalLayers.Profile.Orthant.stay` | PCQ |
| [34](CriticalLayers/OrthantPaths.lean#L34) | theorem | `CriticalLayers.Profile.Orthant.at_axis` | PCQ |
| [45](CriticalLayers/OrthantPaths.lean#L45) | theorem | `CriticalLayers.Profile.Orthant.lift_margin` | PCQ |
| [54](CriticalLayers/OrthantPaths.lean#L54) | theorem | `CriticalLayers.Profile.Orthant.lower_margin` | PCQ |
| [63](CriticalLayers/OrthantPaths.lean#L63) | theorem | `CriticalLayers.Profile.Orthant.lift_arc` | PCQ |
| [75](CriticalLayers/OrthantPaths.lean#L75) | def | `CriticalLayers.Profile.Orthant.project` | PCQ |
| [78](CriticalLayers/OrthantPaths.lean#L78) | theorem | `CriticalLayers.Profile.Orthant.lower_arc` | PCQ |

### OrthantTower　同一个映射同时保持三轨，实际计数共同

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [17](CriticalLayers/OrthantTower.lean#L17) | def | `CriticalLayers.Profile.Orthant.Twin` | PCQ |
| [24](CriticalLayers/OrthantTower.lean#L24) | theorem | `CriticalLayers.Profile.Orthant.tower` | PCQ |
| [47](CriticalLayers/OrthantTower.lean#L47) | def | `CriticalLayers.Profile.Orthant.copies` | P |
| [50](CriticalLayers/OrthantTower.lean#L50) | def | `CriticalLayers.Profile.Orthant.marked` | PQ |
| [53](CriticalLayers/OrthantTower.lean#L53) | theorem | `CriticalLayers.Profile.Orthant.represents` | PCQ |
| [67](CriticalLayers/OrthantTower.lean#L67) | theorem | `CriticalLayers.Profile.Orthant.distinct_marks` | PCQ |

### OrthantAddress　有限二进制地址的精确覆盖条件

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [16](CriticalLayers/OrthantAddress.lean#L16) | def | `CriticalLayers.Profile.Orthant.digitsOf` | PC |
| [18](CriticalLayers/OrthantAddress.lean#L18) | theorem | `CriticalLayers.Profile.Orthant.number_digits` | PCQ |
| [31](CriticalLayers/OrthantAddress.lean#L31) | def | `CriticalLayers.Profile.Orthant.Cover` | — |
| [35](CriticalLayers/OrthantAddress.lean#L35) | def | `CriticalLayers.Profile.Orthant.serials` | PCQ |
| [38](CriticalLayers/OrthantAddress.lean#L38) | def | `CriticalLayers.Profile.Orthant.table` | PCQ |
| [44](CriticalLayers/OrthantAddress.lean#L44) | theorem | `CriticalLayers.Profile.Orthant.table_valid` | PCQ |
| [51](CriticalLayers/OrthantAddress.lean#L51) | theorem | `CriticalLayers.Profile.Orthant.retrieve` | PCQ |
| [58](CriticalLayers/OrthantAddress.lean#L58) | theorem | `CriticalLayers.Profile.Orthant.cover_iff` | PCQ |

### HeightTower　指定高度表，连全部无标号几何也固定

| 行 | 类型 | 完整声明名 | 公理 |
|---:|---|---|---|
| [11](CriticalLayers/HeightTower.lean#L11) | theorem | `CriticalLayers.Profile.symmetric_sharp` | PCQ |
| [46](CriticalLayers/HeightTower.lean#L46) | theorem | `CriticalLayers.Profile.numerical_tower` | PCQ |


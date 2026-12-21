# CriticalLayers 1.0.0 & Named-Scene Comparator (`SceneCheck`)

This directory hosts the pinned **Lean 4.37.0** formalization of Theorems 7–11, mixed-precision dyadic voxel binning, and Proposition 1 for Paper 1 (*What Clearance Determines for Shared-Reference Rounded Addition Guards*, FMSD):

- [`CriticalLayers/`](CriticalLayers/) — Pinned `CriticalLayers 1.0.0` library (**110** modules, **1,899** zero-custom-axiom `#print axioms` checks in [`CriticalLayers/Audit.lean`](CriticalLayers/Audit.lean), plus expanded standalone specifications in [`CriticalLayers/Review.lean`](CriticalLayers/Review.lean)). Its internal SHA-256 manifest ([`CriticalLayers/SHA256SUMS`](CriticalLayers/SHA256SUMS)) is preserved byte-for-byte intact.
- [`scene/`](scene/) — Named-scene comparator [`scene/SceneCheck.lean`](scene/SceneCheck.lean) (**8** audited declarations in [`scene/Audit.lean`](scene/Audit.lean)) and 64-substitution + $O(n)$-witness replay harness [`scene/Replay.lean`](scene/Replay.lean) for Theorem 11, mixed-precision voxel-binning hypotheses, and Supplement Table S2 (archived C2).

## English Theorem-to-Lean Map (Paper 1, Theorems 7–11 & Proposition 1)

*(For line-by-line mappings across the entire Paper 1 manuscript, see [`../artifacts/fmsd/evidence/LEAN_MAP.md`](../artifacts/fmsd/evidence/LEAN_MAP.md); detailed module tables in Chinese are archived inside [`CriticalLayers/THEOREMS.md`](CriticalLayers/THEOREMS.md) and [`CriticalLayers/DECLARATIONS.md`](CriticalLayers/DECLARATIONS.md).)*

| Paper 1 result | Primary Lean declarations | Verified statement |
|---|---|---|
| Theorem 7 (Strong deformation retraction on a regular gap) | [`quantitative_gap`](CriticalLayers/CriticalLayers/GapTheorem.lean#L40), [`Readback.direction_A`](CriticalLayers/Review.lean#L53) | Jointly continuous delayed-start wall flow $R_v$ achieving exact clearance gain, exact $L_\infty$ displacement, Minkowski dilations, and common strong deformation retraction onto $C = L(b)$. |
| Corollaries 1–2 (Stability & regular-radius decoding) | [`FlowSpec.chain`](CriticalLayers/CriticalLayers/GapTheorem.lean#L52), [`critical_equivalences`](CriticalLayers/CriticalLayers/GapTheorem.lean#L75), [`regular_decoder`](CriticalLayers/CriticalLayers/RegularDecoder.lean#L51) | Homotopy equivalence and $\pi_0$-bijections across regular intervals; decoding $E_0(r)$ reachability from $\{c \ge r\}$ plus endpoint membership. |
| Proposition 1 (Thin boundary cells & mandatory contact) | [`Clipping.distance_iff_thin_cells`](CriticalLayers/CriticalLayers/ClippedCells.lean#L158), [`cannot_avoid`](CriticalLayers/CriticalLayers/MandatoryContact.lean#L37) | Equivalence of distance fields iff $S \triangle T \subseteq D_B \subseteq \partial B$, and mandatory closed-cube contact along every distinguishing path. |
| Theorem 8 (Two-level `binary32` family) | [`Roof.simultaneous`](CriticalLayers/CriticalLayers/TwoEvents.lean#L72), [`Readback.two_events`](CriticalLayers/Review.lean#L193) | Common `binary32` format, operating box, pins, distance field, all-radius three-track counts, and ambient coordinate isometry realizing every label partition at $5/2$ and every self-query vector at $3$. |
| Theorem 9 (Simultaneous all-radius Bell coding) | [`FiltrationCode.Nested.decode`](CriticalLayers/CriticalLayers/NestedPartitions.lean#L92), [`FiltrationCode.Solver.table_exact`](CriticalLayers/CriticalLayers/TableRecovery.lean#L115), [`Readback.simultaneous`](CriticalLayers/Review.lean#L187) | Least-representative folding decoder and matching lower bounds ($B_n$ distinct-pair messages, $2^n B_n$ full messages, and optimal bit widths). |
| Theorem 10 (Admissible completions of a height matrix) | [`Readback.realization`](CriticalLayers/Review.lean#L256), [`Readback.needed`](CriticalLayers/Review.lean#L273), [`Readback.local_round_trip`](CriticalLayers/Review.lean#L291), [`Profile.completion_count`](CriticalLayers/CriticalLayers/HeightEncode.lean#L98) | Decorated ultrametric characterization on a single $(n+1)$-dimensional grid, closed-form event-factor completion count, and optimal mixed-radix integer codec. |
| Theorem 11 (Binding a report to a named program with $O(n)$ witnesses) | [`SceneCheck.accept_tree_iff`](scene/SceneCheck.lean#L168), [`SceneCheck.decode_tree_accepted`](scene/SceneCheck.lean#L197), [`SceneCheck.tree_cert_exists`](scene/SceneCheck.lean#L877), [`SceneCheck.accept_iff`](scene/SceneCheck.lean#L27), [`SceneCheck.decode_accepted`](scene/SceneCheck.lean#L52) | $O(n)$ spanning-forest ($\le n-1$ positive route edges) and bipartite cut-barrier ($\le n-1$ truthful cuts) soundness, constructive Kruskal completeness, and entrywise solver-table equivalence. |
| Section 9 & Supplement Table S6 (Mixed-precision dyadic voxel binning) | [`SceneCheck.single_64`](scene/SceneCheck.lean#L971), [`SceneCheck.voxel_mixed_bound`](scene/SceneCheck.lean#L1103), [`SceneCheck.voxel_mixed_floor`](scene/SceneCheck.lean#L1182) | Discharges all three arithmetic hypotheses of `VoxelBinning.voxelFloor` inside `RN.Mixed` (`binary64` difference + `binary32` cast/scale) across all 32,000 centimeter–width pairs $(w, 2^m)$. |

## Verification Commands

```sh
# 1. Verify pinned CriticalLayers 1.0.0 manifest integrity (Python only)
python -B CriticalLayers/verify.py --integrity

# 2. Full CriticalLayers build, 1,899-declaration axiom audit & dual --fresh kernel replays
python -B CriticalLayers/verify.py

# 3. Named-scene comparator SceneCheck build, axiom audit, 64-case replay & dual --fresh kernel replays
python -B scene/verify.py
```

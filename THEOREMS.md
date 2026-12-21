# Shared Theory Map & Formalization Scope

Paper-specific theorem tables are documented in [FMSD_THEOREMS.md](FMSD_THEOREMS.md) (Paper 1: *What Clearance Determines: Critical Topology and Certified Reachability in Rounded Programs*) and [TCS_THEOREMS.md](TCS_THEOREMS.md) (Paper 2: *Counting Components of Rounded Addition Guards in Three Dimensions*). All relative paths below refer to the root of this repository. Continuous geometry theorems quantify over any linearly ordered field satisfying the least-upper-bound hypothesis `RN.CompleteD K`, while executable checkers and decoders operate over exact integers and rationals.

## Counting Reductions, Phase Compression & Cross-Paper Bridge (Paper 2, Sections 3–7)

- [TCS_THEOREMS.md](TCS_THEOREMS.md) details the Section 3–5 additions: `Wiring.Rows.CNF.single_query` and `Wiring.Rows.Circuit.circuit_query` recover exact 3-CNF and fan-in-two NAND circuit model counts from two-pillar continuous component counts (cross-checked on 426 layouts and 40,384 endpoint ranks by `tests/compare_rows.py`); [SpanDAG](RoundedGuards/SpanDAG.lean) and [SpanPhysical](RoundedGuards/SpanPhysical.lean) verify shared phase-compressed evaluation plans and continuous two-track exponential boundary-template lower bounds; and [RowsBranches](RoundedGuards/RowsBranches.lean) verifies accepting-path witness counts and conditional `GapP` difference trees for Corollary 5.4.
- [Unified/CountingQueries](Unified/CountingQueries.lean) (`stream_queries` and `bit_reconstruction`) connects end-to-end binary QBF normalization to the three-list guard reduction under a uniform scale shift across prescribed radius windows on both tracks, reconstructing an arbitrary natural count in exactly output-bit-length many parity/zero-test queries.
- [Unified/CrossPaper](Unified/CrossPaper.lean) integrates the 13 cross-paper bridge declarations (`marked_band`, `marked_endpoints`, `gap_iff`, `parity_gap`, `parity_answer`, `root_contact`, `unit_gap`, `unit_readout`, `prepared_agreement`) directly into the shared proof root.

## Unit-Supremum Promised Reachability Extension (Paper 2, Theorem 7.5)

[ENDPOINT.md](ENDPOINT.md) maps the end-to-end formalization from binary-encoded nested closed QBFs (using de Bruijn binder-distance indices), Tseitin-style normalization, and rule-queued bit emission to the exact $[0,1]$ versus $[0,1)$ probe spectra and the bounded-countdown divide-and-conquer decider. The top-level theorems are [`hardness` and `upper`](Unified/PromiseComplexity.lean), with an auxiliary promise classifier in [`PromiseClassify.lean`](Unified/PromiseClassify.lean).

## Shared Geometric Core

- [GeometryCore/Paths](GeometryCore/Paths.lean), [Arcs](GeometryCore/Arcs.lean), and [Cubes](GeometryCore/Cubes.lean) provide a single foundation for the $L_\infty$ norm, continuous arcs on $[0,1]$, finite polygonal paths, connected components, and closed-cube Minkowski erosion.
- Paper 1's limiting connectivity, candidate completeness, certificate checking, and mixed-precision bounds build on `RN.lower_to_connectedD`, `RN.limit_triangleD`, `RN.grid_homeomorphismD`, `RN.computed_candidatesD`, and `RN.Mixed.box256` (Theorems 3 and 6, Theorem 12, and Equation (35)).
- Paper 2's three-dimensional shared-operand guard reductions build on `Wiring.Frame.physical_truth`, `physical_counts`, `physical_parity`, `fixed_radius`, and `encoding_bounds` over normalized formulas `Wiring.Formula`.

## Unified Floating-Point Semantics & Filtrations (`namespace Unified`)

| Entry point | Verified statement |
|---|---|
| [code_eq, code32, code64](Unified/Formats.lean), [round_iff](Unified/Rounding.lean), [addition_exact](Unified/IEEEBridge.lean) | Reconciles the two integer rank coordinates (differing by a factor of 2), ties-to-even midpoint ownership, finite rank bounds, and overflow on real/rational inputs (merging signed zeros). |
| [Diagram.correct](Unified/Diagram.lean), [Program.spectrum](Unified/Program.lean) | Solves critical-radius queries over positive-dimensional rational boxes and rational probes with per-axis floating-point formats and decidable rank predicates or disjunctive paired-sum interval guards, separating empty, attained-closed, and unattained-open spectra. |
| [Legacy.binary_eq, Legacy.exact_eq](Unified/FrontEnd.lean), [Legacy.certificate_agreement](Unified/Agreement.lean) | Proves exact output and error agreement between the unified and specialized front-ends; whenever exact solving succeeds and a margin or quotient certificate is accepted, their margin verdicts, track counts, and probe answers agree across arbitrary common denominators. |
| [Filtration.Regular.trivialize](Unified/Isotopy.lean), [Filtration.Regular.equivalence](Unified/Persistence.lean), [Filtration.Regular.preserves](Unified/ComponentMaps.lean) | Across any positive closed radius interval free of shifted-wall collisions, constructs jointly continuous ambient homeomorphisms and homotopy inverses for inclusion maps across closed-erosion, interior-erosion, and open-cube tracks, inducing bijections on connected components over complete ordered fields. |
| [Quotients.roots_reps](Unified/Enumeration.lean), [Quotients.representatives_spec, Quotients.count_spec](Unified/Levels.lean), [count_equiv](Unified/Reports.lean) | Equates polygonal component classes on finite rational grids with topological connected components even across lower-dimensional edge/corner contacts, selecting exactly one rational representative per component. |
| [Rails.exact_closed, Rails.exact_strict, Rails.program_phase, Rails.exact_answer](Unified/ExactRails.lean) | For every normalized formula `f` and natural scale shift `t` (with half-spacing $s_t = 2^t / 2^{p+1}$, `p = Wiring.Frame.prec f`), characterizes the exact root-probe spectra: $\varnothing$ when `f` is false, $[0, s_t]$ under closed erosion when `f` is true, and $[0, s_t)$ on the interior track when `f` is true. |
| [Rails.broad_counts, Rails.uniform_window](Unified/RobustRails.lean), [stream_queries, bit_reconstruction](Unified/CountingQueries.lean) | Proves simultaneous persistence of $C$, $C^+$, and $C + C^+$ for $0 \le \varepsilon$ with $2\varepsilon < s_t$, gives a formula-independent shift $p + 1 + z$ over $[0, E]$, and formalizes bitwise count recovery via QBF parity queries. |

## Algorithmic Refinements Preserving Exact Verdicts

| Entry point | Soundness / Equivalence guarantee |
|---|---|
| [RN.cover_eq_enum](RN32Proof/RankCover.lean) | Recursive axis-subdivision rank-box coverage equals exhaustive point-by-point enumeration on all inputs, including empty boxes and sentinel bounds. |
| [prepared_eq](Unified/Memo.lean), [RN.prepared_binaryD, RN.prepared_rationalD](RN32Proof/Prepared.lean) | Precomputing wall-cut tables, pin cells, and shifted trial radii preserves all solver return values and parse-failure branches identically. |
| [quick_eq](Unified/Quick.lean), [bracket_iff, index_eq, exact_round](Unified/Selector.lean) | Integer-cleared log-estimate rank selection checks neighboring rounding walls and falls back to monotone search when needed, remaining exact without trusting floating-point heuristics. |
| [Wiring.Frame.batch_eq](RoundedGuards/FastWords.lean) | Emitting the base guard list once and deriving the filled and vertically translated lists preserves exact guard order and multiplicities. |

[Audit.lean](Audit.lean) audits **1,269** public declarations across the **297**-module dependency closure of `RoundedGeometry`, permitting only `{propext, Classical.choice, Quot.sound}`.

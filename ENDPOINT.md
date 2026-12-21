# Unit-Supremum Promised Endpoint Reachability (`Unified.Rails.Endpoint`)

All source links below are relative to the repository root. This extension mechanizes the geometric and abstract state-machine foundations of Paper 2, Theorem 7.5 (`Unified.Rails.Endpoint`), audited as part of [Audit.lean](Audit.lean). Supplementary Chinese derivation notes are archived under [docs/zh/proof/](docs/zh/proof/) (and retained in [proof/](proof/) for standalone `Endpoint` bundle exports).

## Promise Recognition & Exact Three-Query Classification

Namespace `Unified.Rails.Endpoint.Classify` relates the promised closed-margin query at radius $1$ to open-cube and interior-track queries:

| Entry point | Verified content |
|---|---|
| [promise_iff, precise_yes, precise_no](Unified/PromiseRecognize.lean) | Separates open-cube limit reachability, original-track closed erosion, and interior-track erosion at radius $1$ via limiting connectivity and strict-slack enlargement. |
| [raw_budget](Unified/PromiseRawPoints.lean), [side_correct](Unified/PromiseSideTests.lean), [side_eq](Unified/PromiseSides.lean) | Pointwise interior and open-cube tests sharing the same cellular decomposition and divide-and-conquer recursion depth. |
| [legal_iff, recognized_iff, classify_iff, outside](Unified/PromiseClassify.lean) | Decides syntactic validity, the $\sup \mathcal{F}_0 = 1$ promise, and exact attainment (`some true`, `some false`, or `none` outside the promise). |
| [old_sup, recognize_hard](Unified/PromiseOldSpectrum.lean), [two_languages, three_queries](Unified/PromiseLanguages.lean) | Reduces promise recognition from the unmodified unfilled spectrum and links the two non-promise decision languages to the three-query classifier. |

## End-to-End Bitstring Reduction & Bounded-Space Search

| Entry point | Verified scope |
|---|---|
| [hardness, normalized_hardness](Unified/PromiseComplexity.lean) | Total bitstring reduction from arbitrary nested closed QBFs (and normalized QBFs) into promised 3D guard instances with $\sup \mathcal{F}_0 = 1$, proving both probes lie safely in $E_0(1)$, characterizing $[0,1]$ vs. $[0,1)$, and bounding output bit length and rule-writer steps. |
| [upper](Unified/PromiseComplexity.lean) | Correctness and termination before binary-countdown expiration for an explicit divide-and-conquer reachability state machine on promised target bitstrings, with polynomial bounds on the bit length of serialized control states and counters. |
| [shape_iff, code_shape, code_answer, agreement, end_to_end](Unified/PromiseComplete.lean) | Equivalence between the least-upper-bound promise and exact spectrum form, connecting the bounded search machine to `Program.spectrum`. |

### Nested Closed QBF Front-End & Rule-Queued Bit Writer

- [PromiseQBase](Unified/PromiseQBase.lean), [PromiseQGenerate](Unified/PromiseQGenerate.lean): De Bruijn binder-distance syntax, truth semantics, polarity tracking, and clause-generation counts.
- [PromiseQJoin](Unified/PromiseQJoin.lean), [PromiseQCorrect](Unified/PromiseQCorrect.lean): Disjoint variable-range composition and activation-implication equivalence across nested quantifiers and negations.
- [PromiseQFormat](Unified/PromiseQFormat.lean), [PromiseQTruth](Unified/PromiseQTruth.lean): Output conformance to `Wiring.Formula` (existential root, three-literal clauses, even clause count $m \ge 2$, linear variable/clause bounds, and truth preservation).
- [PromiseQCodec](Unified/PromiseQCodec.lean), [PromiseQReduction](Unified/PromiseQReduction.lean): Total bitstring parsing, lossless round-trip encoding, mapping malformed bitstrings to a fixed false instance, and target spectrum transfer.
- [PromiseWriter](Unified/PromiseWriter.lean), [PromiseWriterCost](Unified/PromiseWriterCost.lean): Rule-queued bit emitter charging one transition per emitted bit and one per processed rule (even when empty), establishing explicit polynomial transition bounds.

### Three-Word Trapdoor Bypass & Geometric Equivalence

| Check | Entry point & role |
|---|---|
| Formula evaluation | [Truth](RoundedGuards/BooleanReading.lean) and [evaluate_iff](RoundedGuards/Evaluation.lean) match recursive Boolean evaluation. |
| Base unfilled circuit | [Decoder.root_iff](RoundedGuards/RootProbes.lean), [rank_truth](RoundedGuards/RankReduction.lean), and [at_threshold](Unified/LiveTransport.lean) supply the base radius-$\rho$ path when true without assuming false instances satisfy the promise. |
| Three added bypass guards | [gate_pass, gate_cut, lead_cut, table_good, only_deck](Unified/PromiseWords.lean) prove tie ownership and acceptance intervals on the odd slice $\lambda_* - 1$ while retaining $W$ as an exact suffix. |
| Shifted box floor & probe room | [unit_length, pin_cell, edge_cells, first_wall](Unified/PromiseMetric.lean), [row_band, cross_band](Unified/PromiseSlots.lean), [instance3, fixed, semantics_eq](Unified/PromiseModel.lean), [legal_star, probe_room_one, number_words](Unified/PromiseValid.lean). |
| Sub-critical bypass ($r < 1$) | [turn_path, pin_bound, attachment](Unified/PromiseBypass.lean) construct the three-leg bypass for $0 \le r < 1$ and cut off $r > 1$ at the $B_y$ floor. |
| Path clamping when true ($r = 1$) | [far_second, far_push](Unified/PromiseGraph.lean) and [safe_push, closed_true](Unified/PromiseTransfer.lean) clamp true paths inward to the second horizontal rank without losing row acceptances. |
| Projection & no-shortcut when false ($r = 1$) | [tie_rewrite, project_safe, closed_only](Unified/PromiseProjection.lean) and [cap_old, retract_walk, deck_truth](Unified/PromiseGraph.lean) project any radius-$1$ path back into the root block and exclude cross-station shortcuts. |
| Bit-addressed atom search | [PromiseBits](Unified/PromiseBits.lean), [PromiseWidths](Unified/PromiseWidths.lean), [PromiseEncoding](Unified/PromiseEncoding.lean), [PromiseGrid](Unified/PromiseGrid.lean), [PromiseDepth](Unified/PromiseDepth.lean), [PromiseIndex](Unified/PromiseIndex.lean), [PromiseOracle](Unified/PromiseOracle.lean), [PromiseStack](Unified/PromiseStack.lean), [PromiseMachine](Unified/PromiseMachine.lean), [PromiseTape](Unified/PromiseTape.lean), [PromiseClock](Unified/PromiseClock.lean), [PromiseSpace](Unified/PromiseSpace.lean). |

## Formalization Boundary

Continuous geometry theorems use `RN.CompleteD K`, while parsers, encoders, and bounded search compute over exact integers, rationals, and bit lists. Standard `PSPACE`-completeness of named-variable closed QBF, translation to de Bruijn indices, and multitape Turing-machine bit/head accounting for elementary rational arithmetic are established by mathematical proofs in Paper 2 (Lemma 6.7, Theorem 7.5, and Appendix B).

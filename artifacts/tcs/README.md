# Counting Components of Rounded Addition Guards in Three Dimensions

This directory contains the deterministic geometric scan suite, forward-rounding 3D block-flooding checks, eight-row QBF circuit ablations, figure/table verification data, and Theorem 7.5 unit-bypass regressions for Paper 2 (*Counting Components of Rounded Addition Guards in Three Dimensions*, TCS). The shared `RoundedGeometry 2.4` Lean 4.37.0 library resides at the [repository root](../../README.md), and the cross-paper bridge resides in [`../../Unified/CrossPaper.lean`](../../Unified/CrossPaper.lean) (isolated replay harness in [`../../bridge/verify.py`](../../bridge/verify.py)).

## Independent experimental supplement & verification

Verify directory integrity and run the offline Python supplement suite from `artifacts/tcs/` (Python 3.10+ standard library only, with assertions enabled):

~~~sh
python -B check.py --integrity
python -B check.py --experiments
~~~

The ordinary Python check validates Tables S1–S4 against the archived records, computes the six one-cell cases in S5, checks the scales and midpoint tests of S7, checks the two examples in Figure S2 and all rows of Table S8, runs `evidence/canonical.py` (Proposition 5.5 canonical decoding on 610 permuted lists + 1,388 noncanonical rejections) and `evidence/metric_check.py` (Theorem 4.3 first-true-literal graph and top-digit extraction across 7,350 formulas), and runs `evidence/phase_bench.py` to verify all eight empirical phase-compression summary-DAG benchmarks up to $H_s = 2^{31}$ seams and $D = 3$ active coarser scales (Section S7, Table S9). Table S6 requires `--lean` or `--unified`. The `--experiments` option also recomputes the independent layout and wiring scans. Keep assertions enabled. Set `JOBS` to control parallel workers (default 4). Use the individual scripts’ `--write` options only in a working copy.

* `flood.py` generates 134 ordered two-clause pairs and evaluates four layouts per pair (serial pillar counts `0`, `1`, `2`, plus the parallel-row layout) using an independent forward-rounding solver that takes raw guard endpoints, box bounds, anchor indices, precision, and probes, rounds exact sums, locates rank transitions via binary search, and floods uniform-occupancy 3D blocks without calling the main scanner's wall, inverse, slice, or union-find routines. Results are cross-checked against both the inverse slice scanner and direct truth-table enumeration (probe reachability carries a Boolean formula prediction specifically in the two-pillar serial layout).
* `perturbed.py` instruments the eight-row QBF constructor so that `wiring.py` first verifies bit-for-bit agreement on output words, precision, and probes against the baseline constructor across all 32 two-variable truth-table/prefix pairs (covering `W`, `W+`, and their separated union) before executing single-invariant ablations and varying the inter-copy vertical gap at fixed precision with probes kept in the lower copy.
* `records/flood.json` archives every clause pair alongside `(count, connected)` results on both original (`raw`) and `interior` tracks; `records/wiring.json` archives outer-to-inner prefixes (`EE`, `EA`), four-bit truth masks (indexed by `2*x2 + x1`), normalized clauses, Boolean truth values, and scan triples, from which `derived.py` verifies Tables S1--S4 and every cell of Figure S1.
* Against the historical Stage 22 TCS reference suite (`verifiers/verify_3d_qbf.py`, SHA-256 `0e79784a293774874d956070bda75832ac26d31cc8be8aa828cd807d9e002856`), an AST comparison confirmed exact equivalence of the scan, union-find, rank, predecessor/successor, wall, inverse, and slice routines, updated here to the manuscript's eight-row guard layout alongside the new forward block-flooding solver.

## Two-pillar counting in Section 5

Corollary 5.4 uses equation (10) for the standard two-pillar chain at zero radius. The difference (2 + D_f + K) - (N + C) is the satisfiability bit. Under the hypothesized #P membership of the component count on a fixed track, both sums are #P functions. Their difference represents the characteristic function in GapP. The proof is on paper and establishes a necessary condition for membership. The geometric tests in Table S1 check finite instances of the count identity.

## The two reductions in Section 7.4

For general inputs, Theorem 7.4 tests whether the original spectrum is [0,1]. The original query tests reachability at one and the interior query detects reachability beyond one. Theorem 7.5 promises that the supremum is one, so the original query alone decides attainment. The reduction also keeps both probes safe at one.

Equation (23), Figure S2 and Table S8 use the original lists. A false formula leaves the original unfilled probes disconnected even at zero. Theorem 7.5 changes the box and probes and adds three words to the unfilled list. The resulting spectrum is [0,1) for a false formula and [0,1] for a true one. Appendix B of the paper gives the local geometric checks.

The core geometric proofs begin with a normalized formula. For Theorem 7.5, the shared library also [normalizes nested formulas](../../Unified/PromiseQReduction.lean) in its binary encoding. The [theorem map](../../ENDPOINT.md) links the [spectra](../../Unified/PromiseSpectrum.lean), [probe guarantees](../../Unified/PromiseTheorem.lean), [writer bounds](../../Unified/PromiseWriterCost.lean) and [hardness and upper](../../Unified/PromiseComplexity.lean) in the namespace `Unified.Rails.Endpoint`. The [detailed proof](../../proof/PROOF.zh.md) and [encoding and bit costs](../../proof/ENCODING.zh.md) explain the paper argument. See Appendix A.2 of the paper for the division between formal and written proofs.

Historical timing data for the constructors on page S4 come from three paired runs of the compiled Lean suite. Median runtime for the two batch calls fell from 0.397 seconds in release 1.0 to 0.179 seconds in 2.0. `evidence/process_records.py` checks the archived verdicts against release 2.3.

## Following the examples

Section 5 analytically recovers the opening pair `(20, 5, 2)` and `(20, 5, 1)` from Section 1, while the two-variable XOR matrix at the start of Section 6 can be traced through the quantifier gates of Figure 6, the parity union of Figure 8, and the fresh geometric scans of Table A.1 (with `evidence/diagram_checks.py` independently auditing truth assignments, normalized depths, and saved count triples).

## Reproduce the checks

Start with `--integrity` on a freshly extracted tree before compiling or editing the sources. The default check compares all 75 recorded QBF triples with the predicted results and rescans both tabulated XOR prefixes geometrically. The full check rescans all 75 QBF runs (73 distinct inputs and two repeats). The experiments option runs the additional flood and wiring tests. The three Lean checks can be run separately.

~~~sh
python -B check.py --integrity
python -B check.py
python -B check.py --full
python -B check.py --experiments
python -B check.py --lean
python -B check.py --unified
python -B check.py --bridge
python -B check.py --upgrade
~~~

With Lean 4.37.0 on PATH, `--lean` verifies the shared `RoundedGeometry 2.4` library at the repository root (`297` modules, `1,269` audited declarations encompassing all `469` standalone TCS declarations), builds `guard_words` and `row_words` with both fresh kernel checkers, and compares all `225` QBF guard lists (`202,440` endpoint ranks), `426` parallel/serial row layouts (`40,384` endpoint ranks), and the Theorem 7.5 unit-bypass lists against Python. Run `--unified` to execute the full shared verifier (including native CLI regressions across both papers). Run `--bridge` separately to build and replay 13 additional declarations covering marked counts, the exact solver answer and agreement with the prepared solver. Run `--upgrade` separately to build, audit, and dual-`--fresh`-replay the 33 theorems of [`evidence/Upgrade.lean`](evidence/Upgrade.lean) (`Upgrade.Parallel`, `Upgrade.Decode`, `Upgrade.Chains`, `Upgrade.Spectra`). See the [proof and reproduction guide](evidence/VERIFICATION.md) and [`evidence/PaperIndex.lean`](evidence/PaperIndex.lean).

## How to inspect a geometric check

`evidence/geometry.py` ingests a list of rounded guard rectangles, a domain box, an anchor-rank interval, and two probes, inverts each rounded output bound via exact midpoint inequalities, clips the resulting input rank ranges, and maintains parallel disjoint-set structures for the original contact rule and the interior facet rule---receiving no Boolean truth values, intended wire graphs, or component labels.

Within the negative target ranges $(-2P,-3)$ used by our benchmarks, coordinates are represented exactly as integer ticks of `2^-f` (with even rank offsets on both target axes and positive clipped width on every nonempty rank cell; general overflow, subnormal target cells, and degenerate boundary clipping follow the full definitions of Section 2).

| Paper | Source or record | Interpretation |
|---|---|---|
| Figure 1 and Theorem 5.2 | `evidence/opening.json` and `evidence/rows.py` | Stores signed clause indices, truth-assignment multiplicities in order `11, 10, 01, 00` (`13, 1, 1, 1` for A; `12, 2, 2, 0` for B), and all three rectangular guard lists. |
| Figures 2 and 4 | `figures/contacts.tex`, `figures/chain.tex`, and `geometry.py` | Schematic cross-sections illustrating corner/facet tie ownership and a passing clause followed by a broken clause (horizontal lengths are schematic; row indices and incidences match the proofs). |
| Figure 3 | `figures/join.tex` and `evidence/diagram_checks.py` | Verifies associative seam joining across four shared ports, leaving outer classes `{a,b,d}` and `{e}` while sealing `{w,x}` once. |
| Theorem 4.3 and Corollary 5.3 | `rows.py` (seed `42516`, 80 signed formulas) | Evaluates `b = 0, 1, 2` before and after adjoining a dummy variable alongside one flipped-polarity parallel-row instance, cross-checked against truth-table enumeration. |
| Figures 5 and 6 | `figures/blocks.tex`, `figures/gates.tex`, and `eight.py` | Inner odd child positions (`s = +-1`) encode bit `1` and outer positions (`s = +-3`) encode bit `0`, providing two copies of each branch (collapsed schematically in the drawings). |
| Figure 7, Section 6.5 | `figures/eight.tex` and `eight.py` | Clause blocks place literals at offsets `0, 2, 4`, a root-filter bypass at `6`, and a serpentine connector at `7` (omitted on the final clause), reaching bottom row `-8m-6` under shift `H+8m+40`. |
| Figure 8 | `parity_check.py`, `figures/parity.tex`, and `evidence/eight_row.json` | Components disjoint from both root stations double in the union, yielding odd totals on all 38 false runs and even totals on all 37 true runs. |
| Figure 9 | `figures/thick.tex`, `evidence/diagram_checks.py` and `evidence/width_check.py` | Planar cross-section of two width-`6*eps` rank products confirming rank-set inclusion at centers `6.5`, `7.5`, and `9` under either wall ownership (illustrating the paper proof of Theorem 7.1). |
| Figure 10 and Table S7 | `figures/spectrum.tex`, `evidence/spectrum_check.py`, `../../Unified/ExactRails.lean` | The exact intervals concern the original pair of probes. The three counts are guaranteed together when twice the query radius is strictly below the half-spacing. |
| Appendix A, Table A.1 | `evidence/eight_row.json` | Stores outer-to-inner prefixes, signed clauses, normalized prefixes, ground-truth Booleans, and `(count, probe, slice_boxes)` triples for `W`, `W+`, and their separated union. |
| Theorem 7.4, Figure S2 and Table S8 | `evidence/parity_endpoint.py` and `../../Unified/CrossPaper.lean` | A count of the translated union at radius 1/4 predicts the answers for the unfilled pair at radius 1. The positive-radius transfer follows from the proofs and the inputs are the archived zero-radius scans. |
| Theorem 7.5 and Appendix B | `evidence/unit_bypass.py` and `../../Unified/PromiseSpectrum.lean` | Independent 3D rank-inversion and eroded upper/lower sandwich scan on the modified three-word bypass lists, verifying probe safety at 1, bypass connectivity below 1, `[0,1]` vs `[0,1)` truth separation, channel-deletion failure, and exact agreement with `Unified.Rails.Endpoint` under `--lean`. |
| Table A.2 | [`../../RoundedGuards/`](../../RoundedGuards/) and [`../../Unified/`](../../Unified/) | The reduction derives the count identity directly from the emitted guard lists. The shared development adds the exact radius, endpoint convention and common scale. |

For the opening pair (`p = 19`, 64 anchor ranks, 16 live slices), terminal counts `b = 0, 1, 2` emit 21, 22, and 23 words (336, 400, and 464 nonempty slice boxes) and return `(20, 5, 2)` for A and `(20, 5, 1)` for B on both tracks, where the recorded probe Boolean tests pillar-to-pillar connectivity at `b = 2` (and sample single-slice endpoints when `b < 2`).

On the eight-row XOR pair, scanning `W`, `W+`, and their translated union returns `298, 297, 595` (odd) for false `EA` and `2,372, 2,372, 4,744` (even) for true `AE`; on false `EA`, omitting the odd-child filter collapses the 298 components to `1` while shifting stations to even outputs leaves `257`, both falsely connecting the root probes. Across the full 75-run suite (72 exhaustive one- and two-variable cases, two displayed repeats, and one three-variable case; 37 true), the three scans per run process `67,461,490` nonempty slice boxes excluding negative controls.

## Scope of the evidence

The normalized constructor, rank geometry, exclusion of unintended contacts, root difference and parity, sharp width bound, exact probe spectra and uniform radius window are proved in Lean. The shared project also proves normalization for its own quantified-formula syntax and bounds on the writer and search for Theorem 7.5. The representation lower bound, the complexity-class conclusions and the Turing-machine costs of local arithmetic use the written arguments. Theorem 7.2 concerns the unfilled root pair. Corollary 7.3 gives a sufficient interval for counts, without identifying all their transitions.

The broader historical test archive `tcs_rounded_guards_complexity_artifact.zip` (SHA-256 `63848e709fcda4de923a8acda378fe63adc33faf74d19d3dd7949653e2437ab2`, runnable via `run_tcs_artifact_check.py --full`) predates the present streamlined eight-row translation arithmetic; software licensing is governed by the repository's top-level [Apache License 2.0](../../LICENSE).

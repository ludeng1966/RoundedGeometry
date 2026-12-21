# Verification guide

This directory accompanies the unified `RoundedGeometry 2.4` Lean 4.37.0 repository root (`../../../`). Start at the directory containing `check.py` and put the Lean toolchain on PATH. Each command is separate. Use a short extraction path on Windows. No network service or mathlib checkout is required for a Lean build with the pinned toolchain installed.

| Command | What it checks |
| --- | --- |
| `python -B check.py --integrity` | The outer archive manifest, including manuscript, inputs, tables, proofs and reproduction files. Run this before editing. |
| `python -B check.py --lean` | Proofs-only verification of the repository root (`--proofs`) plus compiled `guard_words`, `row_words`, and `unit_bypass --lean` comparisons. |
| `python -B check.py --unified` | Full shared `RoundedGeometry 2.4` verification at the repository root (`../../../verify.py`), including all 7 compiled CLI suites. |
| `python -B check.py --bridge` | An isolated build, audit and two fresh replays of the theorems relating the two articles. |
| `python -B check.py --upgrade` | An isolated build, 33-theorem axiom audit and two fresh replays of [`Upgrade.lean`](Upgrade.lean) (`Upgrade.Parallel`, `Upgrade.Decode`, `Upgrade.Chains`, `Upgrade.Spectra`). |
| `python -B ../../tcs_tm_extension/verify_extension.py` | Full build, 3,425-declaration / 48-result audit, 10 regression checks and two fresh replays of the multitape TM overlay. |
| `python -B ../../verify.py --integrity` | The shared project's inner manifest and the local import closure of `RoundedGeometry`. |
| `python -B ../../verify.py --proofs` | Build, axiom report and both fresh replays, omitting the native tests. |

Run the scripts with assertions enabled. The shared verifier writes new logs under `../../../rerun/` (or exported standalone `rerun/`). The compiled programs are built locally. The archive excludes temporary Lake files. Obtain both papers' shared theorems from either copy of the shared project. The two projects have separate Lake roots and should be built in their own directories.

In this unified `RoundedGeometry 2.4` repository (canonical Lean source revision `b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`), standalone per-paper bundles (`TCS`: 90 modules / 469 audits; `FMSD`: 114 modules / 87 audits; `Endpoint`: 171 modules / 454 audits) are exported directly from the root via `python -B export.py`. For historical provenance, the earlier 2.3 archives (source revision `1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c`) had the following digests:

| Inner tree | Archive | SHA-256 |
| --- | --- | --- |
| `lean/` | `RoundedGeometry_TCS.zip` | `ac0bcc0ae15dc7e18f18b91a9cde248398f35ac121afb77faa947cc1130ba539` |
| `unified/` | `RoundedGeometry_Research.zip` | `77e6ff676aea4dfdd89fd1f35cab172fa365545086365362abc7d62070c2a109` |

The release files preserve their own historical labels. For the present manuscript use the theorem titles and the proof map in the article ([`PaperIndex.lean`](PaperIndex.lean), [`PaperExamples.lean`](PaperExamples.lean), and [`FORMALIZATION.zh.md`](FORMALIZATION.zh.md)). In addition to the 25 baseline labels, R4.9 adds Proposition 5.5 (`Upgrade.Decode`) and Corollary 7.6 (`Upgrade.Spectra`) and strengthens Theorem 4.3 (`Upgrade.Parallel`) and Corollaries 5.3–5.4 (`Upgrade.Chains`); [`verify_upgrade.py`](verify_upgrade.py) stages a clean temporary copy of the shared repository manifest, builds `+Upgrade`, audits all 33 theorems against `{propext, Classical.choice, Quot.sound}`, and runs both `--fresh` kernel replays (archived in [`upgrade-records/results.json`](upgrade-records/results.json)). The default Python suite also runs [`canonical.py`](canonical.py), [`metric_check.py`](metric_check.py), and [`phase_bench.py`](phase_bench.py).

## Scope of the shared proof

The inventory for `RoundedGeometry 2.4` reaches 297 local modules. The 1,269 entries in root `Audit.lean` are selected public declarations (encompassing all 469 standalone TCS declarations across Sections 3–7, 87 FMSD declarations, and 13 `CrossPaper` bridge declarations). An audit checks the dependencies of each named declaration. It is distinct from a full kernel replay of the library root. The only allowed dependencies in these reports are `propext`, `Classical.choice` and `Quot.sound`. The geometric theorems over a linearly ordered field use `CompleteD` where a least-upper-bound property is required. Read the statements with their type and completeness hypotheses.

| Shared source under `../../../Unified/` | Result |
| --- | --- |
| `Reports.lean` | `Unified.count_equiv` compares representatives of polygonal and topological components on a finite grid. `Unified.both_reports` resolves either margin query at nonnegative radius from one valid endpoint answer. |
| `FrontEnd.lean`, `Agreement.lean` | `Unified.Legacy.from_binary` and `from_exact` connect parsed scenes to the mathematical solver. `certificate_agreement` requires success of the exact solver and acceptance of the certificate for the same scene. |
| `Isotopy.lean`, `Persistence.lean`, `ComponentMaps.lean` | `Filtration.Regular.trivialize`, `equivalence` and `preserves` compare the three nested families on a closed positive interval with no shifted-wall collision. `Inclusion.fixed` compares fixed pins present at the upper radius. A pin may disappear without any change in the components. |
| `Memo.lean`, `../RN32Proof/Prepared.lean`, `../RN32Proof/RankCover.lean` | `prepared_eq`, `RN.prepared_binaryD`, `RN.prepared_rationalD` and `RN.cover_eq_enum` preserve the solver response and the coverage verdict. Route refinement alone is a one-way implication. |
| `LiveTransport.lean`, `Separation.lean`, `ExactRails.lean` | A polygonal witness at the threshold, an obstruction above it and the two exact spectra for the original root pair. `exact_answer` identifies the solver result and `program_phase` states both decisions on the program. |
| `RobustRails.lean` | `broad_counts` preserves the three counts for twice the radius strictly below the half-spacing. `uniform_window` gives a common scale. The proof does not identify every later change in the counts. |

The native tests exercise 7,700 rational rank comparisons including 1,540 midpoint cases, the two endpoint programs, a 19-case certificate suite and the 225-list constructor comparison. The endpoint inputs include malformed controls. Executing native code presumes the compiler, runtime and input bytes. It does not substitute for checking any theorem.

## Standalone project

The standalone TCS audit (`export.py --paper TCS`) names 469 declarations across 90 `RoundedGuards` modules (Sections 3–7). The input to the main geometric theorems is a normalized `Wiring.Formula`. The reduction proves the geometry of actual words, including the root fill and the separated union. The standalone `Wiring.Frame.fixed_radius` uses a conservative global spacing. Section 7 uses the stronger local spacing estimate of `Unified.Rails.uniform_window`.

Table S5 checks rational one-cell instances in `evidence/width_check.py`. Table S6 comes from `evidence/compare_words.py`. Table S7 is checked by `evidence/spectrum_check.py`, including the arithmetic on 79,232 live slices. For a true formula the original pair admits equality and the interior excludes it. For a false formula neither spectrum contains zero. The calibration examples use local arithmetic. The proof quantifying over all radii is in Lean. The article supplies the complexity-class arguments. The shared project also verifies normalization for its own bit encoding of nested formulas and resource bounds for Theorem 7.5.

## Connecting the count to the critical radius

The separate module [CrossPaper.lean](../../../Unified/CrossPaper.lean) imports `RoundedGeometry`. To replay it run `python -B check.py --bridge` at the archive root. The wrapper checks the shared manifest, copies the listed files to a temporary project and adds one library target in that copy. It requires a local Lean 4.37.0 toolchain with both checkers on PATH. It preserves the shared release byte for byte. Run `python -B check.py --bridge` (or `python -B ../../../bridge/verify.py`) to execute the isolated build, 13-declaration axiom audit, and two fresh kernel replays (writing logs to `../../../bridge/rerun/`); all 13 declarations are also integrated into root `Audit.lean` (1,269 total).

| Declarations in `CrossPaper` | What is proved |
| --- | --- |
| `marked_band`, `Marked.parity` | Under the stated walk equivalence and contact restriction, adding a connected band meeting the two marks preserves the count or reduces it by one. Parity of the sum detects communication. |
| `gap_iff`, `open_iff`, `marked_endpoints` | A valid answer on a grid has a closed endpoint at a nonnegative trial radius exactly when only the original test succeeds. A positive open endpoint uses the limiting path as well. The count version takes pre- and post-join alternatives for the three tests as hypotheses. |
| `root_gap_iff`, `root_contact` | On the shifted unfilled quantifier list, disagreement at half an anchor spacing is equivalent to truth and to the existence of an optimal path avoiding unsafe contact wherever clearance is minimal. |
| `union_exists`, `parity_gap`, `parity_answer` | The translated union count on either track at any real `e >= 0` with `2e < s_t` exists. Its parity determines the two-probe discrepancy at `s_t` and the exact solver answer on the unfilled list. |
| `unit_gap`, `unit_readout` | Shifting by `f+1` sets the half-spacing to 1. The interior query fails. Even union count at 1/4 is equivalent to the original query at 1, and the solver returns an attained unit radius. Odd count gives an empty answer. |
| `prepared_agreement` | A successful prepared rational solve agrees with an accepted margin or quotient certificate for the same scene. This composes `RN.prepared_rationalD`, `Unified.Legacy.exact_eq` and `Unified.Legacy.certificate_agreement`. |

The count of the translated union is queried at a radius strictly less than half the candidate threshold for the unfilled probes. The original construction gives empty spectra for false inputs. Its counting argument never queries the modified guard list.

## Theorem 7.5 and Appendix B

Theorem 7.5 changes the box and the probes, retaining the original list with three extra words. Section 7.4 of the paper gives the reduction and Appendix B of the paper proves the local claims. For each formula the two probes are fixed throughout the radius sweep. They need not have the same coordinates on different inputs. A bypass works at all radii below one, the box excludes larger radii and both probe cubes fit at one. A path at equality must use the original quantifier wiring. Thus a true formula gives the closed interval [0,1] and a false formula gives [0,1). The solver always returns the critical value one and uses its attainment bit to report truth.

Theorem 7.4 uses the two queries in (22) on a general input. Under the promise in Theorem 7.5 the original query at one suffices. The extra safety of the probes holds on all instances produced by the reduction. The word comparisons and count transfers in the supplement concern only the original construction.

Under `Unified.Rails.Endpoint`, [hardness](../../../Unified/PromiseComplexity.lean) starts with a binary encoding of nested formulas, where a variable occurrence is indexed by its distance to the binding quantifier. The [normalization](../../../Unified/PromiseQReduction.lean) preserves truth. The theorem bounds output length and establishes the exact spectrum, probe safety and solver answer. See [exact_spectrum and solver_result](../../../Unified/PromiseSpectrum.lean) and [reduction, both_pins and decision](../../../Unified/PromiseTheorem.lean) for the geometric statements.

For a normalized formula, [Writer.time_eq and Writer.time_bound](../../../Unified/PromiseWriterCost.lean) count and bound the transitions needed to emit bits and process draft rules. On promised inputs [upper](../../../Unified/PromiseComplexity.lean) proves correctness and bounds the stopping time and the encoded control state, including its timer. The written argument uses standard QBF completeness and accounts for bit costs and arithmetic scratch space. See the [proof](../../../proof/PROOF.zh.md), [wiring argument](../../../proof/WIRING.zh.md), [encoding and resource accounting](../../../proof/ENCODING.zh.md) and [theorem map](../../../ENDPOINT.md).

The ordinary check runs `python -B evidence/parity_endpoint.py` for Figure S2 and Table S8. It checks all 75 recorded zero-radius scan triples and recomputes the Boolean truth values and scales. The transfer to the two positive radii uses Section 7. Run `--full` to rescan all lists from their guards. The archived full scan predates the new parity comparison. The default log includes that comparison and fresh scans of the two illustrated prefixes.

## Recorded checks and timing data

The original verification records are under `rerun/results.json` and `rerun/results.json`. The extension's `bridge/rerun/results.json` identify the exact shared manifest. Clean builds of these projects write their own new logs under `rerun/`. The [assembly checks](checks/) cover the experiments and numerical controls. The kernel reports are kept alongside the sources they check. The outer `SHA256SUMS` covers the supplied files before a rebuild.

[The archived measurements](checks/benchmark.json) compare RoundedGeometry 1.0 with 2.0 on Windows x86-64 using Lean 4.37.0. One run sums the wall times of native calls in a suite, including process creation and I/O. Medians use three runs per version, with order 1/2, 2/1, 1/2. [The control script](process_records.py) matches test file digests to the supplied 2.3 inputs, checks the call signatures and verdicts across all six runs of each suite, and matches each transcript to the 2.3 replay. This check requires no older executable. It neither retimes the workloads nor measures Lean proof checking. The source and executable identifiers are in the archived record.

Page S4 uses the word-generation suite. The two recorded invocations in each run comprise the 75 valid formulas as a batch and one invalid literal. The archived full zero-radius scan uses only the original three lists for each input.

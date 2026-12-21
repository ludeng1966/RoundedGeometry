# Verification guide

See [LEAN_MAP.md](LEAN_MAP.md) first for the new article, including the proof dependencies and executable controls in CriticalLayers and SceneCheck. The following guide covers the unified `RoundedGeometry 2.4` root project (`../../../`), `CriticalLayers 1.0.0`, and `SceneCheck` under Lean 4.37.0. Start at the directory containing `check.py` and put the Lean toolchain on PATH. Each command is separate. Use a short extraction path on Windows. No network service or mathlib checkout is required for a Lean build with the pinned toolchain installed.

| Command | What it checks |
| --- | --- |
| `python -B check.py --critical` | Tables C1–C4 and Figures C1–C2, including the five-pin enumeration and the composition test. |
| `python -B check.py --layers` | The complete CriticalLayers release, including the expanded review file, kernel replays and regenerated test data. |
| `python -B check.py --scene` | Comparison against supplied true scene data, both kernel replays and the two-pin comparison client. |
| `python -B check.py --integrity` | The outer archive manifest, including manuscript, inputs, tables, proofs and reproduction files. Run this before editing. |
| `python -B check.py --lean` | Proofs-only verification of the repository root (`--proofs`) plus compiled `rn32_reference` and `rn32_margin_checker` replays. |
| `python -B check.py --unified` | Full shared `RoundedGeometry 2.4` verification at the repository root (`../../../verify.py`), including all 7 compiled CLI suites. |
| `python -B check.py --bridge` | An isolated build, audit and two fresh replays of the theorems relating the two articles. |
| `python -B ../../verify.py --integrity` | The shared project's inner manifest and the local import closure of `RoundedGeometry`. |
| `python -B ../../verify.py --proofs` | Build, axiom report and both fresh replays, omitting the native tests. |

Run the scripts with assertions enabled. The shared verifier writes new logs under `../../../rerun/` (or exported standalone `rerun/`). The compiled programs are built locally. The archive excludes temporary Lake files. Obtain both papers' shared theorems from either copy of the shared project. The projects have separate Lake roots and should be built in their own directories.

In this unified `RoundedGeometry 2.4` repository (canonical Lean source revision `b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`), standalone per-paper bundles (`FMSD`: 114 modules / 87 audits; `TCS`: 90 modules / 469 audits; `Endpoint`: 171 modules / 454 audits) are exported directly from the root via `python -B export.py`. For historical provenance, the earlier 2.3 archives (source revision `1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c`, pinned inside `CriticalLayers/Baseline`) had the following digests:

| Inner tree | Archive | SHA-256 |
| --- | --- | --- |
| `lean/` | `RoundedGeometry_FMSD.zip` | `bf65eb616074df1e5e8ebbae97afa3b6b4494612c92629bf69a168ce396db922` |
| `unified/` | `RoundedGeometry_Research.zip` | `77e6ff676aea4dfdd89fd1f35cab172fa365545086365362abc7d62070c2a109` |

The release files preserve their own historical labels. For the present manuscript use the theorem titles and the proof map in the article. In particular, the first paper's finite-candidate result is now Theorem 6, the contact theorem is Theorem 5, the new stability statement is Corollary 1, and the mixed-precision error budget (25) is now (35). The standalone proof export contains the two-pin endpoint and witness results. The quantitative gap motion, critical partitions, coding theorems and scene comparison use the additional sources listed in LEAN_MAP.md.

## Scope of the shared proof

The inventory for `RoundedGeometry 2.4` reaches 297 local modules. The 1,269 entries in root `Audit.lean` are selected public declarations (encompassing all 87 standalone FMSD declarations, 469 standalone TCS declarations, and 13 `CrossPaper` bridge declarations). An audit checks the dependencies of each named declaration. It is distinct from a full kernel replay of the library root. The only allowed dependencies in these reports are `propext`, `Classical.choice` and `Quot.sound`. The geometric theorems over a linearly ordered field use `CompleteD` where a least-upper-bound property is required. Read the statements with their type and completeness hypotheses.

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

The standalone FMSD audit (`export.py --paper FMSD`) names 87 declarations. Start with the modules under `RN32Proof/`. The continuous limiting argument is in `CompactLimit.lean`. Read `Bottleneck.lean` for the quantifiers in Theorem 5. The absence of contact is required at every minimum-clearance point of some maximizing path. The reference search in `EndpointSolver.lean` filters the positive candidates by the pin clearances, uses the limiting test and then evaluates the closed test. The initial zero-radius check distinguishes no solution from a zero maximum.

For Section 9 and Appendix D the finite rigid-motion count and the mixed-precision statements have their own scopes. Continuous displacement length uses the article's analysis of all walls and intervening intervals. The executable checks do not establish facts about an entire third-party application. The timing comparison uses archived launches.

Table S10 gives the binary results from `evidence/reference.py` and the shared test with the same expected values. The two rightmost columns specialize `Unified.both_reports`. The denominator check on the rational handoff is separate.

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

## The separate promise result

The distinct promise construction in Section 7 of the counting paper uses a different box and probes, and retains the old list with three additional words. For each formula the two probes are fixed throughout the radius sweep. They need not have the same coordinates on different inputs. A bypass works at all radii below one, the box excludes larger radii and both probe cubes fit at one. A path at equality must use the original quantifier wiring. Thus a true formula gives the closed interval [0,1] and a false formula gives [0,1). The solver always returns the critical value one and uses its attainment bit to report truth.

See [the proof](../../../proof/PROOF.zh.md), [encoding and resource accounting](../../../proof/ENCODING.zh.md) and [the detailed map](../../../ENDPOINT.md). Under `Unified.Rails.Endpoint`, the main references are [exact_spectrum and solver_result](../../../Unified/PromiseSpectrum.lean) and [reduction, both_pins and decision](../../../Unified/PromiseTheorem.lean). The separate [promise recognition argument](../../../proof/PROMISE.zh.md) and [language definitions](../../../Unified/PromiseLanguages.lean) concern recognition without an external promise. The compiled word comparisons and the count transfers in the supplements use the original construction. They do not test the promise construction. At unit radius, one original-track query suffices on promised inputs. For the reduction from nested formulas see [hardness and upper](../../../Unified/PromiseComplexity.lean). The library proves normalization, bounds on the writer, and a stopping bound and state size for the serialized search, including its timer. The [wiring argument](../../../proof/WIRING.zh.md) identifies the graph used in the reduction. The written proof uses the standard hardness of quantified Boolean formulas and accounts separately for the bit cost and scratch space of the arithmetic instructions.

The ordinary check runs `python -B evidence/marked_counts.py` for Table S11. It reuses the component partitions from Table S4. The four histograms must match after treating missing pins and coincident pins as specified in Section 8.2. Run `--experiments` to reconstruct the underlying partitions. The marker construction is explained in the text. The extra Lean file proves the conditional graph and endpoint implications and does not extend the certificate parser.

## Recorded checks and timing data

The original verification records are under `rerun/results.json` and `rerun/results.json`. The extension's `bridge/rerun/results.json` identify the exact shared manifest. Clean builds of these projects write their own new logs under `rerun/`. The [assembly checks](checks/) cover the experiments and numerical controls. The kernel reports are kept alongside the sources they check. The outer `SHA256SUMS` covers the supplied files before a rebuild.

[The archived measurements](checks/benchmark.json) compare RoundedGeometry 1.0 with 2.0 on Windows x86-64 using Lean 4.37.0. One run sums the wall times of native calls in a suite, including process creation and I/O. Medians use three runs per version, with order 1/2, 2/1, 1/2. [The control script](process_records.py) matches test file digests to the supplied 2.3 inputs, checks the call signatures and verdicts across all six runs of each suite, and matches each transcript to the 2.3 replay. This check requires no older executable. It neither retimes the workloads nor measures Lean proof checking. The source and executable identifiers are in the archived record.

Table S12 uses [stability.py](stability.py) to trace each component through the common refinement of two grids. It checks the induced map on all 60 pairs of levels, including empty sets, a pin exit and a collision control. Table S13 uses the two endpoint suites and the certificate suite. Use the two scripts with the `--write` flag only to regenerate tables in a working copy. The [native log](checks/native.log) records a fresh comparison of all 60,928 GUI frames and the local solver checks.

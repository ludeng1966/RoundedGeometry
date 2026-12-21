# What Clearance Determines for Shared-Reference Rounded Addition Guards

This directory contains the deterministic reproducibility suite, certificate checks, standalone zero-hint witness synthesizer (`evidence/synthesize_witness.py`), Waymo Open Dataset two-scan arithmetic verifier (`evidence/waymo_check.py` + `evidence/waymo/`), critical-layer counterexample readbacks (pp. S1–S4, archived as C1–C4), Dear ImGui 1.91.9b native replay drivers, airborne PDAL/USGS LiDAR / LAZ voxel controls, Z3 `QF_FP` local arithmetic queries, and figure/supplement data checks for Paper 1 (*What Clearance Determines for Shared-Reference Rounded Addition Guards*, FMSD). The shared `RoundedGeometry 2.4` Lean 4.37.0 core resides at the [repository root](../../README.md), `CriticalLayers 1.0.0` and `SceneCheck.lean` reside in [`../../critical_layers/`](../../critical_layers/CriticalLayers/THEOREMS.md), and `CrossPaper.lean` resides in [`../../Unified/CrossPaper.lean`](../../Unified/CrossPaper.lean) (isolated replay harness in [`../../bridge/verify.py`](../../bridge/verify.py)).

**Reading route.** Figures 1–2 separate loss of a numerical endpoint from loss of a labelled connection. Theorems 7–10 establish recovery in a regular gap, the two-level binary32 family, simultaneous coding and the fixed-height count. Theorem 11 binds a report to a given scene under explicit evidence hypotheses. Theorem 12 concerns accepted individual witnesses. A complete quotient certificate reports `C0,T0,C1,T1`; the path tests in Table 1 are in the different order `T1,T0,TL`.

## Critical layers: results, proofs and replay

The [paper-to-Lean map](evidence/LEAN_MAP.md) gives file and line references, including the distinction between feasibility for **some** grid and truth for a **named** program. The two copies of the shared library are byte-identical. Each upstream release has its own relative build paths and integrity manifest. They are retained intact so no external path, network fetch or editing of a proof project is necessary.

~~~sh
python -B check.py --critical
python -B ../../critical_layers/CriticalLayers/verify.py --integrity
python -B check.py --layers
python -B check.py --scene
~~~

Run each suite separately. For a clean rebuild run `--layers` before `--scene` on a fresh extraction. Use a short directory on Windows. The latter two commands require the complete Lean 4.37.0 toolchain including both fresh checkers. The Python-only `--critical` command checks the shipped records, redoes all 64 substitutions, enumerates 32,768 masks, tests the three-pin counterexample and checks both motion orders on an L-shaped grid. It also compares the generated rows and matrix with the typeset inputs. Use `python -B evidence/layer_checks.py --refresh` only to regenerate those inputs in a working copy.

* `--layers` runs the pinned library verifier, including its review statements, audits, two kernel replays, grid regeneration and executable tests. It compares the resulting inputs and primary records with their archived copies. This is the slower, independent route to the observations read by `--critical`.
* `--scene` builds the small comparison module over that library, checks the dependencies of the two theorems, runs all 64 comparisons plus zero/height controls and replays the new object in both modes. Its generated files live under the dependency's ignored `.lake/` directory. It does not modify the pinned sources.
* The ordinary `check.py` run includes the new C-series readback as well as the application and certificate controls. A Lean proof of a conditional comparison does not authenticate an external table or a data file.

## Experimental supplement

In the typeset submission supplement, the 16 pages form a single continuous series S1–S16 (Tables S1–S20, Figures S1–S6), unifying the archived C1–C4 critical-layer pages (now S1–S4, Tables S1–S4), the archived S1–S9 application, solver, and certificate-mutation pages (now S5–S13, Tables S5–S17), and the Waymo two-scan comparison pages (now S14–S16, Tables S18–S20, verified by `evidence/waymo_check.py` and raw-TFRecord extractor `evidence/waymo/extract_waymo.py` against [`evidence/waymo/`](evidence/waymo/README.md)). Script flags and archived data filenames retain their historical `C`/`S` identifiers below for backwards-compatible replay. Also invoked automatically by `python -B check.py` is `evidence/synthesize_witness.py`, which synthesizes verified route, diagonal-cut, and recursive KD-tree hyperplane-barrier certificates directly from raw `.stmt`/`.rstmt`/`.las100` scene files across ten 2-D to 17-D benchmarks (verified live by `rn32_margin_checker` when built).

* Figure 9 and Table S1 use twelve compressed CSV files in `evidence/gui/traces/`. Each observation is counted within one configuration. The 412 missed hovers are from one 6,592-frame global trace. The 60,928 total counts all configurations, including repeated inputs. Frame indices start at zero. The two within-page warm-up frames and the two cross-page warm-up frames per run are excluded.
* Table S2 counts a point once per width when any coordinate has the wrong index. `evidence/experiments.py` reads the bundled LAS, checks the original `voxel.csv` and tests all 6,400 local offsets at each of five widths against the arithmetic assumptions of `VoxelBinning.voxelFloor`. The experiment uses a standalone driver and makes no claim about a PDAL implementation.
* Table S3 uses all 165 saved process measurements. The displayed ratio uses medians before rounding. No timings are regenerated.
* The standard check recomputes the frame outcomes, voxel counts and timing rows and compares the resulting TeX sources. Run `python -B evidence/experiments.py --write` in an editable copy only to regenerate these files.
* For a full frame comparison, run `python -B check.py --gui` with a C++17 compiler. Set `CXX` to the executable path if needed. The native replay uses `-O2 -fno-fast-math -ffp-contract=off` and builds in a temporary directory. The drivers are the original `cross_gui.cpp` and the within-page frame loop extracted from `oss_geometry_controls.cpp` with the four original calls. The included unmodified Dear ImGui 1.91.9b core files come from the historical source archive (tar.gz SHA-256 `8e1bbc76c71d74fef2fb85db7e7ca8eba13d6a86623c54992b60162db554ffdb`). License and notices are in `evidence/gui/imgui-1.91.9b/LICENSE.txt` and the bundled headers.

## Reproduce the evidence

Use Python 3.12 with assertions enabled. The first command verifies file hashes on a fresh extraction. Run it before recompiling the bibliography or editing files. A plain run uses only the Python standard library. The remaining commands add the optional tools. The flags can also be used separately.

~~~sh
python -B check.py --integrity
python -B check.py
python -B check.py --lean --live --gui
python -B check.py --unified
python -B check.py --bridge
~~~

* `--lean` needs Lean 4.37.0 with Lake, leanchecker and leanchecker-paranoid. The project depends only on the toolchain. It builds from the repository root, rechecks `RN32Proof`, prints axiom dependencies for the 87 selected declarations in `Audit.lean` and runs `evidence/reference.py` plus `evidence/replay.py`. Expect 19 decisions, including six deliberate rejections. The verifier runs both complete kernel replays with `--fresh`. A first build may take several minutes.
* `--unified` verifies the shared root project. It checks its import inventory, runs both kernel replays with `--fresh`, audits all 1,269 declarations across 297 modules in `RoundedGeometry 2.4`, and runs all 7 compiled CLI regression suites. This project is supplied in both paper packages. The [proof and reproduction guide](evidence/VERIFICATION.md) maps results to modules and describes the scope of the audits.
* `--bridge` checks the 13 declarations of `../../Unified/CrossPaper.lean` in a clean copy of the shared project. It includes both fresh kernel replays. The paper uses this extension in Section 8.4, Proposition 2 and Appendix E. The original certificate interface is unchanged.
* `--live` requires an x86-64 C++17 compiler and Z3. The tested versions were Clang 21.1.4 and Z3 4.13.4 on Windows x86-64. Set `CXX` and `Z3_BIN` to executable paths if needed. The script disables contraction and fast math. It regenerates 86 solver inputs from the native program, checks the regenerated text and runs Z3 on all 104 inputs.
* Direct script calls use the same Python interpreter. `--write` is reserved for regenerating the recorded outputs of the individual figure, critical-radius, handoff and motion scripts in a working copy. Ordinary checks compare with the supplied files.

## Evidence map

All paths in this table are relative to `evidence/`.

| Paper | Inputs and executable check | Result to look for |
|---|---|---|
| Figures 2, 4 and 5, Tables 2–3 and pages C1–C4 | `layer_checks.py` reads the input words, stored labels and matrices; `scene/Replay.lean` evaluates the comparison. | Only the closed pair answer at 5/2 differs on the two marked pins of roof-3 and roof-7. There are 8 correct assignments, 8 pair-only errors, 24 diagonal-only errors and 24 of both kinds. |
| Figure 1 and Table 1 | `endpoint_pair.py` compares `pair_cells.json` with both generated drawings under `../figures/`. `critical.py` independently uses one-sided and closed interval images. | The narrow and wide triples at radius two are 001 and 011. The two displayed event lists are in `data/critical.json`. The four positive-radius patterns occur over 144 choices of guard half-width and fixed pin pair. |
| Figure 3 | `figure_checks.py` reads `figures/profiles.tex` and tests the plotted segments and vertices against the interval images in `critical.py`. | On the diagonal at radius two the narrow guard fails at 4 and 12. The wide guard passes throughout. |
| Corollary 1 and Table S12 | `stability.py` | Follow the inclusion on a common refinement for all three tracks. At the first collision, three components have the same image. |
| Section 8.4 and Table S13 | `process_records.py` and `checks/benchmark.json` | Compare native solver and certificate runs from RoundedGeometry 1.0 and 2.0. Recheck the archived inputs and verdicts against the recorded 2.3 baseline and the unified 2.4 release. |
| Proposition 2, Figure S2 and Table S11 | `marked_counts.py` and `bridge/CrossPaper.lean` | The script contracts the archived component labels before joining two markers. It tests 8,186,724 positive-radius trials, including coincident and missing pins. |
| Figure 6 and Table S10 | `reference.py` and `unified/tests/reference.py` | Both endpoint solvers see just the two-pin scene. The query columns follow from `Unified.both_reports`. |
| Sections 2.2 and D.1 | `seam.py`, the hexadecimal and rational versions of `data/seam_handoff_2d`, `seam_return.rstmt` and `seam_max.cert` in `data/` | Fourteen enumerations. At two units the same grid loses six cells under separate coverage. The joint maximum is three units of 2^-27. The box-face primitive inspects the first pin, so the maximum witness uses the reversed segment. The script checks this reversal exactly. |
| Figure 8, Proposition 4 and Section C.3 | `barrier.py` uses `data/BarrierTree.json`, `data/projection.json` and the five-dimensional statement. `figure_checks.py` computes the projections over all 81 target strata, including the excluded lower endpoint 215. `replay.py` reads the wire certificate `data/hcut.cert`. | Four complete arms remain admissible. Of 22 leaves, 4 lie below, 5 above and 13 realize a bad tuple. |
| Table 6 | `partitions.py` and `exact.py` recompute all cells, including the rejected cells, from the statements. | The raw and interior count/decision pairs are 3040, 1110, 1111, 2020 and 2020 in table order. Only the first three rows have a second, accepted full quotient check. |
| Eight-dimensional maximum | `handoff.py` checks `data/path.json` against `data/sensor_handoff_8d.rstmt` and reconstructs `data/sensor_max.cert`. | Three enlarged boxes with 66, 19 and 50 leaves. The alternative Lean witness uses 21 pieces, of which seven require 398,400 tuples in total. The upper obstruction uses the seventh channel. |
| Figure 7 and Table 5 | `motion.py` starts from `data/cloud.las` and checks both input files. `data/displacement.json` gives all bad intervals in ticks, with separate endpoint flags. | Decimal centimetres give 7/800 m and 18/25 m. Exact decoding of the supplied binary64 patterns gives 9395241/1073741824 m and 24159191/33554432 m. In each pair the first value is an excluded supremum and the second is a violation length. |
| Right-edge control and Table S3 | `motion.py` checks the two failing probes, the six rows of `data/box2d_rebasing_control.csv` and all 165 stored launches in `data/paired_refinement_165_trials.json`. | The two rounded right edges have bit patterns 44000001 and 44000664. Ratios use unrounded medians. The table displays values rounded to two decimals with ties rounded up. No time measurement is regenerated. |
| Local arithmetic | `local_checks.py` with `local/`. The first 86 records include 63 safe centers, 22 arithmetic failures and one rational box exit. The remaining 18 include 16 safe and two failed cases. | Of 104 queries, 79 are unsatisfiable and 25 satisfiable. The box exit accounts for one satisfiable result. The eight-dimensional midpoint lies halfway between the two interior waypoints. A local solver response concerns one center. |

The LAS sample is the PDAL 2.8.4 test file `1.2-with-color.las`, SHA-256 `1d3e00eae856bffa6e55778dbfc05bdedc992504c64dbf366d5fd2eb6489ee45`. The Box2D 2.4.1 source driver `evidence/box2d_rebasing_control.cpp` can be linked against that release in a separate build directory. It writes a CSV in the execution directory. The focused checks use the recorded CSV. Applicable notices are in `evidence/data/`. The software license is the repository's top-level [Apache License 2.0](../../LICENSE). Class and bibliography files retain their own notices.

## Replaying the four investigations on S3–S6

The following commands run from the archive root. Use a short extraction path on Windows. The integrity pass checks the release files before any edit. The ordinary check also validates the new tables against the supplied records. The experiments option runs just the four new studies and checks the regenerated records byte for byte after newline normalization.

~~~sh
python -B check.py --integrity
python -B check.py --experiments
~~~

Use Python 3.10 or later with assertions enabled, Lean 4.37.0 with lake on PATH, and a C++17 compiler with GCC-style options on PATH or named by CXX. The run used CPython 3.12.14 and Clang 21.1.4 targeting Windows x86-64, default round-to-nearest, no fast math and no contraction. JOBS controls concurrency for the independent Lean processes. The default is three. No graphics backend, credentials or project checkout is required.

The native LAZ inputs and a lossless unpacking of the signed integer XYZ fields are both included. For a second replay that verifies the unpacking, install the packages in `evidence/extra/requirements-decode.txt` in a separate Python environment, then use the following command. The rest of the workflow uses the standard Python library.

~~~sh
python -B check.py --experiments --decode
~~~

The stored JSON is in `evidence/extra/records/`. Each named Python program under `evidence/extra/` also runs separately. Build `rn32_margin_checker` at the repository root (`lake build rn32_margin_checker`) first for the injection program. The normal entry point compares results without changing the supplied evidence. The individual scripts' optional `--write` switch is for rebuilding a working copy only.

* `endpoints.py` enumerates center strata with integer quarter ticks. Each record contains the component labels of the 441 integer pins in lexicographic order, with zero for an infeasible pin. The radius field r2 is twice the radius. The modes -1, 0 and 1 mean strict clearance, the actual closed perturbation and the open perturbation. The latter is omitted at zero. Connected pin pairs are determined by equality of positive labels. Repeated pins and pairs at different widths are retained.
* `inject.py` regenerates the six witnesses and all edits. Each record contains the statement, radius, edit, SHA-256 of the normalized certificate bytes, exit code and actual checker response. Claim fields are C0,T0,C1,T1. Partitions 3 and 4 denote the two line blocks after the cuts. Indices are zero based. Controls rename all occurrences of one label pair simultaneously. A depth edit at a root removes depth zero, while at a nonroot it adds another zero. A rank edit uses a homogeneous target tuple. The negative results concern submitted witnesses, including failed proofs of otherwise true claims.
* `phase.py` creates prediction masks first, then builds the bundled Dear ImGui implementation with `phase.cpp` and `clipper.cpp`. Hexadecimal bit t is frame t, least significant first. Warm-ups and the 40 clipper configurations are separate from the 65,536 badge frames. The clipper uses three million rows, zero window padding and four pixels of inter-item spacing. In explicit mode there is no measurement of row zero, so delta is a placeholder zero. Each recorded range is the last positive-start range of the measured frame.
* `tiles.py` reads the five public roots and the earlier PDAL test. The order of strategies is global, after conversion and before conversion. For each width the axis counts can overlap. Each mask digest hashes one byte per point with x, y and z as bits 0, 1 and 2. The final width is a separate non-dyadic test. The script also creates and parses two binary STL streams in memory.
* `derived.py` reconstructs the new table rows and checks the quoted totals. The complete commands work offline with the toolchains installed. The public data and original source provenance are documented in [the data notes](evidence/extra/DATA.md).

## Proof boundary

The standalone project verifies the limiting path, contact criterion, rational candidate set, exhaustive reference solver and certificate implications. The shared project adds regular-grid transport, continuous versus polygonal component counts and both margin queries. CriticalLayers extends it with the common core, geometric lower bounds and optimal encodings. The added `SceneCheck` module requires established heights and labelled tests at those heights. For the free and prescribed motions, the continuous violation length follows from the wall argument in Section 9, not solely from the finite Lean count. The mixed-precision error theorem concerns the specified operations in Appendix D.

The wider historical suite is identified by `fmsd_rn32_certified_margin_repair.zip`, SHA-256 `884891e5e0bb97026964d3d8e55e60e13a6d7721274a15285c12abced6963535`. Its `run_artifact_check.py --full` covers additional native and software controls. The present selection includes new checks and witnesses. The historical archive alone does not reproduce those additions.

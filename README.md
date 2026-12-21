# RoundedGeometry 2.4 — Unified Lean 4 Formalization & Reproducibility Suite

`RoundedGeometry` is the unified, zero-custom-axiom **Lean 4.37.0** formalization and deterministic experimental reproducibility repository accompanying two companion papers on floating-point rounding geometry, critical clearance topology, and connected-component complexity:

1. **Paper 1 (FMSD)** — *What Clearance Determines for Shared-Reference Rounded Addition Guards*
   - Characterizes what the boundary-clearance field and multi-radius component counts of fixed-precision (`binary32`) shared-reference rounded addition guards determine across closed-cube perturbations: strong deformation retraction onto a single closed core across collision-free regular intervals (Theorem 7, Corollaries 1–2), clearance-field uniqueness without singleton box clipping (Proposition 1) versus unlabelled reachability ambiguity across an eight-program `binary32` two-level family under midpoint cuts (Theorem 8), exact Bell-number coding capacity $B_n$ and $2^n B_n$ across all radii simultaneously (Theorems 9–10), $O(n)$-witness scene-binding via spanning forests, bipartite cut barriers, and marked-component parity (Proposition 2, Theorem 11), and kernel-verified path, oblique plane-barrier, eroded-quotient, PDAL/USGS/Waymo LiDAR, and mixed-precision origin-rebasing checkers paired with an automatic witness synthesizer (Theorems 3, 5, 6, 12, and Equation (35)).
2. **Paper 2 (TCS)** — *Counting Components of Rounded Addition Guards in Three Dimensions*
   - Classifies two-point reachability and connected-component counting for three-dimensional shared-operand rounded addition guards across both the accepted set and its ambient interior, at radius zero and under positive rational $L_\infty$ erosion: polynomial-time phase-compressed dynamic programming under bounded multi-scale interactions versus exponential full-list boundary templates (Section 3, mechanized in `Span*.lean`), polynomial-time canonical list decoding, single-query `#P` separations, and $\mathrm{GapP} \iff \mathrm{NP} \subseteq \mathrm{SPP}$ on isolated parallel-row slices and two-terminal serial chains (Sections 4–5, mechanized in `Rows*.lean` and `artifacts/tcs/evidence/Upgrade.lean`), `PSPACE`-completeness of reachability and count parity alongside nonadaptive `FPSPACE(poly)`-completeness of exact counting via nested quantifier slice blocks (Section 6, mechanized in `RoundedGuards/` and `Unified/CountingQueries.lean`), a sharp $> 2\varepsilon$ cell-width invariance threshold and translated-union parity readout (Theorems 7.1–7.4, mechanized with `Unified/CrossPaper.lean`), and both `PromisePSPACE`-completeness of critical attainment and unpromised `PSPACE`-completeness of critical spectra at supremum $1$ even when both probes remain safe at $1$ (Theorem 7.5 and Corollary 7.6, mechanized in `Unified.Rails.Endpoint`, `Upgrade.Spectra`, and `tcs_tm_extension/`).

Canonical shared Lean source revision (covering all **297** core proof modules and **7** CLI adapters, with **1,269** audited declarations in [Audit.lean](Audit.lean)):
`b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`.

---

## Repository Layout

```text
.
├── RoundedGeometry.lean      # Top-level shared Lean 4 entry point (297 modules, 1,269 audited declarations)
├── RN32Proof.lean            # Paper 1 (FMSD) standalone theory entry point (114 modules, 87 audited declarations)
├── Unified.lean              # Unified IEEE-754 ranks, regular filtrations, counting queries & CrossPaper bridge
├── Audit.lean                # Axiom audit script (permits only propext, Classical.choice, Quot.sound)
├── lakefile.lean             # Lake 4.37.0 build configuration (5 libraries, 7 native CLI executables)
├── lean-toolchain            # Pinned leanprover/lean4:v4.37.0 (zero external dependencies)
├── release.json              # Canonical module inventory, CLI targets, and source revision digest
├── SHA256SUMS                # SHA-256 integrity manifest for the shared Lean 4 core & CLI fixtures
├── GeometryCore/             # Shared L_infty norm, continuous arcs, polygonal paths & closed-cube erosion
├── RN32Proof/                # Paper 1 (FMSD) candidate search, certificates, LiDAR & mixed-precision proofs
├── RoundedGuards/            # Paper 2 (TCS) Sections 3–7: Span*, Rows*, QBF slice blocks & sharp width bounds
├── Unified/                  # Unified floating-point semantics, regular-gap isotopy, CountingQueries, CrossPaper & Endpoint
├── cli/                      # 7 Lean console executables (rn32_*, guard_words, row_words, rounded_reference)
├── tests/                    # Native CLI & rounding regression drivers (incl. compare_words.py & compare_rows.py)
├── bridge/                   # Isolated dual-kernel replay harness for Unified/CrossPaper.lean (13 declarations)
├── critical_layers/          # Paper 1 CriticalLayers 1.0.0 library (110 modules) + scene/SceneCheck.lean
├── tcs_tm_extension/         # Paper 2 multitape TM & Phase-Writer overlay (285 modules, 3,425 declarations, 48 results)
├── artifacts/
│   ├── fmsd/                 # Paper 1 & Supplement (S1–S16) checks, witness synthesizer, Waymo/LAS/LAZ, ImGui & Z3 suites
│   └── tcs/                  # Paper 2 & Supplement (S1–S7) slice scanner, forward block flooding, ablations & phase DAG bench
├── release/                  # Templates for exporting standalone FMSD, TCS, or Endpoint Lean archives
├── docs/zh/                  # Archived Chinese mathematical notes and Chinese overview
├── verify.py / .cmd / .sh    # Integrity check, clean Lake build, dual fresh kernel replay & axiom audit
├── export.py                 # Standalone package exporter (--paper FMSD / TCS / Endpoint)
├── benchmark.py              # Paired timing benchmark driver
├── CITATION.cff              # Repository and companion-paper citation metadata
└── LICENSE                   # Apache License 2.0 (third-party fixture notices retained in place)
```

---

## Theorem & Documentation Maps

- **Shared Unified Semantics, Counting Queries & Filtrations**: [THEOREMS.md](THEOREMS.md)
- **Paper 1 (FMSD) Theorem Map**: [FMSD_THEOREMS.md](FMSD_THEOREMS.md), [critical_layers/README.md](critical_layers/README.md), and [artifacts/fmsd/README.md](artifacts/fmsd/README.md)
- **Paper 2 (TCS) Complete Sections 3–7 Theorem Map (469 Declarations + TM Overlay)**: [TCS_THEOREMS.md](TCS_THEOREMS.md), [tcs_tm_extension/README.md](tcs_tm_extension/README.md), and [artifacts/tcs/README.md](artifacts/tcs/README.md)
- **Unit-Supremum Promised Reachability (`Unified.Rails.Endpoint`, Paper 2 Theorem 7.5)**: [ENDPOINT.md](ENDPOINT.md)
- **Cross-Paper Marked-Component & Parity Bridge (`CrossPaper`)**: [Unified/CrossPaper.lean](Unified/CrossPaper.lean)
- **Chinese Reference Notes**: [docs/zh/README.md](docs/zh/README.md) and [docs/zh/proof/](docs/zh/proof/)

---

## Quick Start & Full Verification

### Requirements
- **Python 3.10+** (standard library only; keep assertions enabled—do **not** pass `-O`).
- **Lean 4.37.0** (including `lake`, `leanchecker`, and `leanchecker-paranoid`) for formal proof compilation and fresh kernel replays. If Lean is not on `PATH`, set `LEAN_BIN` to its `bin` directory.
- *Optional (for Paper 1 native C++17 / SMT replay)*: an x86-64 C++17 compiler (`-O2 -fno-fast-math -ffp-contract=off`) and Z3 (`4.13.4` tested).

### 1. Fast Integrity & Python-Only Experimental Suites (No Lean Build Needed)

```sh
# Verify SHA-256 manifests and import closures
python -B verify.py --integrity
python -B critical_layers/CriticalLayers/verify.py --integrity
python -B artifacts/fmsd/check.py --integrity
python -B artifacts/tcs/check.py --integrity
python -B tcs_tm_extension/verify_extension.py --integrity

# Reproduce Paper 2 (TCS) geometric scans, Theorem 7.5 sandwich checks, and Supplement S1–S7
python -B artifacts/tcs/check.py
python -B artifacts/tcs/check.py --experiments
# Add --full to rescan all 75 3D QBF instances from scratch

# Reproduce Paper 1 (FMSD) critical-layer readbacks, witness synthesis, Waymo two-scan checks, and Supplement S1–S16
python -B artifacts/fmsd/check.py
python -B artifacts/fmsd/check.py --critical
```

### 2. Full Lean 4.37.0 Build, Dual `--fresh` Kernel Replay & Axiom Audits

```sh
# 1. Shared RoundedGeometry 2.4 core (297 modules, 7 CLIs, 1,269 audited declarations + native regressions)
python -B verify.py
# (Use --proofs to skip native CLI regressions, or --serial on memory-constrained machines.)

# 2. Isolated replay of the 13 CrossPaper bridge declarations
python -B bridge/verify.py

# 3. Paper 1 CriticalLayers 1.0.0 (110 modules) and named-scene comparator SceneCheck.lean
python -B artifacts/fmsd/check.py --layers
python -B artifacts/fmsd/check.py --scene

# 4. Paper 2 Lean-to-Python 202,440-endpoint QBF check, 40,384-endpoint row/serial check, Theorem 7.5 & R4.9 Upgrade.lean (33 theorems)
python -B artifacts/tcs/check.py --lean
python -B artifacts/tcs/check.py --upgrade

# 5. Paper 2 multitape TM & Phase-Writer overlay (285 modules, 3,425 declarations, 48 focused results + dual --fresh replays)
python -B tcs_tm_extension/verify_extension.py
```

### 3. Exporting Standalone Per-Paper Lean Bundles

To extract self-contained Lean 4 packages along exact `import` closures (FMSD: 114 modules / 87 audits; TCS: 90 modules / 469 audits; Endpoint: 171 modules / 454 audits) into a new external directory:

```sh
python -B export.py --paper FMSD TCS Endpoint --out ../exported_bundles
```

---

## Trusted Computing Base & Scope Boundaries

- **Real Geometry Hypothesis**: Continuous topological statements quantify explicitly over linearly ordered fields satisfying the least-upper-bound property (`RN.CompleteD K`), without axiomatizing floating-point rounding, wire incidences, or cellular homology.
- **Axiom Gate**: Every audited theorem in `Audit.lean` (1,269, including the 13 `CrossPaper` bridge declarations), `critical_layers/CriticalLayers/Audit.lean` (1,899), `critical_layers/scene/Audit.lean` (8), `artifacts/tcs/evidence/UpgradeAudit.lean` (33), and `tcs_tm_extension/ExtensionIndex.lean` (3,425 declarations / 2,075 theorems, including all 48 principal results in `tcs_tm_extension/ResultAudit.lean`) is checked to depend exclusively on subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with both `leanchecker --fresh` and `leanchecker-paranoid --fresh` replaying the full root environment closures from scratch.
- **Formal vs. Paper Boundaries**: In Paper 2, Lean formalizes the Section 3 seam algebra, phase recurrence, compressed evaluation DAGs, and two-track exponential boundary-template lower bounds (`Span*.lean`); the Section 4–5 parallel-row and serial-chain physical component counts, monotone 2-CNF / parsimonious NAND-circuit single-query reductions, accepting-tree witness depth bounds, and parametric `NP ⊆ SPP` gap construction (`Rows*.lean`); and the Section 6–7 3D QBF reductions, bitwise counting-query reconstruction (`Unified/CountingQueries.lean`), sharp cell-width threshold, exact probe spectra, de Bruijn QBF normalization, rule-writer transition counts, and bounded-countdown search state widths. In addition, the `tcs_tm_extension/` overlay (285 modules, 3,425 declarations, 2,075 theorems) mechanizes standard multitape Turing-machine bounds (including autonomous halting counterparts) for Theorem 3.2 (raw-bitstring periodicity-certificate extraction, $V \cdot \mathrm{poly}(s)$ DAG writer, and polynomial-time candidate verifier), Section 5 two-pillar serial chains (full-string single-`#P`-query metric completeness and `GapP ⇔ NP ⊆ SPP`), and Section 7 unpromised full-string `PSPACE`-completeness with arbitrary real radii. Explicit multitape control tables for parallel-row Theorem 4.3 and general-list `FPSPACE(poly)` (Theorem 1.1) remain paper arguments built on the baseline Lean reductions. Compiler toolchains, OS I/O, and external C++17 / Python / Z3 drivers lie outside the Lean kernel TCB.

---

## License

This repository is distributed under the [Apache License, Version 2.0](LICENSE) (also provided in [LICENSE-FMSD](LICENSE-FMSD) and [LICENSE-TCS](LICENSE-TCS) for standalone exported bundles). Third-party benchmark inputs and headers retain their upstream licenses; see [tests/data/PDAL-LICENSE.txt](tests/data/PDAL-LICENSE.txt) and [artifacts/fmsd/evidence/gui/imgui-1.91.9b/LICENSE.txt](artifacts/fmsd/evidence/gui/imgui-1.91.9b/LICENSE.txt).

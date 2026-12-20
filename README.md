# RoundedGeometry 2.3 — Unified Lean 4 Formalization & Reproducibility Suite

`RoundedGeometry` is the unified, zero-custom-axiom **Lean 4.37.0** formalization and deterministic experimental reproducibility repository accompanying two companion papers on floating-point rounding geometry, critical clearance topology, and connected-component complexity:

1. **Paper 1 (FMSD)** — *What Clearance Determines: Critical Topology and Certified Reachability in Rounded Programs*
   - Characterizes what the boundary-clearance field and multi-radius component counts of a fixed-precision (`binary32`) program determine across closed-cube perturbations: strong deformation retraction onto a single closed core across collision-free regular intervals (Theorem 7, Corollaries 1–2), unlabelled reachability ambiguity across an eight-program `binary32` two-level family at shifted-wall collisions (Theorem 8), exact Bell-number coding capacity $B_n$ and $2^n B_n$ across all radii simultaneously (Theorems 9–10), scene-binding via marked-component parity (Proposition 2, Theorem 11), and kernel-verified path, oblique plane-barrier, eroded-quotient, and mixed-precision origin-rebasing checkers (Theorems 3, 5, 6, 12, and Equation (35)).
2. **Paper 2 (TCS)** — *Counting Components of Rounded Addition Guards in Three Dimensions*
   - Classifies two-point reachability and connected-component counting for three-dimensional shared-operand rounded addition guards across both the accepted set and its ambient interior, at radius zero and under positive rational $L_\infty$ erosion: polynomial-time phase-compressed dynamic programming under bounded multi-scale interactions versus exponential labelled boundary templates (Section 3), `#P` separations on isolated parallel-row slices and two-terminal serial chains with the $\mathrm{NP} \subseteq \mathrm{SPP}$ barrier (Sections 4–5), `PSPACE`-completeness of reachability and count parity alongside `FPSPACE(poly)`-completeness of exact counting via nested quantifier slice blocks (Section 6), a sharp $> 2\varepsilon$ cell-width invariance threshold and translated-union parity readout (Theorems 7.1–7.4), and promise-preserving `PSPACE`-completeness of critical attainment at supremum $1$ even when both probes remain strictly safe at $1$ (Theorem 7.5).

Canonical shared Lean source revision (covering all 268 core proof modules and 6 CLI adapters):
`1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c`.

---

## Repository Layout

```text
.
├── RoundedGeometry.lean      # Top-level shared Lean 4 entry point (268 modules, 887 audited declarations)
├── RN32Proof.lean            # Paper 1 (FMSD) standalone theory entry point (87 audited declarations)
├── Unified.lean              # Unified IEEE-754 ranks, regular filtrations & unit-promise extensions
├── Audit.lean                # Axiom audit script (permits only propext, Classical.choice, Quot.sound)
├── lakefile.lean             # Lake 4.37.0 build configuration (5 libraries, 6 native CLI executables)
├── lean-toolchain            # Pinned leanprover/lean4:v4.37.0 (zero external dependencies)
├── release.json              # Canonical module inventory, CLI targets, and source revision digest
├── SHA256SUMS                # SHA-256 integrity manifest for the shared Lean 4 core & CLI fixtures
├── GeometryCore/             # Shared L_infty norm, continuous arcs, polygonal paths & closed-cube erosion
├── RN32Proof/                # Paper 1 (FMSD) candidate search, certificates, LiDAR & mixed-precision proofs
├── RoundedGuards/            # Paper 2 (TCS) 3D quantifier-block guard reductions & sharp width bounds
├── Unified/                  # Unified floating-point semantics, regular-gap isotopy & Theorem 7.5 machine
├── cli/                      # 6 Lean console executables (rn32_*, guard_words, rounded_reference)
├── tests/                    # Native CLI & rounding regression drivers and fixtures
├── bridge/                   # Cross-paper bridge CrossPaper.lean (13 audited declarations) + verify.py
├── critical_layers/          # Paper 1 CriticalLayers 1.0.0 library (110 modules) + scene/SceneCheck.lean
├── artifacts/
│   ├── fmsd/                 # Paper 1 & Supplement (C1–C4, S1–S9) checks, Dear ImGui, LAS/LAZ & Z3 suites
│   └── tcs/                  # Paper 2 & Supplement (S1–S6) slice scanner, forward block flooding & ablations
├── release/                  # Templates for exporting standalone FMSD, TCS, or Endpoint Lean archives
├── docs/zh/                  # Archived Chinese mathematical notes and Chinese overview
├── verify.py / .cmd / .sh    # Integrity check, clean Lake build, dual fresh kernel replay & axiom audit
├── export.py                 # Standalone package exporter (--paper FMSD / TCS / Endpoint)
├── benchmark.py              # Five-suite paired timing benchmark driver
├── CITATION.cff              # Repository and companion-paper citation metadata
└── LICENSE                   # Apache License 2.0 (third-party fixture notices retained in place)
```

---

## Theorem & Documentation Maps

- **Shared Unified Semantics & Filtrations**: [THEOREMS.md](THEOREMS.md)
- **Paper 1 (FMSD) Theorem Map**: [FMSD_THEOREMS.md](FMSD_THEOREMS.md), [critical_layers/CriticalLayers/THEOREMS.md](critical_layers/CriticalLayers/THEOREMS.md), and [artifacts/fmsd/README.md](artifacts/fmsd/README.md)
- **Paper 2 (TCS) Theorem Map**: [TCS_THEOREMS.md](TCS_THEOREMS.md) and [artifacts/tcs/README.md](artifacts/tcs/README.md)
- **Unit-Supremum Promised Reachability (`Unified.Rails.Endpoint`, Paper 2 Theorem 7.5)**: [ENDPOINT.md](ENDPOINT.md)
- **Cross-Paper Marked-Component & Parity Bridge (`CrossPaper`)**: [bridge/CrossPaper.lean](bridge/CrossPaper.lean)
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

# Reproduce Paper 2 (TCS) geometric scans, Theorem 7.5 sandwich checks, and Supplement S1–S6
python -B artifacts/tcs/check.py
python -B artifacts/tcs/check.py --experiments
# Add --full to rescan all 75 3D QBF instances from scratch

# Reproduce Paper 1 (FMSD) critical-layer readbacks, certificate controls, and Supplement C1–C4 / S1–S9
python -B artifacts/fmsd/check.py
python -B artifacts/fmsd/check.py --critical
```

### 2. Full Lean 4.37.0 Build, Dual `--fresh` Kernel Replay & Axiom Audits

```sh
# 1. Shared RoundedGeometry 2.3 core (268 modules, 6 CLIs, 887 audited declarations + native regressions)
python -B verify.py
# (Use --proofs to skip native CLI regressions, or --serial on memory-constrained machines.)

# 2. Cross-paper bridge CrossPaper.lean (13 audited declarations + dual fresh kernel replays)
python -B bridge/verify.py

# 3. Paper 1 CriticalLayers 1.0.0 (110 modules) and named-scene comparator SceneCheck.lean
python -B artifacts/fmsd/check.py --layers
python -B artifacts/fmsd/check.py --scene

# 4. Paper 2 Lean-to-Python 202,440-endpoint guard comparison & Theorem 7.5 endpoint export check
python -B artifacts/tcs/check.py --lean
```

### 3. Exporting Standalone Per-Paper Lean Bundles

To extract self-contained Lean 4 packages along exact `import` closures (for FMSD, TCS, or the Theorem 7.5 `Endpoint` subproject) into a new external directory:

```sh
python -B export.py --paper FMSD TCS Endpoint --out ../exported_bundles
```

---

## Trusted Computing Base & Scope Boundaries

- **Real Geometry Hypothesis**: Continuous topological statements quantify explicitly over linearly ordered fields satisfying the least-upper-bound property (`RN.CompleteD K`), without axiomatizing floating-point rounding, wire incidences, or cellular homology.
- **Axiom Gate**: Every audited theorem in `Audit.lean` (887), `bridge/BridgeAudit.lean` (13), `critical_layers/CriticalLayers/Audit.lean`, and `critical_layers/scene/Audit.lean` is checked to depend exclusively on subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with both `leanchecker --fresh` and `leanchecker-paranoid --fresh` replaying the full root environment closures from scratch.
- **Formal vs. Paper Boundaries**: In Paper 2, Lean formalizes the 3D guard reductions, sharp cell-width threshold, exact probe spectra, de Bruijn QBF normalization, rule-writer transition counts, and bounded-countdown search state widths; phase compression (Section 3), restricted-family `FP`/`#P` reductions (Sections 4–5), and multitape Turing-machine bit/tape accounting remain mathematical proofs in the manuscript. Compiler toolchains, OS I/O, and external C++17 / Python / Z3 drivers lie outside the Lean kernel TCB.

---

## License

This repository is distributed under the [Apache License, Version 2.0](LICENSE) (also provided in [LICENSE-FMSD](LICENSE-FMSD) and [LICENSE-TCS](LICENSE-TCS) for standalone exported bundles). Third-party benchmark inputs and headers retain their upstream licenses; see [tests/data/PDAL-LICENSE.txt](tests/data/PDAL-LICENSE.txt) and [artifacts/fmsd/evidence/gui/imgui-1.91.9b/LICENSE.txt](artifacts/fmsd/evidence/gui/imgui-1.91.9b/LICENSE.txt).

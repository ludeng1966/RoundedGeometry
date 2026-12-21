# Multitape Turing-Machine & Phase-Writer Extension (`tcs_tm_extension/`)

This directory is an additive, zero-custom-axiom **Lean 4.37.0** overlay built directly on top of the unmodified `RoundedGeometry 2.4.0` library at the [repository root](../README.md) (canonical Lean source revision `b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`). It mechanizes the multitape Turing-machine complexity bounds, raw-bitstring periodicity-certificate extraction, DAG emission/verification, and autonomous-halting counterparts for Paper 2 (*Counting Components of Rounded Addition Guards in Three Dimensions*, TCS) — without modifying any baseline module or duplicating baseline source files.

- **Root entry point**: [`ReviewProofs.lean`](ReviewProofs.lean) (**285** modules including root, **3,425** named declarations, **2,075** theorems)
- **Focused principal audit**: [`ResultAudit.lean`](ResultAudit.lean) (**48** top-level results and definitions)
- **Exhaustive declaration audit**: [`ExtensionIndex.lean`](ExtensionIndex.lean) (permits only `propext`, `Classical.choice`, `Quot.sound`)
- **Paper 2 R4.7 baseline index**: [`PaperIndex.lean`](PaperIndex.lean)
- **Chinese derivation notes**: [`../docs/zh/TCS_TM_EXTENSION.zh.md`](../docs/zh/TCS_TM_EXTENSION.zh.md)

## Principal Results (48 Audited Declarations in `ResultAudit.lean`)

| Paper 2 area | Top-level Lean entry points | Source modules | Verified statement |
|---|---|---|---|
| **Theorem 3.2** (raw-bitstring phase compression) | `Wiring.Phase.Guards.Front.decomposition`, `theorem_3_2`, `circuit_correct`, `stream_ok`, `node_storage`, `Uniform.TM.theorem_3_2`, `phase_fixed`, `phase_dag` | [`Theorem32Full.lean`](Theorem32Full.lean), [`PhaseTransducer.lean`](PhaseTransducer.lean), [`PhaseDAG.lean`](PhaseDAG.lean), [`PhaseReport.lean`](PhaseReport.lean) | Derives the maximal constant-label segmentation, exact active scale count $D$, seam-by-seam periodicity certificate, and continuous two-track answers (`Margin.Components` / `RN.SameComponentD`) directly from arbitrary raw bitstrings, with a deterministic multitape Turing machine halting in $V \cdot \mathrm{poly}(s)$ steps (and polynomial time for fixed $D$). |
| **Theorem 3.2** (DAG writer & candidate verifier) | `Uniform.TM.phase_writer`, `phase_writer_fixed`, `Uniform.Writer.Interpreter.produce_ok`, `judge_ok`, `Uniform.TM.phase_verify` | [`PhaseWriter.lean`](PhaseWriter.lean), [`WriterRender.lean`](WriterRender.lean), [`WriterInterpret.lean`](WriterInterpret.lean), [`WriterJudge.lean`](WriterJudge.lean), [`WriterVerifier.lean`](WriterVerifier.lean) | Emits both track answers together with the complete $V$-node replayable summary DAG ($V(2s+5)$ bits) onto tape 2 in $V \cdot \mathrm{poly}(s)$ steps; verifies arbitrary candidate packets in polynomial time in input plus candidate length, accepting a unique canonical packet per legal input and rejecting all malformed inputs or trailing bits. |
| **Section 5** (two-pillar chains: full-string `#P` metric completeness & `GapP` barrier) | `Uniform.TM.two_pillars`, `single_sharp_query`, `counting_class`, `two_pillars_total`, `signed_iff`, `full_signed_iff` | [`TuringPillars.lean`](TuringPillars.lean), [`TuringTotal.lean`](TuringTotal.lean), [`PillarsComplete.lean`](PillarsComplete.lean), [`GeneratorGap.lean`](GeneratorGap.lean) | Proves under standard multitape Turing machines (no external SAT/closure axioms) that the zero-padded standard two-pillar generator count is metric-complete for single-`#P`-query natural-valued functions (`OneSharp`), equivalent in single-query power to `#P`, and belongs to `GapP` **if and only if** `NP ⊆ SPP`. |
| **Section 7** (arbitrary real radii & unpromised `PSPACE`-completeness) | `Unified.Rails.Endpoint.Total.feasible_iff`, `half_decision`, `sup_decision`, `Uniform.TM.space_iff`, `total_pspace` | [`TotalSpectra.lean`](TotalSpectra.lean), [`StarComplete.lean`](StarComplete.lean), [`GameCharacterization.lean`](GameCharacterization.lean), [`SpaceTranslate.lean`](SpaceTranslate.lean) | Establishes continuous connectivity equivalence for arbitrary real radii $r \ge 0$ (not restricted to rationals) and proves both unpromised full-string languages — half-open spectrum $[0,1)$ and unit supremum $\sup \mathcal{F}_0 = 1$ — are `PSPACE`-complete under standard multitape polynomial-space decision and polynomial-time many-one reductions. |
| **Autonomous halting counterparts** | `Uniform.TM.stops_iff`, `sharp_stopping`, `metric_stopping`, `call_stopping`, `one_stopping`, `gap_stopping`, `stopping_counting`, `stopping_space`, `stopping_pspace` | [`TuringHalting.lean`](TuringHalting.lean), [`TuringNormal.lean`](TuringNormal.lean) | Upgrades fixed-clock machine theorems to autonomous halting (program counter exits the finite control table) on all input bitstrings across all `#P`, `GapP`, `OneSharp`, and `PSPACE` claims. |

## Verification Commands

### 1. Fast Integrity Check (Python 3.10+ Only, No Lean Build)

```sh
python -B tcs_tm_extension/verify_extension.py --integrity
```

Verifies `tcs_tm_extension/SHA256SUMS`, the root `RoundedGeometry 2.4.0` manifest and canonical revision digest, `PaperIndex.lean`, and all 89 reified arithmetic budget definitions via [`build_fees.py`](build_fees.py).

### 2. Full Lean 4.37.0 Build, Audits, Regressions & Dual `--fresh` Kernel Replays

```sh
python -B tcs_tm_extension/verify_extension.py
```

If `.lake/build/lib/lean/RoundedGeometry.olean` has not yet been built at the repository root, the verifier automatically runs `lake build RoundedGeometry` first, then compiles all 285 extension modules into `tcs_tm_extension/out/` (ignored by Git), checks zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, runs the full 3,425-declaration and focused 48-declaration axiom audits, executes all 10 regression suites (`ReviewChecks`, `SliceChecks`, `PhaseChecks`, `TuringChecks`, `SpaceChecks`, `RailChecks`, `NodeChecks`, `GeneratorChecks`, `WriterChecks`), and runs `leanchecker --fresh` and `leanchecker-paranoid --fresh` in parallel on `ReviewProofs`. All logs are written to `tcs_tm_extension/rerun/` (ignored by Git).

## Scope Boundaries

- Continuous geometry statements quantify over linearly ordered fields satisfying `RN.CompleteD K`.
- Explicit multitape control tables for parallel-row Theorem 4.3 and general-list `FPSPACE(poly)` (Theorem 1.1) remain paper arguments built on the baseline geometric reductions (`RoundedGuards/RowsTheorems.lean` and `Unified/CountingQueries.lean`).
- Two-pillar complexity theorems take the generator encoding defined in Paper 2 Section 5.2 rather than inverting arbitrary unstructured guard lists.
- Machine step bounds govern the formalized multitape Turing machines, not physical wall-clock runtime of Lean's native code generator.

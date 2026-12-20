# Theorem map for the connectivity paper

In the statements below, `RN.CompleteD K` is the least-upper-bound property of a linearly ordered field. Continuous paths use the ambient maximum norm. The geometric statements with that hypothesis are parametric. Their executable computations use integers and rationals.

| Paper result | Lean declaration | Scope |
|---|---|---|
| Theorem 3, limit direction | [RN.lower_to_connectedD](RN32Proof/CompactLimit.lean) | For a bounded safe set and positive radius, paths at every smaller nonnegative radius put the two specified points in the same connected component of the open-cube limit. No conclusion about all other components is needed. |
| Theorem 3, common witness | [RN.limit_triangleD](RN32Proof/ShiftBands.lean), [RN.limit_rationalD](RN32Proof/RationalCells.lean) | On a finite grid this gives a common polygonal path. Rational vertices require the rational grid, radius and endpoint hypotheses. |
| Theorem 5, deformation | [RN.grid_homeomorphismD and RN.AlignedD.joint](RN32Proof/WallMotion.lean), [RN.pin_motionD](RN32Proof/PinMotion.lean) | Aligned positive radii admit a piecewise linear homeomorphism with continuous variation in the source radius and point. The pin motion requires clearance. |
| Theorem 5, completeness | [RN.critical_candidateD and RN.finite_candidatesD](RN32Proof/PinMotion.lean), [RN.computed_candidatesD](RN32Proof/ComputeCandidates.lean) | With the stated start, dimension and boundedness conditions the critical radius belongs to the candidate list. Attainment requires a separate closed test. Candidates need not be minimal. |
| Equation (25) | [RN.Mixed.Format.nearest_even](RN32Proof/MixedRounding.lean), [RN.Mixed.box256](RN32Proof/BoxEdge.lean) | For rational 0 ≤ y < 256, the two signed errors are within the budget, which is strictly below the probe offset. The theorem proves the strict ordering for the specified binary32 and binary64 evaluation order. |
| Boundary checks | [RN.Mixed.decimal512 and RN.Mixed.dyadic512](RN32Proof/BoxCollisions.lean) | Two concrete collision witnesses. No equivalence to a running engine, compiler or processor is assumed. |
| Endpoint semantics | [RN.bottleneckD and RN.attained_iff_no_contactD](RN32Proof/Bottleneck.lean), [RN.AnswerSpecD.spectrum](RN32Proof/CachedSolve.lean) | Distinguishes an empty spectrum, an attained radius and an excluded endpoint. The no-contact criterion has a positive critical-radius hypothesis. |
| Parsed computation | [RN.parsed_solverD and RN.parsed_rationalD](RN32Proof/ParsedSolver.lean) | A successful two-pin parse and solve yields the full answer specification. An input rejection is a separate outcome. |
| Certificate acceptance | [RN.dag_cli_soundness](RN32Proof/DAGSoundness.lean), [RN.verify_margin_cli_sound and RN.eroded_quotient_sound](RN32Proof/ErodedQuotient.lean) | The accepted object implies the corresponding claim. Rejection alone supplies no infeasibility proof. |
| Rank-box acceleration | [RN.cover_eq_enum](RN32Proof/RankCover.lean) | Exact Boolean equality with exhaustive coverage, even for empty boxes. A single word may certify a whole box. Otherwise the verifier refines an axis. |
| Endpoint acceleration | [Unified.prepared_eq](Unified/Memo.lean), [RN.prepared_binaryD and RN.prepared_rationalD](RN32Proof/Prepared.lean) | All cached results agree with the reference on every input string, including errors. |
| Engineering consequences | [RN.trajectory_open_iff](RN32Proof/LiDARTrajectory.lean), [VoxelBinning.rigidMeasure](RN32Proof/VoxelBinning.lean) | Claims concern the formalized trajectory and quantization models. |

The complete list of 87 audited names is in [Audit.lean](Audit.lean). Names are stable across the paper artifact and the research distribution. The result numbers follow the paper's theorem and equation labels.

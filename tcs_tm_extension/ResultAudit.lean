import ReviewProofs

/-! Scope, signatures and kernel dependencies of the principal results.
The full declaration-by-declaration audit is in ExtensionIndex. -/

-- Input and machine conventions
#print RN.CompleteD
#print Unified.Rails.Endpoint.GuardAt
#print Unified.Rails.Endpoint.StarBox
#print Unified.Rails.Endpoint.Instance.Legal
#print Counting.Poly
#print Uniform.TM.Program
#print Uniform.TM.step
#print Uniform.TM.initial
#print Uniform.TM.Computes
#print Uniform.Return.Halts
#print Uniform.Return.PolynomialTime

-- Theorem 3.2, cutting certificate, nodes, and both valuations
#print Wiring.Phase.Guards.Front.tracks
#print Wiring.Phase.Guards.Front.Correct
#print Wiring.Phase.Guards.Input.activeSpacing
#print Wiring.Phase.Guards.Front.Cost.Hs
#print Wiring.Phase.Guards.Front.Cost.depth
#print Wiring.Phase.Guards.Front.Cost.volume
#print Wiring.Phase.Guards.Front.nodes
#print Uniform.Rail.Engine.work
#print Uniform.Rail.Engine.both
#print Uniform.Rail.Engine.observe
#print Wiring.Phase.Slices.Graph.Node
#print Wiring.Phase.Slices.Graph.Wired
#print Wiring.Phase.Slices.Graph.Root.Safe
#check Wiring.Phase.Guards.Front.decomposition
#print axioms Wiring.Phase.Guards.Front.decomposition
#check Wiring.Phase.Guards.Front.theorem_3_2
#print axioms Wiring.Phase.Guards.Front.theorem_3_2
#check Wiring.Phase.Guards.Front.circuit_correct
#print axioms Wiring.Phase.Guards.Front.circuit_correct
#check Wiring.Phase.Guards.Front.stream_ok
#print axioms Wiring.Phase.Guards.Front.stream_ok
#check Wiring.Phase.Guards.Front.node_storage
#print axioms Wiring.Phase.Guards.Front.node_storage
#check Uniform.TM.theorem_3_2
#print axioms Uniform.TM.theorem_3_2
#check Uniform.TM.phase_fixed
#print axioms Uniform.TM.phase_fixed
#check Uniform.TM.phase_dag
#print axioms Uniform.TM.phase_dag
#check Uniform.Rail.Engine.log_time
#print axioms Uniform.Rail.Engine.log_time
#check Uniform.Rail.Engine.affordable_time
#print axioms Uniform.Rail.Engine.affordable_time

-- A literal output tape containing both answers followed by a complete DAG
#print Uniform.Writer.answer
#print Uniform.Writer.failure
#print Uniform.Writer.stream
#print Uniform.Writer.restricted
#print Uniform.Writer.visits
#print Uniform.TM.Printed
#print Uniform.Writer.Interpreter.produce
#check Uniform.Spool.time
#print axioms Uniform.Spool.time
#check Uniform.Writer.timed
#print axioms Uniform.Writer.timed
#check Uniform.Writer.pure_stream
#print axioms Uniform.Writer.pure_stream
#check Uniform.TM.phase_writer
#print axioms Uniform.TM.phase_writer
#check Uniform.TM.phase_writer_fixed
#print axioms Uniform.TM.phase_writer_fixed
#check Uniform.Writer.logarithmic
#print axioms Uniform.Writer.logarithmic
#check Uniform.Writer.affordable
#print axioms Uniform.Writer.affordable
#check Uniform.Writer.Interpreter.render_ok
#print axioms Uniform.Writer.Interpreter.render_ok
#check Uniform.Writer.Interpreter.graph_ok
#print axioms Uniform.Writer.Interpreter.graph_ok
#check Uniform.Writer.Interpreter.produce_ok
#print axioms Uniform.Writer.Interpreter.produce_ok

-- Verification on arbitrary candidate strings
#print Uniform.Writer.Interpreter.judge
#print Uniform.TM.Pairs
#check Uniform.Writer.Interpreter.judge_ok
#print axioms Uniform.Writer.Interpreter.judge_ok
#check Uniform.TM.check_timed
#print axioms Uniform.TM.check_timed
#check Uniform.TM.certificate_time
#print axioms Uniform.TM.certificate_time
#check Uniform.TM.phase_verify
#print axioms Uniform.TM.phase_verify

-- Two-pillar arithmetic, machine classes and geometric interpretation
#print Uniform.Chain
#print Uniform.chainCode
#print Uniform.Generator.models
#print Uniform.Generator.total
#print Uniform.TM.Sharp
#print Uniform.TM.Gap
#print Uniform.TM.NP
#print Uniform.TM.SPP
#print Uniform.TM.once
#print Uniform.TM.Metric
#print Uniform.TM.Call
#print Uniform.TM.OneSharp
#print Uniform.TM.OneComplete
#check Uniform.Generator.tests
#print axioms Uniform.Generator.tests
#check Uniform.Generator.total_query
#print axioms Uniform.Generator.total_query
#check Uniform.Generator.reverse_total
#print axioms Uniform.Generator.reverse_total
#check Uniform.TM.Metric.trans
#print axioms Uniform.TM.Metric.trans
#check Uniform.TM.two_pillars
#print axioms Uniform.TM.two_pillars
#check Uniform.TM.single_sharp_query
#print axioms Uniform.TM.single_sharp_query
#check Uniform.TM.signed_iff
#print axioms Uniform.TM.signed_iff
#check Uniform.TM.full_signed_iff
#print axioms Uniform.TM.full_signed_iff
#check Uniform.TM.counting_class
#print axioms Uniform.TM.counting_class
#check Uniform.TM.two_pillars_total
#print axioms Uniform.TM.two_pillars_total

-- All-word endpoint languages
#print Unified.Rails.Endpoint.Total.feasible
#print Unified.Rails.Endpoint.SupOne
#print Unified.Rails.Endpoint.Total.HalfOpen
#print Unified.Rails.Endpoint.Total.Supremum
#print Uniform.TM.SpaceDecides
#print Uniform.TM.PSpace
#print Uniform.TM.ManyOne
#print Uniform.TM.SpaceComplete
#check Unified.Rails.Endpoint.Total.feasible_iff
#print axioms Unified.Rails.Endpoint.Total.feasible_iff
#check Unified.Rails.Endpoint.Total.half_decision
#print axioms Unified.Rails.Endpoint.Total.half_decision
#check Unified.Rails.Endpoint.Total.sup_decision
#print axioms Unified.Rails.Endpoint.Total.sup_decision
#check Uniform.TM.space_iff
#print axioms Uniform.TM.space_iff
#check Uniform.TM.total_pspace
#print axioms Uniform.TM.total_pspace

-- Autonomous halting versions of all machine claims
#print Uniform.TM.Stopped
#print Uniform.TM.StoppingSharp
#print Uniform.TM.StoppingMetric
#print Uniform.TM.StoppingCall
#print Uniform.TM.StoppingOne
#print Uniform.TM.StoppingGap
#print Uniform.TM.StoppingNP
#print Uniform.TM.StoppingSPP
#print Uniform.TM.StoppingSpaceComplete
#check Uniform.TM.stops_iff
#print axioms Uniform.TM.stops_iff
#check Uniform.TM.sharp_stopping
#print axioms Uniform.TM.sharp_stopping
#check Uniform.TM.metric_stopping
#print axioms Uniform.TM.metric_stopping
#check Uniform.TM.call_stopping
#print axioms Uniform.TM.call_stopping
#check Uniform.TM.one_stopping
#print axioms Uniform.TM.one_stopping
#check Uniform.TM.gap_stopping
#print axioms Uniform.TM.gap_stopping
#check Uniform.TM.stopping_counting
#print axioms Uniform.TM.stopping_counting
#check Uniform.TM.stopping_space
#print axioms Uniform.TM.stopping_space
#check Uniform.TM.stopping_pspace
#print axioms Uniform.TM.stopping_pspace

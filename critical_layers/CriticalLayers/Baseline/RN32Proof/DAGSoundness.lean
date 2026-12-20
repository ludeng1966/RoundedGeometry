import RN32Proof.CLI
import RN32Proof.RationalLift
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt}

theorem rational_path_traceD {radius : Rat} {steps : List (RationalLegD s)}
    (ok : verifyTubeD s dyadicD radius steps = some radius) :
    PolyD (TraceD (PinD s dyadicD 0) (steps.map (liftTransitD (ratLineD (K:=K)))))
      (PinD s dyadicD 0) (PinD s dyadicD 1) := by
  let lift := ratLineD (K:=K)
  have pin (idx : Nat) : PinD s (dyadicD (K:=K)) idx = fun axis => lift (PinD s dyadicD idx axis) :=
    funext fun _ => rationalLineD.units _
  have path (start : VecD Rat (Dim s)) (legs : List (RationalLegD s))
      (feed : feedD s dyadicD radius start legs) :
      PolyD (TraceD (fun axis => lift (start axis)) (legs.map (liftTransitD lift)))
        (fun axis => lift (start axis)) (PinD s dyadicD 1) := by
    induction legs generalizing start with
    | nil =>
      have eq : start = PinD s dyadicD 1 := funext (of_decide_eq_true feed)
      subst start; rw [pin]
      exact .leg fun time _ _ => by simp only [List.map_nil,TraceD]; funext axis; unfold affineD; grind
    | cons leg tail ih =>
      rw [List.map_cons]
      refine PolyD.join (y:=(liftTransitD lift leg).dest) ?_ ?_
      · exact .leg fun time low high => .inl fun axis => between_lineD _ _ _ low high
      · exact path_monoD (fun _ h => .inr h) (ih leg.dest (Bool.and_eq_true_iff.mp feed).2)
  unfold verifyTubeD at ok; split at ok
  · rename_i test; rw [pin 0]; exact path _ _ (Bool.and_eq_true_iff.mp test).2
  · contradiction

def CertifiedBallD (s : Stmt) (radius : Rat) (lift : Rat → K) : Prop :=
  0 < radius ∧ 0 < lift radius ∧ ∃ steps : List (RationalLegD s),
    verifyTubeD s dyadicD radius steps = some radius ∧
    let trace := TraceD (PinD s dyadicD 0) (steps.map (liftTransitD lift))
    PolyD trace (PinD s dyadicD 0) (PinD s dyadicD 1) ∧
    PolyD (InteriorD (PhysicalD s (dyadicD (K:=K)))) (PinD s dyadicD 0) (PinD s dyadicD 1) ∧
    ∀ center, trace center → ∀ point, BallD center (lift radius) point →
      PhysicalD s dyadicD point ∧ InteriorD (PhysicalD s dyadicD) point

theorem accepted_ballD (good : GoodD s) {radius : Rat} (ok : AcceptedTubeD s radius) :
    CertifiedBallD s radius (ratLineD (K:=K)) := by
  obtain ⟨steps,valid⟩ := ok
  have clear := rational_tubeD (K:=K) rationalLineD good valid
  have poly := rational_path_traceD (K:=K) valid
  have pos := (stream_clearanceD dyadic_orderD good valid).1
  exact ⟨pos,clear.1,steps,valid,poly,path_monoD
    (fun center h => (clear.2 center h center (fun _ => by have := clear.1; grind)).2) poly,clear.2⟩

theorem closed_routeD (complete : CompleteD K) (good : GoodD s) {text : String} {radius : Rat}
    (valid : Route.RouteOK s false text radius) :
    radius = 0 ∧ ReachableD s (dyadicD (K:=K)) false ∧
    ((Route.fields text).head? = some "segment" → ClosedSegmentD s (dyadicD (K:=K))) := by
  rcases valid.2 with ⟨word,_,_,zero,ok⟩|⟨noSegment,_,_,_,query,zero⟩
  · exact ⟨zero,segment_reachableD good ok,fun _ => segment_in_physicalD good ok⟩
  · exact ⟨zero,(physical_queryD complete dyadic_orderD good).mp query,fun h => False.elim (noSegment h)⟩

theorem open_routeD (good : GoodD s) {text : String} {radius : Rat}
    (valid : Route.RouteOK s true text radius) : CertifiedBallD s radius (ratLineD (K:=K)) := by
  rcases valid.2 with ⟨_,_,bad,_⟩|⟨_,_,_,_,_,tube⟩
  · contradiction
  · exact accepted_ballD good tube

def RouteConclusionD (s : Stmt) (request : Option (Bool × String)) (wire : Option String)
    (lift : Rat → K) : Prop :=
  match request with
  | none => wire = none
  | some (false,text) => wire = some "0x0p0" ∧ decodeRadiusD "0x0p0" = some 0 ∧
      ReachableD s (dyadicD (K:=K)) false ∧
      PolyD (PhysicalD s (dyadicD (K:=K))) (PinD s dyadicD 0) (PinD s dyadicD 1) ∧
      ((Route.fields text).head? = some "segment" → ClosedSegmentD s (dyadicD (K:=K)))
  | some (true,text) => ∃ encoded radius, wire = some encoded ∧ decodeRadiusD encoded = some radius ∧
      RadiusEncodingD encoded radius ∧ Route.RouteOK s true text radius ∧ CertifiedBallD s radius lift

theorem dag_cli_soundness (complete : CompleteD K) {stmt dag : String}
    {routeReq : Option (Bool × String)} {out : CLIOutput} (ok : verifyCLI stmt dag routeReq = .ok out) :
    dag.startsWith (digest stmt ++ "\n" ++ stmt) = true ∧
    ∃ s, parseAll statement stmt = .ok s ∧
      ComponentsD (PhysicalD s (dyadicD (K:=K))) out.result.totalComponents ∧
      ComponentsD (InteriorD (PhysicalD s (dyadicD (K:=K)))) out.result.openComponents ∧
      (out.result.sameTotal = true ↔ ReachableD s (dyadicD (K:=K)) false) ∧
      (out.result.sameOpen = true ↔ ReachableD s (dyadicD (K:=K)) true) ∧
      RequestedD s routeReq out.radius ∧ RouteConclusionD s routeReq out.radius (ratLineD (K:=K)) := by
  obtain ⟨graph,input,parsed,req⟩ := verifyCLI_refinesD ok
  obtain ⟨bind,s,parse,total,opened,same,wide⟩ := ieee_euclidean_soundness complete graph
  rw [parse] at parsed; injection parsed with sameInput; subst input
  have good := statement_goodD (parse_successD _ _ _ parse)
  refine ⟨bind,s,parse,total,opened,same,wide,req,?_⟩
  match routeReq with
  | none => exact req
  | some (false,text) =>
    obtain ⟨radius,wire,line,checked,printed,read,_⟩ := req
    obtain ⟨zero,path,segment⟩ := closed_routeD complete good checked
    subst radius; subst wire
    have eq : Route.exact 0 = "0x0p0" := by rfl
    rw [eq] at line read
    exact ⟨line,read,path,path.2.2.2.2,segment⟩
  | some (true,text) =>
    obtain ⟨radius,wire,line,checked,_,read,digits⟩ := req
    exact ⟨wire,radius,line,read,digits,checked,open_routeD good checked⟩

theorem dag_printed_tube (complete : CompleteD K) {stmt dag text : String} {out : CLIOutput}
    (ok : verifyCLI stmt dag (some (true,text)) = .ok out) :
    ∃ input wire radius, parseAll statement stmt = .ok input ∧
      out.render = s!"{out.result.totalComponents} {out.result.sameTotal.toNat}\n{out.result.openComponents} {out.result.sameOpen.toNat}\n" ++
        ("radius " ++ wire ++ "\n") ∧
      decodeRadiusD wire = some radius ∧ RadiusEncodingD wire radius ∧
      CertifiedBallD input radius (ratLineD (K:=K)) := by
  obtain ⟨_,input,parsed,_,_,_,_,_,conclusion⟩ := dag_cli_soundness complete ok
  obtain ⟨wire,radius,line,decoded,digits,_,tube⟩ := conclusion
  exact ⟨input,wire,radius,parsed,by rw [CLIOutput.render,line],decoded,digits,tube⟩
end RN

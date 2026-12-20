import RN32Proof.SceneTest
import RN32Proof.CachedSolve

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}

def solveSceneD {s : Stmt} (D : DenQ) (g : Scene s) :=
  solveD (sceneCutsD D g) (sceneTestD D g) (pinsRatD D g.p) (pinsRatD D g.b)

theorem scene_solverD (complete : CompleteD K) {s : Stmt} {D : DenQ} {g : Scene s}
    (hd : 0 < Dim s) (ok : SceneFiniteD D g) :
    AnswerSpecD (RegionQ (K:=K) D g) (lift D g.p) (lift D g.b) (solveSceneD D g) := by
  rw [← embed_pinD,← embed_pinD]
  exact solve_correctD complete hd (scene_boundedD D g) (scene_onGridD ok)
    (scene_realizesD ok) _ _

def cachedSceneD {s : Stmt} (D : DenQ) (g : Scene s) :=
  cachedSolveD (sceneCutsD D g) (sceneTestD D g) (pinsRatD D g.p) (pinsRatD D g.b)

theorem cached_sceneD {s : Stmt} {D : DenQ} {g : Scene s} (ok : SceneFiniteD D g) :
    cachedSceneD D g = solveSceneD D g :=
  cached_eqD (scene_onGridD (K:=Rat) ok) (scene_realizesD ok) _ _

def binarySceneD (s : Stmt) : Scene s :=
  ⟨pinMargin s 0,pinMargin s 1,fun i => s.axes[i.val]!.lo,fun i => s.axes[i.val]!.hi⟩

def unitDenD : DenQ := ⟨1,by decide⟩

theorem binary_finiteD {s : Stmt} (g : GoodD s) : SceneFiniteD unitDenD (binarySceneD s) := by
  intro i
  have h := g.axes i.val i.isLt
  have eq (k : Int) : wallQ unitDenD k = wall k := Int.one_mul _
  simp only [sceneBandD,binarySceneD,eq,neg_wallD]
  exact ⟨h.1,h.2.2.1,h.2.1⟩

theorem val_unitD (a : Int) : valQ (K:=K) unitDenD a = dyadicD a := by
  have h := vscale (K:=K) unitDenD a
  rwa [show multQ unitDenD*a = a by exact Int.one_mul a] at h

theorem physical_sceneD (s : Stmt) :
    RegionQ (K:=K) unitDenD (binarySceneD s) = PhysicalD s dyadicD := by
  funext x
  simp only [RegionQ,PhysicalD,ClipD,InClipD,binarySceneD,val_unitD,
    Bool.false_eq_true,ite_false]

def solveBinaryD (file : String) : Except String (Option (Rat × Bool)) := do
  let s ← parseAll statement file
  if s.pts.size = 2 then return cachedSceneD unitDenD (binarySceneD s)
  else throw "two pins required"

/-- From the same statement parser as the certificate checker to the
continuous-path spectrum. A parse failure is distinct from an empty spectrum. -/
theorem parsed_solverD (complete : CompleteD K) (file : String) (out : Option (Rat × Bool))
    (run : solveBinaryD file = .ok out) :
    ∃ s, parseAll statement file = .ok s ∧ s.pts.size = 2 ∧
      AnswerSpecD (PhysicalD s (dyadicD (K:=K))) (liftMargin (pinMargin s 0))
        (liftMargin (pinMargin s 1)) out := by
  unfold solveBinaryD at run
  cases h : parseAll statement file with
  | error e => rw [h] at run; contradiction
  | ok s =>
    rw [h] at run
    change (if s.pts.size = 2 then Except.ok (cachedSceneD unitDenD (binarySceneD s))
      else Except.error "two pins required") = Except.ok out at run
    split at run
    · rename_i two
      cases run
      have g := statement_goodD (parse_successD _ _ _ h)
      have m := scene_solverD complete g.dim (binary_finiteD g)
      rw [← cached_sceneD (binary_finiteD g),physical_sceneD] at m
      have eq (x : TickVector s) : lift (K:=K) unitDenD x = liftMargin x :=
        funext fun _ => val_unitD _
      rw [eq,eq] at m
      exact ⟨s,rfl,two,m⟩
    contradiction

/-- Reuse the exact rational and centimetre input interfaces. No trial
radius is read: the parser multiplier is requested for the integer zero. -/
def readyD (a : InputQ) : Bool :=
  decide (0 < Dim a.stmt) && (List.finRange (Dim a.stmt)).all fun i =>
    decide (wallQ a.den (-top-1) < a.scene.l i ∧ a.scene.l i ≤ a.scene.h i ∧
      a.scene.h i < wallQ a.den top)

theorem ready_iffD (a : InputQ) : readyD a = true ↔
    0 < Dim a.stmt ∧ SceneFiniteD a.den a.scene := by
  simp only [readyD,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    decide_eq_true_eq,SceneFiniteD,sceneBandD]

def solveRationalD (file : String) : Except String (Option (Rat × Bool)) :=
  match parseQ file "0" with
  | none => .error "statement"
  | some a => if readyD a then .ok (cachedSceneD a.den a.scene) else .error "box or dimension"

theorem parsed_rationalD (complete : CompleteD K) (file : String) (out : Option (Rat × Bool))
    (run : solveRationalD file = .ok out) :
    ∃ a, parseQ file "0" = some a ∧ 0 < Dim a.stmt ∧ SceneFiniteD a.den a.scene ∧
      AnswerSpecD (RegionQ (K:=K) a.den a.scene)
        (lift a.den a.scene.p) (lift a.den a.scene.b) out := by
  unfold solveRationalD at run
  split at run
  · contradiction
  rename_i a parsed
  split at run
  · rename_i ready
    cases run
    obtain ⟨hd,good⟩ := (ready_iffD a).mp ready
    rw [cached_sceneD good]
    exact ⟨a,parsed,hd,good,scene_solverD complete hd good⟩
  contradiction

end RN

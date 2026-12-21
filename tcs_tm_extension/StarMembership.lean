import StarGraph

/-! Total PSPACE membership on unrestricted bit strings. Both
languages reject malformed and illegal instances, then combine two
quantified path tests on the same input. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper RN Game
variable {A B X Y : Type} {s : A → Word} {t : B → Word} {I : A → Input} {r : B → A}
variable {a b : A → VecD Rat 3} {d l : X → VecD Rat 3} {E : Env X}
variable {f g : A → Nat} {V : A → View (VecD Rat 3)} {W : A → View Rat}
variable {p : A → Bool} {P : A → VecD Rat 3 → Bool}
open Unified.Rails.Endpoint.Classify

theorem Scene.search (h : Scene s I) (q : Mode) (d : Unary s f) :
    Q s (fun x => pathTest q (I x).prog (f x) 0 1) := by
  have k : Numeric s (fun x => (nodes (I x).prog).size) := by
    intro X E x a;exact (h.read (x:=x) a).nodes.size
  obtain ⟨w,e,g⟩ := Numeric.bound (enc:=s) (r₁:=fun x => (nodes (I x).prog).size) @k
  have n : Unary s (fun x => w (s x).length) := by
    intro X E x a;exact a.length.poly e
  have z : Q s (fun x => reach (w (s x).length) (f x) (edgeTest q (I x).prog) [] [true]) := by
    apply Q.reach (u:=fun _ => []) (v:=fun _ => [true]) (edge:=fun x => edgeTest q (I x).prog)
      n d
    · intro X E x _;exact Calc.nil _
    · intro X E x _;exact Calc.const _
    intro B t r u v c a b
    exact (h.pre (r:=r) @c).edge (u:=u) (v:=v) q @a @b
  apply z.eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [path_reach _ _ _ _ (g x)]
  exact ⟨fun a => a.2.2,fun a => ⟨by simp [nodes,View.cons],by simp [nodes,View.cons],a⟩⟩

def running (q : Mode) (w : Word) :=
  pathTest q (payload w).prog (depthBound w.length) 0 1

theorem running_fast (q : Mode) : Q id (running q) := by
  have a : Scene id payload := by constructor;intro X E x v;exact payload_fast (u:=x) v
  apply a.search (f:=fun x => depthBound x.length) q
  intro X E x h
  exact ((Num.const 6).mul (h.length.add (.const 4))).add (.const 2)

def decideLang (sup : Bool) (w : Word) :=
  accepts w && legal (payload w).prog && running (some false) w &&
    !running (if sup then some true else none) w

theorem decideLang_eq (sup : Bool) (w : Word) : decideLang sup w=Total.accept sup w := by
  rw [Total.accept,Upper.separate_eq,Classify.side,Classify.side,decideOne,read_eq]
  cases h : accepts w <;> cases sup <;> simp [decideLang,h,running,pathTest]

theorem decideLang_game (sup : Bool) : Q id (Total.accept sup) := by
  have good : Simple id (fun w => accepts w && legal (payload w).prog) := by
    intro X E x t;exact (accepts_fast (u:=x) t).and (payload_fast (u:=x) t).legal
  exact (((Q.base @good).and (running_fast (some false))).and
    (running_fast (if sup then some true else none)).not).eq (decideLang_eq sup)

open Lean.Grind Std
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

theorem half_member (c : CompleteD K) : TM.PSpace (Total.HalfOpen K) :=
  (decideLang_game false).language (fun w => (Total.half_decision c (s:=w)).symm)

theorem sup_member (c : CompleteD K) : TM.PSpace (Total.Supremum K) :=
  (decideLang_game true).language (fun w => (Total.sup_decision c (s:=w)).symm)

end Uniform.Reader

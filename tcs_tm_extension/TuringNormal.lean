import TuringHalting
import PillarsComplete
import StarComplete

/-! Halting normal forms. For a verifier, the time allowance may depend
on both tape lengths even for strings outside the witness convention.
For a single call, postprocessing stops on every possible reply. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y : Type} {E : Env X} {u v : X → Word} {j : X → Nat}
variable {A B C : Type} {enc : A → Word} {src : B → Word} {target : C → Word}
variable {a : A → Nat} {b : B → Nat} {c : C → Nat} {post : A → Nat → Nat}
variable {f g : Word → Nat} {q t : Nat → Nat}
variable {μ : X → Nat} {w : X → Word}
namespace TM
variable {p : Program} {y z x : Word}

def StoppingSharp (f : Word → Nat) :=
  ∃ (p : Program) (q t : Nat → Nat), Poly q ∧ Poly t ∧
    (∀ (x w : Word), Stopped p (t (x.length+w.length)) x w) ∧
    ∀ x, paths p q (fun n => t (n+q n)) x=f x

theorem sharp_stopping : StoppingSharp f ↔ Sharp id f := by
  constructor
  · rintro ⟨p,q,t,b,d,_,h⟩
    exact ⟨p,q,_,b,d.comp (Poly.arg.add b),h⟩
  rintro ⟨p,q,u,v,d,r⟩
  obtain ⟨s,t,g,b⟩ := test_stops p d
  refine ⟨s,q,t,v,g,fun x w => (b x w).1,fun x => ?_⟩
  rw [← r x]
  apply ext_weight
  intro ξ
  have e := (b x (pack (q x.length) ξ)).2
  rw [pack_length] at e
  apply congrArg Bool.toNat
  dsimp only [id]
  rw [start_bit s,e]
  rfl

def StoppingCall (g f : Word → Nat) :=
  ∃ (p r : Program) (q t : Nat → Nat), Poly q ∧ Poly t ∧
    (∀ x : Word, Stopped p (q x.length) x []) ∧
    (∀ x w : Word, Stopped r (t (x.length+w.length)) x w) ∧
    ∀ w, once p r q t (fun x => binary (g x)) w = binary (f w)

theorem call_stopping : StoppingCall g f ↔ Call g f := by
  constructor
  · rintro ⟨p,r,q,t,u,v,_,_,e⟩
    exact ⟨p,r,q,t,u,v,e⟩
  rintro ⟨p,r,q,t,u,v,e⟩
  let query := fun w : Word => answer p (q w.length) w []
  have c : Computes id query := ⟨p,q,u,fun _ => rfl⟩
  obtain ⟨a,l,d,k⟩ := c.stopping
  obtain ⟨b,z,m,j⟩ := post_stops r v
  refine ⟨a,b,l,z,d,m,fun x => (k x).1,fun x w => (j x w).1,fun x => ?_⟩
  have h : answer a (l x.length) x [] = query x := (k x).2
  simp only [once,h,(j _ _).2]
  exact e x

def StoppingOne (f : Word → Nat) := ∃ g, StoppingSharp g ∧ StoppingCall g f

theorem one_stopping : StoppingOne f ↔ OneSharp f := by
  simp only [StoppingOne,sharp_stopping,call_stopping,OneSharp]

theorem generator_stopping :
    StoppingOne Generator.total ∧ ∀ f, StoppingOne f ↔ StoppingCall Generator.total f := by
  simp only [one_stopping,call_stopping]
  exact ⟨generator_complete.1,fun _ => generator_complete.calls⟩

theorem stopping_space {L : Word → Prop} :
    SpaceComplete L ↔ PSpace L ∧ ∀ M, PSpace M →
      ∃ f, Return.PolynomialTime id f ∧ ∀ x, M x ↔ L (f x) := by
  simp only [SpaceComplete,ManyOne,stops_iff]

def StoppingMetric (g f : Word → Nat) :=
  ∃ (query : Word → Word) (back : Word → Nat → Nat),
    Return.PolynomialTime id query ∧
    Pairs (fun x w => binary (back x (val w))) ∧
    Small (fun x => x.length) (fun x => (binary (g (query x))).length) ∧
    ∀ x, back x (g (query x))=f x

theorem metric_stopping : StoppingMetric g f ↔ Metric id id g f := by
  constructor
  · rintro ⟨u,v,h,⟨p,t,a,b⟩,c,d⟩
    exact ⟨u,v,h.computes,⟨p,t,a,fun x w => (b x w).2⟩,c,d⟩
  rintro ⟨u,v,h,⟨p,t,a,b⟩,c,d⟩
  obtain ⟨r,q,m,n⟩ := post_stops p a
  refine ⟨u,v,h.stopping,⟨r,q,m,fun x w => ⟨(n x w).1,?_⟩⟩,c,d⟩
  exact (n x w).2.trans (b x w)

def StoppingGap (f : Word → Int) :=
  ∃ u v, StoppingSharp u ∧ StoppingSharp v ∧ ∀ x, (u x : Int) - v x = f x

def StoppingNP (L : Word → Prop) := ∃ u, StoppingSharp u ∧ ∀ x, L x ↔ 0 < u x
def StoppingSPP (L : Word → Prop) :=
  ∃ u, StoppingGap u ∧ ∀ x, (L x → u x = 1) ∧ (¬ L x → u x = 0)

theorem gap_stopping {v : Word → Int} : StoppingGap v ↔ Gap id v := by
  simp only [StoppingGap,Gap,sharp_stopping]

theorem stopping_counting :
    StoppingOne Generator.total ∧
    (∀ f, StoppingOne f ↔ StoppingMetric Generator.total f) ∧
    (∀ f, StoppingOne f ↔ StoppingCall Generator.total f) ∧
    (StoppingGap (fun w => (Generator.total w : Int)) ↔ ∀ L, StoppingNP L → StoppingSPP L) := by
  simp only [one_stopping,metric_stopping,call_stopping,StoppingNP,StoppingSPP,
    gap_stopping,sharp_stopping]
  exact ⟨generator_complete.1,fun _ => generator_universal,fun _ => generator_complete.calls,
    full_signed_iff⟩

open Lean.Grind Std RN Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

def StoppingSpaceComplete (L : Word → Prop) :=
  PSpace L ∧ ∀ M, PSpace M → ∃ f, Return.PolynomialTime id f ∧ ∀ x, M x ↔ L (f x)

theorem stopping_pspace (c : CompleteD K) :
    StoppingSpaceComplete (Total.HalfOpen K) ∧ StoppingSpaceComplete (Total.Supremum K) :=
  ⟨stopping_space.mp (half_complete c),stopping_space.mp (sup_complete c)⟩

end TM
end Uniform

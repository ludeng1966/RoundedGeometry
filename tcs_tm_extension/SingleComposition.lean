import GeneratorTotal

/-! The postprocessor is clocked for every possible reply. Thus one
can compose two metric reductions while making only the inner call. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y : Type} {E : Env X} {u v : X → Word} {j : X → Nat}
variable {A B C : Type} {enc : A → Word} {src : B → Word} {target : C → Word}
variable {a : A → Nat} {b : B → Nat} {c : C → Nat} {post : A → Nat → Nat}
variable {f g : Word → Nat} {q t : Nat → Nat}
namespace TM

theorem pair_answer (p : Program) (d : Poly t) (x : Calc E u) (w : Calc E v) :
    Calc E (fun y => answer p (t ((u y).length+(v y).length)) (u y) (v y)) := by
  have h := view_after p x w ((x.length.add w.length).poly d)
  exact (h.state 2 (by unfold tapes;omega)).right.read

theorem Answers.after (h : Answers enc post) : After enc post := by
  obtain ⟨p,t,d,l⟩ := h
  intro Y G x z a b
  have w := pair_answer p d a b.write
  exact w.val.eq (fun y => by rw [l,binary_ok,binary_ok])

theorem answers_iff : Answers enc post ↔ After enc post :=
  ⟨fun h => h.after,fun h => answers_of (After.machine h)⟩

theorem metric_iff : Metric enc src b a ↔ Reduction enc src b a := by
  constructor
  · rintro ⟨g,d,h,k,l,e⟩
    exact ⟨g,d,computes_iff.mp h,answers_iff.mp k,l,e⟩
  exact fun h => metric_of h.metric

theorem Metric.trans (h : Metric enc src b a) (l : Metric src target c b) :
    Metric enc target c a := by
  obtain ⟨r,d,p,u,_,e⟩ := metric_iff.mp h
  obtain ⟨s,j,v,w,bound,z⟩ := metric_iff.mp l
  apply metric_iff.mpr
  refine ⟨fun x => s (r x),fun x y => d x (j (r x) y),Fast.comp (g:=r) @v @p,?_,
    bound.pull (r:=r) (Fast.small p),fun x => ?_⟩
  · intro Y G x n q t
    exact u (x:=x) q (w (x:=fun y => r (x y)) (p (x:=x) q) t)
  simp only [z,e]

theorem paths_bound (n : Nat) (p : Word → Bool) : tally n p ≤ 2^n := by
  induction n generalizing p with
  | zero =>
    change (p []).toNat ≤ 1
    cases p [] <;> decide
  | succ n ih =>
    rw [tally_step,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

theorem Sharp.answer_size (h : Sharp enc a) :
    Small (fun x => (enc x).length) (fun x => (binary (a x)).length) := by
  obtain ⟨r,t,d,_,m⟩ := to_counts h
  apply ((d.size.add (.const 1)).add (.const 1)).le
  intro x
  rw [← m x]
  exact binary_bound (Nat.lt_of_le_of_lt (paths_bound ..)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

end TM
end Uniform

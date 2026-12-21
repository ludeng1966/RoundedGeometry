import SingleComposition

/-! Operational single-query class for total natural-valued functions
on arbitrary words. The oracle returns the canonical binary answer.
No separate promise on the reply size occurs in the definition. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y : Type} {E : Env X} {u v : X → Word} {j : X → Nat}
variable {A B C : Type} {enc : A → Word} {src : B → Word} {target : C → Word}
variable {a : A → Nat} {b : B → Nat} {c : C → Nat} {post : A → Nat → Nat}
variable {f g : Word → Nat} {q t : Nat → Nat}
namespace TM

def Call (g f : Word → Nat) :=
  ∃ (p r : Program) (q t : Nat → Nat), Poly q ∧ Poly t ∧
    ∀ w, once p r q t (fun x => binary (g x)) w = binary (f w)

def OneSharp (f : Word → Nat) := ∃ g, Sharp id g ∧ Call g f
def OneComplete (b : Word → Nat) :=
  OneSharp b ∧ ∀ f, OneSharp f → Metric id id b f

theorem Metric.call (h : Metric id id g f) : Call g f := by
  obtain ⟨p,r,q,t,u,v,e⟩ := h.program
  exact ⟨p,r,q,t,u,v,e _ (fun _ => rfl)⟩

theorem Call.metric (h : Call g f)
    (width : Small List.length (fun w => (binary (g w)).length)) : Metric id id g f := by
  obtain ⟨p,r,q,t,u,v,e⟩ := h
  let query := fun w : Word => answer p (q w.length) w []
  let post := fun (w : Word) n => val (answer r (t (w.length+(binary n).length)) w (binary n))
  have c : Computes id query := ⟨p,q,u,fun _ => rfl⟩
  apply metric_iff.mpr
  have d : Fast id query := computes_iff.mp c
  refine ⟨query,post,@d,?_,width.pull (r:=query) (Fast.small d),?_⟩
  · intro Y G x n h a
    exact (pair_answer r v h a.write).val
  intro w
  exact (congrArg val (e w)).trans (binary_ok _)

theorem sharp_call (h : Sharp id g) : Call g f ↔ Metric id id g f :=
  ⟨fun u => u.metric h.answer_size,Metric.call⟩

theorem one_iff : OneSharp f ↔ ∃ g, Sharp id g ∧ Metric id id g f := by
  constructor
  · rintro ⟨g,h,p⟩
    exact ⟨g,h,(sharp_call h).mp p⟩
  rintro ⟨g,h,p⟩
  exact ⟨g,h,p.call⟩

theorem OneSharp.reply_size (h : OneSharp f) :
    Small List.length (fun w => (binary (f w)).length) := by
  obtain ⟨g,_,p⟩ := one_iff.mp h
  obtain ⟨d,y,_,z,l,e⟩ := metric_iff.mp p
  obtain ⟨r,t,u,w⟩ := answers_iff.mpr z
  let μ := fun x : Word => x.length+(binary (g (d x))).length
  have a : Small List.length μ := (Small.base List.length).add l
  have b : Small List.length (fun x => t (μ x)) := by
    obtain ⟨k,j,v⟩ := a
    exact ⟨_,u.comp j,fun x => u.mono (v x)⟩
  apply (a.add ((Small.const 2).mul b)).le
  intro x
  have h := steps_space r (x:=x) (w:=binary (g (d x))) (t:=t (μ x)) 2
  have p := w x (binary (g (d x)))
  rw [binary_ok,e] at p
  rw [← p]
  exact Nat.le_trans (half_length _) (Nat.le_trans (Nat.le_add_left ..) h)

end TM
end Uniform

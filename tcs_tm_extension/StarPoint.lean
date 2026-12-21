import StarLegal

/-! Direct implementation of the original test at a rational point,
including rounding of both inputs and then of the exact sum. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
open RN
variable {I : X → Input} {d l : X → VecD Rat 3} {φ : X → Rank.Format}
variable {P : X → Point} {H : X → Header} {D : X → Record4}
variable {z t : X → Int} {v : X → VecD Int 3}

def Ranks (E : Env X) (φ : X → Rank.Format) (v : X → VecD Int 3) :=
  ∀ i, Signed E (fun x => v x i) ∧ ∀ x, (v x i).natAbs ≤ Rank.K (φ x)+1

theorem Ranks.lift (p : Ranks E φ v) (e : Ext E G r) :
    Ranks G (fun y => φ (r y)) (fun y => v (r y)) :=
  fun i => ⟨(p i).1.lift e,fun _ => (p i).2 _⟩

def quant (F : Rank.Format) (x : VecD Rat 3) : VecD Int 3 :=
  fun i => Unified.index F (x i)

theorem quant_fast (p : Floating E φ) (q : Coord E d) :
    Ranks E φ (fun x => quant (φ x) (d x)) := by
  intro i;refine ⟨p.index (q i),?_⟩
  intro x
  obtain ⟨a,b,_⟩ := extended_spec (φ x) (d x i)
  unfold limit at a b
  simp only [quant,index_eq];omega

def pass (F : Rank.Format) (v : VecD Int 3) (i : Fin 3) (l h : Int) :=
  Gate.eval (fun _ => F) ⟨0,i,F,l,h⟩ v

theorem pass_fast (p : Floating E φ) (q : Ranks E φ v) (i : Fin 3) (a : Signed E z) (b : Signed E t) :
    Bit E (fun x => pass (φ x) (v x) i (z x) (t x)) := by
  have s := (p.value (q 0).1 (q 0).2).add (p.value (q i).1 (q i).2)
  have j := p.index s
  apply ((finite_fast p j).and ((a.le j).and (j.le b))).iff
  intro x
  simp only [pass,Gate.eval,exactRound,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all <;> grind

def runRow (F : Rank.Format) (v : VecD Int 3) (d : Record4) :=
  pass F v 1 d.1 d.2.1 && pass F v 2 d.2.2.1 d.2.2.2

theorem runRow_fast (p : Floating E φ) (q : Ranks E φ v) (g : Row E D) :
    Bit E (fun x => runRow (φ x) (v x) (D x)) :=
  (pass_fast p q 1 g.1 g.2.1).and (pass_fast p q 2 g.2.2.1 g.2.2.2)

theorem Known.any (p : Known E I) (q : Ranks E (fun x => (I x).fmt) v) :
    Bit E (fun x => (I x).prog.body.diagram.accept (v x)) := by
  let a := fun x i => runRow (I x).fmt (v x) ((I x).field i)
  have r : Each E (fun x => (I x).size) a := by
    intro Y G r j e _ t;exact runRow_fast (p.fmt.lift e) (q.lift e) (p.get e t)
  apply (p.size.any (p:=a) @r).eq
  intro x
  simp [Input.prog,unpack,Program.diagram,readRow,a,runRow,pass,Function.comp_def]

def onAxis (a : Input) (d : VecD Rat 3) (i : Fin 3) :=
  decide (a.prog.body.lo i ≤ d i) && decide (d i ≤ a.prog.body.hi i) &&
    finite a.fmt (quant a.fmt d i)

theorem point_test (a : Input) (p : VecD Rat 3) :
    ((List.finRange 3).all (onAxis a p) && a.prog.body.diagram.accept (quant a.fmt p)) =
    a.prog.body.diagram.test p := by
  apply Bool.eq_iff_iff.mpr
  simp only [Diagram.test,withMemo_eq,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq,onAxis,quant]
  change ((∀ i, (_ ∧ _) ∧ finite a.fmt (Unified.index a.fmt (p i))=true) ∧ _) ↔ _
  rw [forall_and];rfl

theorem Known.test (p : Known E I) (c : Coord E d) :
    Bit E (fun x => (I x).prog.body.diagram.test (d x)) := by
  have z := quant_fast p.fmt c
  have h (i : Fin 3) : Bit E (fun x => onAxis (I x) (d x) i) :=
    (((p.lo i).le (c i)).and ((c i).le (p.hi i))).and (finite_fast p.fmt (z i).1)
  exact ((Bit.all3 (a:=fun x => onAxis (I x) (d x)) h).and (p.any z)).eq
    (fun _ => point_test ..)

end Uniform.Reader

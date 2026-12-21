import StarAccess
import TotalSpectra

/-! The legality decision on the parsed star domain, including
the finite-rank and strict overflow conditions on both box faces. -/
namespace Uniform

theorem Bit.iff {X : Type} {E : Env X} {a b : X → Bool}
    (p : Bit E a) (e : ∀ x, a x=true ↔ b x=true) : Bit E b :=
  p.eq (fun x => Bool.eq_iff_iff.mpr (e x))

theorem Bit.all3 {X : Type} {E : Env X} {a : X → Fin 3 → Bool}
    (p : ∀ i, Bit E (fun x => a x i)) :
    Bit E (fun x => (List.finRange 3).all (a x)) := by
  apply ((p 0).and ((p 1).and (p 2))).iff
  intro x;simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true]
  exact ⟨fun h => Wiring.Frame.each h.1 h.2.1 h.2.2,fun h => ⟨h 0,h 1,h 2⟩⟩

end Uniform

namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
open RN
variable {I : X → Input} {d l : X → VecD Rat 3} {φ : X → Rank.Format}
variable {P : X → Point} {H : X → Header} {D : X → Record4}
open Unified.Rails.Endpoint.Classify
variable {z t : X → Int}

theorem finite_fast (p : Floating E φ) (g : Signed E z) :
    Bit E (fun x => finite (φ x) (z x)) :=
  ((p.limit.neg.le g).and (g.le p.limit)).iff (by intro;simp [finite])

def fits (F : Rank.Format) (i j : Int) :=
  finite F i && decide (i≤j) && finite F j

theorem fits_fast (p : Floating E φ) (g : Signed E z) (h : Signed E t) :
    Bit E (fun x => fits (φ x) (z x) (t x)) :=
  ((finite_fast p g).and (g.le h)).and (finite_fast p h)

theorem row_test (F : Rank.Format) (r : Record4) :
    rowOK F (readRow F r)=true ↔ (fits F r.1 r.2.1 && fits F r.2.2.1 r.2.2.2)=true := by
  simp [row_iff,readRow,GuardAt,fits,finite_iff,and_assoc]

theorem row_valid (p : Floating E φ) (g : Row E D) :
    Bit E (fun x => rowOK (φ x) (readRow (φ x) (D x))) :=
  ((fits_fast p g.1 g.2.1).and (fits_fast p g.2.2.1 g.2.2.2)).iff
    (fun _ => (row_test ..).symm)

theorem Known.rows (p : Known E I) :
    Bit E (fun x => ((I x).prog.body.words.all (rowOK (I x).fmt))) := by
  let pred := fun x j => rowOK (I x).fmt (readRow (I x).fmt ((I x).field j))
  have h : Each E (fun x => (I x).size) pred := by
    intro Y G r i e _ t;exact row_valid (p.fmt.lift e) (p.get e t)
  exact (p.size.all (p:=pred) @h).eq (by intro x;simp [pred,Input.prog,unpack,Function.comp_def])

def interior (F : Rank.Format) (x : Rat) :=
  finite F (Unified.extended F x)

theorem interior_iff (F : Rank.Format) (x : Rat) : interior F x=true ↔ Unified.Inside F x :=
  (finite_iff ..).trans (inside_iff ..).symm

def axisOK (a : Input) (i : Fin 3) :=
  let l := a.prog.body.lo i
  let h := a.prog.body.hi i
  let u := a.prog.source i
  let v := a.prog.target i
  interior a.fmt l && interior a.fmt h && decide (l≤u) && decide (u≤h) &&
    decide (l≤v) && decide (v≤h)

theorem Known.axis (p : Known E I) (i : Fin 3) : Bit E (fun x => axisOK (I x) i) :=
  (((((p.fmt.inside (p.lo i)).and (p.fmt.inside (p.hi i))).and
    ((p.lo i).le (p.src i))).and ((p.src i).le (p.hi i))).and
    ((p.lo i).le (p.dst i))).and ((p.dst i).le (p.hi i))

theorem Known.legal (p : Known E I) : Bit E (fun x => Classify.legal (I x).prog) := by
  apply (p.rows.and (Bit.all3 (a:=fun x => axisOK (I x)) p.axis)).iff
  intro x
  simp only [Classify.legal,List.all_eq_true,axisOK,List.mem_finRange,true_implies,
    Bool.and_eq_true,decide_eq_true_eq,interior_iff,and_assoc]
  simp only [Input.prog,unpack,true_and,implies_true]

end Uniform.Reader

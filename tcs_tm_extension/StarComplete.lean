import WriteDraft

/-! Polynomial-time many-one reductions to the two total languages.
The bypass gives a half-open spectrum exactly on false formulas.
The old construction has supremum one exactly on true formulas. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}

theorem emit (p : Access E F) : Calc E (fun x => emitBits (F x)) :=
  (p.preamble.append p.code).eq (fun _ => Writer.start_bits _)

theorem old_code (f : Wiring.Formula) :
    headerCode.put (formatData (Fmt f)) ++
      (positionsCode.put (Classify.oldPos f) ++ Writer.queueBits f (draft f))=Classify.oldBits f := by
  change _=headerCode.put _ ++ (positionsCode.put _ ++
    (Bits.sequence rowCode).put ((words f false 0).map (rowData f)))
  rw [Writer.rows_code];rfl

theorem old (p : Access E F) : Calc E (fun x => Classify.oldBits (F x)) :=
  ((putHeader p.header).append (p.oldData.append p.code)).eq (fun _ => old_code _)

end Uniform.Game.Access

namespace Uniform.Game
open Unified.Rails.Endpoint
variable {A : Type} {s : A → Word} {F : A → Wiring.Formula}

theorem Generated.emit (p : Generated s F) :
    TM.Computes s (fun x => emitBits (F x)) := by
  apply TM.computes_iff.mpr
  intro X E x a;exact (p (x:=x) a).emit

theorem Generated.old (p : Generated s F) :
    TM.Computes s (fun x => Classify.oldBits (F x)) := by
  apply TM.computes_iff.mpr
  intro X E x a;exact (p (x:=x) a).old

end Uniform.Game

namespace Uniform.TM
open Lean.Grind Std RN Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {L : Word → Prop}

theorem half_hard (c : CompleteD K) (h : PSpace L) : ManyOne L (Total.HalfOpen K) := by
  obtain ⟨F,p,g⟩ := Game.generated h true
  refine ⟨fun x => emitBits (F x),Game.Generated.emit (F:=F) @p,fun x => ?_⟩
  rw [Total.half_class c,Classify.classify_iff c,code_iff c,g]
  simp

theorem sup_hard (c : CompleteD K) (h : PSpace L) : ManyOne L (Total.Supremum K) := by
  obtain ⟨F,p,g⟩ := Game.generated h false
  refine ⟨fun x => Classify.oldBits (F x),Game.Generated.old (F:=F) @p,fun x => ?_⟩
  rw [Total.sup_class c,Classify.recognized_iff c,Classify.decode_old]
  simp [Classify.old_legal,Classify.old_sup c,g]

theorem half_complete (c : CompleteD K) : SpaceComplete (Total.HalfOpen K) :=
  ⟨Reader.half_member c,fun _ => half_hard c⟩

theorem sup_complete (c : CompleteD K) : SpaceComplete (Total.Supremum K) :=
  ⟨Reader.sup_member c,fun _ => sup_hard c⟩

theorem total_pspace (c : CompleteD K) :
    SpaceComplete (Total.HalfOpen K) ∧ SpaceComplete (Total.Supremum K) :=
  ⟨half_complete c,sup_complete c⟩

end Uniform.TM

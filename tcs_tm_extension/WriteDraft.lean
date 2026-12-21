import WriteGuards
import BitChunks

/-! Scan the finite draft by five groups. Empty fields are omitted.
The loops are over the formula dimensions and the linear height. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}

def batch (f : Wiring.Formula) (r : List Rule) := r.flatMap (Writer.ruleBits f)

theorem level_batch (p : Access E F) (n : Num E j) :
    Calc E (fun x => batch (F x) (levelRules (j x))) := by
  apply (((((((p.tower n .low).append (p.tower n .mid)).append (p.tower n .high)).append (p.wire n .low)).append (p.wire n .toMid)).append (p.wire n .fromMid)).append (p.wire n .high)).eq
  intro x;simp [batch,levelRules]

theorem clause_batch (p : Access E F) (n : Num E c) (h : ∀ x, c x<(F x).m) :
    Calc E (fun x => batch (F x) (clauseRules (c x))) := by
  apply ((((((((((((p.lane n h 0 (by decide)).append
    (p.lane n h 1 (by decide))).append
    (p.lane n h 2 (by decide))).append
    (p.lane n h 3 (by decide))).append
    (p.post n false ((offset n).sub (.const 1)))).append
    (p.post n false ((offset n).sub (.const 3)))).append
    (p.post n false ((offset n).sub (.const 5)))).append
    (p.post n false ((offset n).sub (.const 7)))).append
    (p.post n true ((offset n).sub (.const 1)))).append
    (p.post n true ((offset n).sub (.const 3)))).append
    (p.post n true ((offset n).sub (.const 5)))).append
    (p.post n true ((offset n).sub (.const 7)))).eq
  intro x;simp [batch,clauseRules]

theorem fixed_batch (p : Access E F) :
    Calc E (fun x => batch (F x) [.fill,.edge .top,.edge .bottom]) := by
  apply (p.fill.append (p.upper.append p.lower)).eq
  intro x;simp [batch]

theorem levels (p : Access E F) :
    Calc E (fun x => batch (F x) ((List.range ((F x).n+1)).flatMap levelRules)) := by
  apply Calc.eq (u:=fun x => (List.range ((F x).n+1)).flatMap (fun j => batch (F x) (levelRules j)))
  · apply p.depth.succ.chunks (d:=fun x j => batch (F x) (levelRules j))
    intro Y G r j e _ n;exact (p.lift e).level_batch n
  intro x;simp [batch,List.flatMap_assoc]

theorem clauses (p : Access E F) :
    Calc E (fun x => batch (F x) ((List.range (F x).m).flatMap clauseRules)) := by
  apply Calc.eq (u:=fun x => (List.range (F x).m).flatMap (fun c => batch (F x) (clauseRules c)))
  · apply p.rows.chunks (d:=fun x c => batch (F x) (clauseRules c))
    intro Y G r c e h n;exact (p.lift e).clause_batch n h
  intro x;simp [batch,List.flatMap_assoc]

theorem entryPads (p : Access E F) :
    Calc E (fun x => batch (F x) ((intList (-7) 0).map (.pad (.clause 0 false)))) := by
  have k : Num E ((fun _ => (0-(-7)+1:Int).toNat)) := .const _
  unfold intList batch
  simp only [List.flatMap_map]
  apply k.chunks
  intro Y G r i e _ a
  exact (p.lift e).post (.const 0) false ((Signed.const (-7)).add a.binary.cast)

theorem returnPads (p : Access E F) :
    Calc E (fun x => batch (F x) ((intList (bottom (F x)+1) (H (F x)-1)).map (.pad .back))) := by
  have k : Num E (fun x => (H (F x)-1-(bottom (F x)+1)+1).toNat) := by
    apply (((Num.const 16).mul (p.depth.add (.const 2))).add
      (((Num.const 8).mul p.rows).add (.const 5))).eq
    intro x;unfold H bottom;omega
  unfold intList batch
  simp only [List.flatMap_map]
  apply k.chunks
  intro Y G r i e _ a
  exact (p.lift e).back (((p.floor.lift e).add (.const 1)).add a.binary.cast)

theorem queue (f : Wiring.Formula) (l : List Rule) :
    batch f l ++ [false] = Writer.queueBits f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Writer.queue_step,← ih]
    simp [batch]

theorem code (p : Access E F) : Calc E (fun x => Writer.queueBits (F x) (draft (F x))) := by
  apply (((((p.fixed_batch.append p.levels).append p.clauses).append p.entryPads).append
    p.returnPads).append (.const [false])).eq
  intro x;rw [← queue];simp [batch,draft,List.flatMap_append]

end Uniform.Game.Access

import RailGate

/-! The same machine construction also handles logarithmically many
levels. An independent guard tests the complete volume bound, allowing
either the sweep or the compressed estimate to witness tractability. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
namespace Engine
open Return
variable {X : Type} {s : Book} {d k : Nat} {t : Nat → Nat} {w : Word}

def ceiling (k d n : Nat) := k*(n+1).log2 + d

theorem log_bound (k d n : Nat) :
    70 ^ ceiling k d n ≤ (n+1)^(7*k) * 70^d := by
  rw [ceiling,Nat.pow_add]
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_left (show 70 ≤ (2:Nat)^7 by decide) (k*(n+1).log2)
  rw [← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm (7*k),Nat.pow_mul 2] at a
  exact Nat.le_trans a (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n+1≠0)) _)

theorem log_time (k d : Nat) :
    PolynomialTime id (fun w => limited (ceiling k d w.length) w) := by
  apply thresholds_time (d:=fun w => ceiling k d w.length)
  · intro X E u b
    change Calc E u at b
    exact ((Num.const k).mul b.length.succ.binary.log).add (.const d)
  exact ((((Small.base List.length).add (.const 1)).pow (7*k)).mul (.const (70^d))).le
    (fun w => log_bound k d w.length)

def enough (t : Nat → Nat) (w : Word) :=
  valid w && decide (Cost.volume (read w) ≤ t w.length)

def affordable (t : Nat → Nat) (w : Word) := if enough t w then both w else failure

theorem enough_fast (p : Poly t) : Fast id (fun w => [enough t w]) := by
  intro X E u b
  change Calc E u at b
  apply Bit.cases (b:=fun x => enough t (u x)) (valid_fast b)
  · let e := E.restrict (fun x => valid (u x)=true)
    have z (x : {x // valid (u x)=true}) := valid_read x.property
    have a := of_word (b.lift e) (fun x => (z x).1) (fun x => (z x).2)
    have r := a.runs (b.lift e) (fun x => (z x).1)
    have c := power70 (a.depth r)
    have h := a.height.add (.const 1)
    have m := (h.add (.const 1)).min (r.length.binary.mul
      (c.mul (h.add (.const 2)).log.succ.binary))
    apply (m.le ((b.lift e).length.poly p).binary).eq
    intro x
    rw [enough,x.property,Bool.true_and]
    rfl
  apply (Bit.const false).eq
  intro x;simp [enough,x.property]

theorem affordable_time (p : Poly t) : PolynomialTime id (affordable t) := by
  have a : Small List.length (fun w : Word => t w.length) := ⟨t,p,fun _ => Nat.le_refl _⟩
  apply gated (ok:=enough t) (enough_fast p) ((Small.const 571).mul a)
  intro w h
  obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp h
  rw [work,ite_eq_left v]
  exact Nat.le_trans (Cost.plan_volume _) (Nat.mul_le_mul_left _ (of_decide_eq_true b))

theorem affordable_reject (t : Nat → Nat) (w : Word) :
    affordable t w=failure ↔
    ¬∃I,readBits3 w=some I ∧ I.Legal ∧ Cost.volume I ≤ t w.length := by
  constructor
  · rintro e ⟨I,a,b,c⟩
    obtain ⟨v,r⟩ := accepts_book ⟨w,I,a,b⟩
    change valid w=true at v
    change read w=I at r
    have j : enough t w=true := by simp [enough,v,r,c]
    rw [affordable,ite_eq_left j] at e
    exact (both_reject w).mp e ⟨I,a,b⟩
  intro g
  apply ite_eq_right
  intro h
  obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp h
  exact g ⟨read w,(valid_read v).1,(valid_read v).2,of_decide_eq_true b⟩

end Engine
end Rail
end Uniform

import NodeState

/-! The operational summary format is injective on records whose
sealed counters fit. Relation entries, order and duplicates are all
recovered, along with the nonempty flag. -/
namespace Uniform
open Wiring.Phase.Slices
variable {A : Type} {c : A → Word} {L M : List A}
variable {n k : Nat}

theorem Block.injective (f : ∀ a b, c a=c b → a=b)
    (h : block c L=block c M) : L=M := by
  induction L generalizing M with
  | nil =>
    have z := Block.lower c M
    rw [← h] at z
    exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero z)).symm
  | cons a L ih =>
    cases M with
    | nil =>
      have z := Block.lower c (a::L)
      rw [h] at z
      simp at z
    | cons b M =>
      rw [Block.cons,Block.cons] at h
      obtain ⟨u,v⟩ := wrap_inj h
      rw [f _ _ u,ih v]

namespace Border

theorem encoded_inj {p q : State (Fin n)} (a : p.closed<2^k) (b : q.closed<2^k)
    (e : encoded k p=encoded k q) : p=q := by
  obtain ⟨u,v⟩ := wrap_inj e
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at v
  have t : p.closed=q.closed := by
    rw [← val_digits a,← val_digits b,v]
  have h : p.links=q.links :=
    Block.injective ((portFaith (fun _ : Unit => n)).couples ()) u
  cases p;cases q
  simp only at h t
  rw [h,t]

theorem record_inj {p q : Option (State (Fin n))}
    (a : (contents p).closed<2^k) (b : (contents q).closed<2^k)
    (e : record k p=record k q) : p=q := by
  have d := List.cons.inj e
  cases p <;> cases q
  · rfl
  · simp at d
  · simp at d
  exact congrArg some (encoded_inj a b d.2)

end Border
end Uniform

import PhaseWidths

/-! A bound on each materialized summary and the final count. The
private vertices used to bound counts are a mathematical majorant,
never built by the solver. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Wiring.Summary
variable {i j : Nat} {p : Slices.State (Row I)}

theorem table_width {R : Type} [DecidableEq R] (rows : List R)
    (f : Slices.Port R → Slices.Port R → Bool) :
    (base rows f).links.length ≤ (2*rows.length+2)^2 := by
  simpa only [base,Nat.pow_two,ports_size] using
    saturate_size (ports rows) (table (ports rows) f)

theorem glue_width {R : Type} [DecidableEq R] (rows : List R) (a b : Slices.State R) :
    (glue rows a b).links.length ≤ (2*rows.length+2)^2 := by
  simp only [glue,keep,Nat.pow_two,← ports_size]
  apply table_size

theorem count_size {X : Type} {T : X → Prop} {E : X → X → Prop} {L : List X}
    (h : Wiring.Count T E n) (refl : ∀ x, T x → E x x) (s : ∀ x, T x → x ∈ L) :
    n ≤ L.length := by
  obtain ⟨B,b,rfl⟩ := h
  have u : B.Nodup := b.distinct.imp_of_mem (by
    intro x y a _ z e
    subst y
    exact z (refl x (b.inside x a)))
  exact u.length_le_of_subset (fun _ m => s _ (b.inside _ m))

def whole (I : Instance) : List (Vertex I) := labels (List.range (H I+1)) (rowList I)

theorem whole_size (I : Instance) : (whole I).length = (H I+1)*I.body.words.length + 2 := by
  unfold whole labels
  simp only [List.length_cons]
  rw [flat_size _ _ I.body.words.length (by intro; simp [rowList]),List.length_range]

theorem in_whole {x : Vertex I} (a : present I σ x) : x ∈ whole I := by
  rcases x with b|⟨j,r⟩
  · cases b <;> simp [whole,labels]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le a.1),
      List.mem_map.mpr ⟨r,rows_full I r,rfl⟩⟩))

theorem hidden_size (h : Slices.Valid (network I σ) i j p) :
    p.closed ≤ (H I+1)*I.body.words.length + 2 := by
  rw [← whole_size]
  exact count_size h.count (fun _ m => .point m.1) (fun _ m => in_whole (σ:=σ) m.1.1)

theorem output_size (ok : I.Legal) (σ : Bool) :
    (solve ok σ).1 ≤ (H I+1)*I.body.words.length + 2 := by
  have m := ((answerState_ok ok σ).result (rows_full I)).1
  rw [full_span] at m
  rw [← whole_size]
  exact count_size m (fun _ h => .point h) (fun _ h => in_whole h)

theorem counter_bound (h : readBits3 s = some I) (ok : I.Legal) :
    (H I+1)*I.body.words.length + 2 < 2^(2*s.length+3) := by
  have a := (y_bound h ok).1
  have m : I.body.words.length ≤ 2^s.length := by
    have := rows_le h; have := n_plus_one s.length; omega
  have b := Nat.mul_le_mul (show H I+1 ≤ 2^(s.length+1) by omega) m
  rw [← Nat.pow_add] at b
  rw [show 2*s.length+3=(s.length+1+s.length)+1+1 by omega,Nat.pow_succ,Nat.pow_succ]
  have u : 0 < (2:Nat)^(s.length+1+s.length) := Nat.pow_pos (by decide)
  omega

theorem state_bits (h : readBits3 s = some I) (ok : I.Legal)
    (a : Slices.Valid (network I σ) i j p) :
    p.closed < 2^(2*s.length+3) :=
  Nat.lt_of_le_of_lt (hidden_size a) (counter_bound h ok)

theorem output_bits (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    (solve ok σ).1 < 2^(2*s.length+3) :=
  Nat.lt_of_le_of_lt (output_size ok σ) (counter_bound h ok)

theorem star_size (I : Instance) (b : Bool) : (star I b).length ≤ 8 := by
  let A (i) := choices (fmt I) (pin I b i)
  have v (i) : (A i).length ≤ 2 := choices_size _ _
  apply Nat.le_trans _ (Nat.mul_le_mul (v 0) (Nat.mul_le_mul (v 1) (v 2)))
  apply flat_limit
  intro k _
  apply flat_limit
  intro x _
  rw [List.length_map]; exact Nat.le_refl _

end Wiring.Phase.Guards.Front.Cost

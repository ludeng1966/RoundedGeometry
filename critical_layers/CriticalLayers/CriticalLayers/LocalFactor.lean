import CriticalLayers.LocalSelection

/-! An optional representative is either present or removed. Repeating
the split gives the binomial transform of the Bell numbers. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {X : Type} {L O : List X} {x y z : X}


noncomputable def factor : Nat → Nat → Nat
  | k, 0 => bell k
  | k, d+1 => factor k d + factor (k-1) d

namespace Selection
variable [DecidableEq X]

def relax (x : X) (P : Selection L O) : Selection L (x::O) where
  rel := P.rel
  rev := fun _ _ h => P.rev h
  join := fun _ _ _ h g => P.join h g
  inside := fun _ _ h => P.inside h
  required := fun _ a m => P.required a (fun z => m (List.mem_cons_of_mem x z))

def skip (x : X) (P : Selection (L.erase x) O) : Selection L (x::O) where
  rel := P.rel
  rev := fun _ _ h => P.rev h
  join := fun _ _ _ h g => P.join h g
  inside := fun _ _ h => List.mem_of_mem_erase (P.inside h)
  required := by
    intro i a m
    have ne : i ≠ x := fun e => m (List.mem_cons.mpr (.inl e))
    exact P.required ((List.mem_erase_of_ne ne).mpr a)
      (fun z => m (List.mem_cons_of_mem _ z))

def takeHead (P : Selection L (x::O)) (h : P.rel x x) : Selection L O where
  rel := P.rel
  rev := fun _ _ g => P.rev g
  join := fun _ _ _ g f => P.join g f
  inside := fun _ _ g => P.inside g
  required := by
    intro i a m
    by_cases e : i=x
    · subst i; exact h
    exact P.required a (by simp [e,m])

def dropHead (once : L.Nodup) (P : Selection L (x::O)) (h : ¬P.rel x x) : Selection (L.erase x) O where
  rel := P.rel
  rev := fun _ _ g => P.rev g
  join := fun _ _ _ g f => P.join g f
  inside := by
    intro i j g
    have ne : i ≠ x := by rintro rfl; exact h (P.loop g)
    exact (List.mem_erase_of_ne ne).mpr (P.inside g)
  required := by
    intro i a m
    have ne : i ≠ x := by
      intro eq
      subst i
      exact once.not_mem_erase a
    exact P.required (List.mem_of_mem_erase a) (by simp [m,ne])

open Classical in
noncomputable def separate (once : L.Nodup) (P : Selection L (x::O)) :
    Selection L O ⊕ Selection (L.erase x) O :=
  if h : P.rel x x then .inl (takeHead P h) else .inr (dropHead once P h)

theorem merge_split (once : L.Nodup) (P : Selection L (x::O)) :
    Sum.elim (relax x) (skip x) (separate once P) = P := by
  unfold separate
  split <;> rfl

theorem split_merge (once : L.Nodup) (mem : x ∈ L) (fresh : x ∉ O)
    (P : Selection L O ⊕ Selection (L.erase x) O) :
    separate once (Sum.elim (relax x) (skip x) P) = P := by
  classical
  cases P with
  | inl q =>
    have h : (relax x q).rel x x := q.required mem fresh
    rw [Sum.elim_inl]
    unfold separate
    rw [dite_eq_left h]
    rfl
  | inr q =>
    have h : ¬(skip x q).rel x x := fun e => once.not_mem_erase (q.inside e)
    rw [Sum.elim_inr]
    unfold separate
    rw [dite_eq_right h]
    rfl

theorem capacity (u : L.Nodup) (v : O.Nodup) (s : O ⊆ L) :
    Nonempty (Deck (Selection L O) (factor L.length O.length)) := by
  induction O generalizing L with
  | nil => exact mandatory u
  | cons x O ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp v
    have m : x ∈ L := s (by simp)
    have sub : O ⊆ L := fun {_} h => s (List.mem_cons_of_mem x h)
    have rest : O ⊆ L.erase x := by
      intro y h
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub h)
    obtain ⟨A⟩ := ih u tail sub
    obtain ⟨B⟩ := ih (u.erase x) tail rest
    rw [List.length_cons,factor,← List.length_erase_of_mem m]
    exact ⟨via (A.sum B) (Sum.elim (relax x) (skip x)) (separate u)
      (split_merge u m fresh) (merge_split u)⟩

end Selection

end CriticalLayers.Profile

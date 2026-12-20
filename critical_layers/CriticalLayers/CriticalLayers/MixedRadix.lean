import CriticalLayers.LocalWord

/-! Pack each independent event using its exact radix. There is no
per-event padding to a power of two. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode


variable {X : Type} {xs : List X} {size part : X → Nat}

def mix (size part : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => size x * mix size part xs + part x

def unmix [DecidableEq X] (size : X → Nat) : List X → Nat → X → Nat
  | [], _, _ => 0
  | x::xs, t, i => if x=i then t % size x else unmix size xs (t / size x) i

theorem mix_lt (h : ∀ i ∈ xs, part i < size i) : mix size part xs < (xs.map size).prod := by
  induction xs with
  | nil => simp [mix]
  | cons x xs ih =>
    have m := h x (List.mem_cons_self ..)
    have k := ih (fun _ v => h _ (List.mem_cons_of_mem _ v))
    have le := Nat.mul_le_mul_left (size x) k
    rw [Nat.mul_succ] at le
    rw [mix,List.map_cons,List.prod_cons]
    omega

theorem unmix_mix [DecidableEq X] (h : ∀ i ∈ xs, part i < size i) (i : X) (m : i ∈ xs) :
    unmix size xs (mix size part xs) i = part i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have k := h x (List.mem_cons_self ..)
    rw [mix,unmix]
    split
    · next e =>
      subst i
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt k]
    next e =>
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt k,Nat.add_zero]
      exact ih (fun _ v => h _ (List.mem_cons_of_mem _ v)) ((List.mem_cons.mp m).resolve_left (Ne.symm e))

theorem fills_alphabet {n : Nat} (D : Deck X n) (s : X → Nat)
    (bound : ∀ x, s x < n) (unique : ∀ x y, s x = s y → x=y)
    (t : Nat) (l : t < n) : ∃ x, s x = t := by
  apply Classical.byContradiction
  intro bad
  have miss : t ∉ D.all.map s := by
    rintro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact bad ⟨x,e⟩
  have once := List.nodup_cons.mpr ⟨miss,nodup_image D.once unique⟩
  have m := once.length_le_of_subset (l₂:=List.range n) (by
    intro i a
    rcases List.mem_cons.mp a with eq|m
    · subst i; exact List.mem_range.mpr l
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (bound x))
  rw [List.length_range,List.length_cons,List.length_map,D.size] at m
  omega

end CriticalLayers.Profile

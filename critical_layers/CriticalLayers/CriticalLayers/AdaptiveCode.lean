import CriticalLayers.MixedRadix

/-! Executable mixed-radix codec specialized to the supplied heights.
full=false replaces all diagonal bits by true before ranking. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


def atChild (H : Matrix K n) (B : Bits n) (z : K × Fin n) (i j : Fin n) :=
  decide (i ∈ children H z ∧ j ∈ children H z ∧
    (z.1 < H i j ∨ z.1 = H i j ∧ B i j = true))

def digitOf (H : Matrix K n) (full : Bool) (B : Bits n) (z : K × Fin n) :=
  let L := children H z
  localRank (fun i j => decide (i ∈ L ∧ j ∈ L ∧
    (z.1 < H i j ∨ z.1 = H i j ∧ B i j = true))) L
    (L.filter (fun i => full && decide (H i i = z.1)))

def rank (H : Matrix K n) (full : Bool) (B : Bits n) :=
  mix (childCount H full) (digitOf H full (fill full B)) (events H)

def wordOf (H : Matrix K n) (full : Bool) (t : Nat) (z : K × Fin n) :=
  localRead (children H z) (optional H full z)
    (unmix (childCount H full) (events H) t z)

abbrev Words (K : Type) (n : Nat) := List ((K × Fin n) × Word (Fin n))

/-- One division per event. Keep the membership lists outside
the loops which calculate the labels. -/
def readWords (H : Matrix K n) (full : Bool) : List (K × Fin n) → Nat → Words K n
  | [], _ => []
  | z::zs, t =>
    let L := children H z
    let O := L.filter (fun i => full && decide (H i i = z.1))
    let m := factorDP L.length O.length
    (z,localRead L O (t % m)) :: readWords H full zs (t / m)

def expand (H : Matrix K n) (full : Bool) (t : Nat) : Words K n :=
  readWords H full (events H) t

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem readWords_eq (H : Matrix K n) (full : Bool) (t : Nat) (xs : List (K × Fin n))
    (d : xs.Nodup) :
    readWords H full xs t = xs.map (fun z =>
      (z,localRead (children H z) (optional H full z) (unmix (childCount H full) xs t z))) := by
  induction xs generalizing t with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp d
    change ((z,localRead (children H z) (optional H full z) (t % childCount H full z)) ::
      readWords H full xs (t / childCount H full z)) = _
    rw [List.map_cons,unmix,ite_eq_left rfl,ih _ tail]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro w m
    have ne : z ≠ w := fun e => fresh (e.symm ▸ m)
    rw [unmix,ite_eq_right ne]

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem expand_eq (H : Matrix K n) (full : Bool) (t : Nat) :
    expand H full t = (events H).map (fun z => (z,wordOf H full t z)) :=
  readWords_eq H full t _ (unique_nodup _)

def lookup : Words K n → K × Fin n → Word (Fin n)
  | [], _ => ⟨[],#v[]⟩
  | (z,w)::xs, i => if z=i then w else lookup xs i

def extractBit (H : Matrix K n) (W : Words K n) (i j : Fin n) :=
  (lookup W (node H i j)).related (leaderAt H (H i j) i) (leaderAt H (H i j) j)

def unrank (H : Matrix K n) (full : Bool) (t : Nat) : Bits n :=
  extractBit H (expand H full t)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
    [DecidableLE K] [DecidableLT K] in
theorem lookup_map (f : K × Fin n → Word (Fin n)) {xs : List (K × Fin n)} (m : z ∈ xs) :
    lookup (xs.map (fun z => (z,f z))) z = f z := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rw [List.map_cons,lookup]
    split
    · next eq => rw [eq]
    next ne => exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm ne))

theorem digit_correct (g : Good H) (Q : Completion H full) (m : z ∈ events H) :
    digitOf H full Q.val z < childCount H full z ∧
    (localRead (children H z) (optional H full z) (digitOf H full Q.val z)).related =
      atChild H Q.val z := by
  have a : (children H z).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  rw [childCount,factorDP_eq]
  exact local_correct a (a.sublist List.filter_sublist) (fun {_} h => (mem_optional.mp h).1)
    (separateAt g Q z m) (fun _ _ => decide_eq_true_iff)

theorem smaller (g : Good H) (ok : Coherent H B) (full : Bool) :
    rank H full B < messages H full :=
  mix_lt (fun _ m => (digit_correct g ⟨_,fill_standard full ok⟩ m).1)

theorem round_trip (g : Good H) (ok : Coherent H B) (full : Bool) :
    unrank H full (rank H full B) = fill full B := by
  let Q : Completion H full := ⟨_,fill_standard full ok⟩
  have bound (z) (m : z ∈ events H) := (digit_correct g Q m).1
  apply Eq.trans _ (combine_separate g Q)
  funext i j
  have m := in_events H i j
  unfold unrank extractBit
  rw [expand_eq,lookup_map _ m]
  have localEq : (wordOf H full (rank H full B) (node H i j)).related =
      atChild H Q.val (node H i j) := by
    unfold wordOf rank
    rw [unmix_mix bound (node H i j) m]
    exact (digit_correct g Q m).2
  rw [localEq]
  apply Bool.eq_iff_iff.mpr
  rw [test_bit,at_event _ (show (H i j,parent H (H i j) i) ∈ events H from m)]
  exact decide_eq_true_iff

end CriticalLayers.Profile

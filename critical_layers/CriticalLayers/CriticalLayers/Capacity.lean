import CriticalLayers.Symmetry

/-! The exact number of positions needed for a fixed grouping of
stations to accommodate every n-label partition by injection. -/
open Std Lean.Grind RN Wiring
namespace CriticalLayers.Station.Capacity
variable {P Q : Type} {n m : Nat}

def size (n : Nat) := ((List.finRange n).map (fun j => n/(j.val+1))).sum
abbrev Seat (n : Nat) := (j : Fin n) × Fin (n/(j.val+1))
def row (i : Fin n) : List (Seat n) :=
  (List.finRange (n/(i.val+1))).map (fun j => ⟨i,j⟩)

def seats (n : Nat) : Deck (Seat n) (size n) where
  all := (List.finRange n).flatMap row
  full := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  once := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact nodup_image (List.nodup_finRange _) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    apply (List.nodup_finRange n).imp
    intro i j ne x a y b e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact ne (Sigma.mk.inj e).1
  size := by simp [size,List.length_flatMap,row]

def designated (i : Fin n) : Seat n := ⟨i,⟨0,Nat.div_pos (by omega) (by omega)⟩⟩

theorem designated_inj (i j : Fin n) (e : designated i = designated j) : i=j :=
  congrArg Sigma.fst e

def group [DecidableEq Q] (A : Deck P m) (f : P → Q) (q : Q) :=
  A.all.filter (fun i => decide (f i=q))

theorem member [DecidableEq Q] {A : Deck P m} {f : P → Q} {q : Q} {p : P} :
    p ∈ group A f q ↔ f p = q := by simp [group,A.full]

theorem once [DecidableEq Q] (A : Deck P m) (f : P → Q) (q : Q) : (group A f q).Nodup :=
  List.filter_sublist.nodup A.once

theorem disjoint_slots [DecidableEq Q] (A : Deck P m) (f : P → Q)
    {qs : List Q} (h : qs.Nodup) : (qs.flatMap (group A f)).length ≤ m := by
  have dup : (qs.flatMap (group A f)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => once _ _ _,?_⟩
    apply h.imp
    intro u v ne x a y b e
    exact ne ((member.mp a).symm.trans ((congrArg f e).trans (member.mp b)))
  have := dup.length_le_of_subset (l₂:=A.all) (fun {_} _ => A.full _)
  rwa [A.size] at this

theorem long_enough (f : Q → List P) (xs : List Q) (w : Nat)
    (h : ∀ q ∈ xs, w ≤ (f q).length) : w * xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.mul_succ,List.flatMap_cons,List.length_append]
    omega

def heavier (w : Q → Nat) (a b : Q) := decide (w b ≤ w a)

def sorted (B : Deck Q n) (w : Q → Nat) : Deck Q n where
  all := B.all.mergeSort (heavier w)
  full := fun i => (List.mergeSort_perm _ _).mem_iff.mpr (B.full i)
  once := (List.mergeSort_perm _ _).symm.nodup B.once
  size := (List.mergeSort_perm _ _).length_eq.trans B.size

theorem prefix_bound (B : Deck Q n) (w : Q → Nat) (j : Fin n) :
    ∀ q ∈ (sorted B w).all.take (j.val+1), w ((sorted B w).decode j) ≤ w q := by
  let D := sorted B w
  have order : D.all.Pairwise (fun a b => w b ≤ w a) := by
    have t := List.pairwise_mergeSort (le:=heavier w)
      (by simp [heavier]; intros; omega) (by simp [heavier]; intros; omega) B.all
    simpa only [D,sorted,heavier,decide_eq_true_eq] using t
  intro q m
  change q ∈ D.all.take (j.val+1) at m
  obtain ⟨k,h,rfl⟩ := List.mem_take_iff_getElem.mp m
  have kl : k < j.val+1 := by omega
  have jl : j.val < D.all.length := by rw [D.size]; exact j.isLt
  change w D.all[j.val] ≤ w D.all[k]
  by_cases e : k=j.val
  · subst k; exact Nat.le_refl _
  exact (List.pairwise_iff_getElem.mp order) k j.val (by omega) jl (by omega)

def orderOf (f : Fin n → Fin n) :=
  sorted (Deck.fin n) (fun q => (group (Deck.fin n) f q).length)

theorem ranked_size (f : Fin n → Fin n) (q : Fin n) :
    (group (Deck.fin n) f q).length ≤ n / (((orderOf f).encode q).val+1) := by
  let D := orderOf f
  let j := D.encode q
  let w := group (Deck.fin n) f
  let ys := D.all.take (j.val+1)
  have h : ∀ u ∈ ys, (w q).length ≤ (w u).length := by
    have a := prefix_bound (Deck.fin n) (fun u => (w u).length) j
    change ∀ u ∈ ys, (w (D.decode (D.encode q))).length ≤ (w u).length at a
    rwa [D.decode_encode] at a
  have a := long_enough w ys (w q).length h
  have b : (ys.flatMap w).length ≤ n :=
    disjoint_slots _ _ ((List.take_sublist _ _).nodup D.once)
  have len : ys.length = j.val+1 := by
    unfold ys; rw [List.length_take,D.size]; omega
  rw [len] at a
  exact (Nat.le_div_iff_mul_le (by omega : 0 < j.val+1)).mpr (Nat.le_trans a b)

def place (f : Fin n → Fin n) (i : Fin n) : Seat n :=
  ⟨(orderOf f).encode (f i),
    ⟨(group (Deck.fin n) f (f i)).idxOf i,
      Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (member.mpr rfl)) (ranked_size f (f i))⟩⟩

theorem place_inj (f : Fin n → Fin n) (i j : Fin n) (e : place f i = place f j) : i=j := by
  have same : f i = f j := (orderOf f).inj (congrArg Sigma.fst e)
  have eq := congrArg (fun x : Seat n => x.2.val) e
  change (group (Deck.fin n) f (f i)).idxOf i = (group (Deck.fin n) f (f j)).idxOf j at eq
  rw [same] at eq
  let l := group (Deck.fin n) f (f j)
  have a : l.idxOf i < l.length := List.idxOf_lt_length_iff.mpr (member.mpr same)
  have b : l.idxOf j < l.length := List.idxOf_lt_length_iff.mpr (member.mpr rfl)
  have t := List.getElem_idxOf a
  change l.idxOf i = l.idxOf j at eq
  have e' := congrArg l.get (show (⟨l.idxOf i,a⟩ : Fin l.length) = ⟨l.idxOf j,b⟩ from Fin.ext eq)
  exact t.symm.trans (e'.trans (List.getElem_idxOf b))

end CriticalLayers.Station.Capacity

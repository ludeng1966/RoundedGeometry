import CriticalLayers.Capacity

/-! Transpositions extend a partial bijection to a permutation.
The harmonic diagram is optimal for the explicitly stated problem. -/
open Std Lean.Grind RN Wiring
namespace CriticalLayers.Station.Capacity
variable {P Q : Type} {n m : Nat}


def extend [DecidableEq Q] (u v : P → Q) : List P → Perm Q
  | [] => .identity _
  | i :: xs =>
    let τ := extend u v xs
    (Perm.exchange (τ.toFun (u i)) (v i)).comp τ

theorem extend_ok [DecidableEq Q] {u v : P → Q}
    (hu : ∀ i j, u i = u j → i=j) (hv : ∀ i j, v i = v j → i=j) (xs : List P) :
    ∀ i ∈ xs, (extend u v xs).toFun (u i) = v i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i m
    let τ := extend u v xs
    change (Perm.exchange (τ.toFun (u x)) (v x)).toFun (τ.toFun (u i)) = v i
    by_cases e : i=x
    · subst i; exact Perm.exchange_first ..
    have a : τ.toFun (u i) ≠ τ.toFun (u x) := fun q => e (hu _ _ (τ.inj q))
    have b : v i ≠ v x := fun q => e (hv _ _ q)
    have c : τ.toFun (u i) = v i := ih _ ((List.mem_cons.mp m).resolve_left e)
    rw [c] at a
    simp only [Perm.exchange,ite_eq_right a,c,ite_eq_right b]

def relocate (f : Fin n → Fin n) :=
  extend designated (place f) (List.finRange n)

def assign (f : Fin n → Fin n) (x : Seat n) := ((relocate f).toFun x).1

theorem assigned (f : Fin n → Fin n) (i : Fin n) :
    assign f (designated i) = (orderOf f).encode (f i) :=
  congrArg Sigma.fst (extend_ok designated_inj (place_inj f) _ i (List.mem_finRange i))

theorem assigned_iff (f : Fin n → Fin n) (i j : Fin n) :
    assign f (designated i) = assign f (designated j) ↔ f i = f j := by
  rw [assigned,assigned]
  exact ⟨(orderOf f).inj,congrArg _⟩

/-- A fixed grouping of the positions. Labels occupy distinct positions.
Neither the grouping nor its capacities can change with the requested relation. -/
def Universal (n : Nat) (f : P → Q) : Prop :=
  ∀ a : Partition n, ∃ e : Fin n → P, (∀ i j, e i = e j → i=j) ∧
    ∀ i j, f (e i) = f (e j) ↔ a.rel i j

theorem upper (n : Nat) : Universal n (Sigma.fst : Seat n → Fin n) := by
  intro a
  exact ⟨place a.label,place_inj _,fun i j =>
    Iff.trans ⟨(orderOf a.label).inj,congrArg (orderOf a.label).encode⟩ (a.label_iff i j)⟩

def block {t : Nat} (ht : 0 < t) (q : Fin (n/t)) (s : Fin t) : Fin n :=
  ⟨q.val*t+s.val,by
    have w := (Nat.le_div_iff_mul_le ht).mp (show q.val+1 ≤ n/t by omega)
    rw [Nat.succ_mul] at w
    omega⟩

theorem block_num {t : Nat} (ht : 0 < t) (q : Fin (n/t)) (s : Fin t) :
    (block ht q s).val/t = q.val := by
  change (q.val*t+s.val)/t = q.val
  rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt s.isLt, Nat.add_zero]

theorem large_groups [DecidableEq Q] (A : Deck P m) (f : P → Q) (u : Universal n f)
    (t : Nat) (ht : 0 < t) :
    ∃ c : Fin (n/t) → Q, (∀ i j, c i = c j → i=j) ∧
      ∀ i, t ≤ (group A f (c i)).length := by
  obtain ⟨e,inj,h⟩ := u (Partition.ofMap (fun i => i.val/t))
  let z : Fin t := ⟨0,ht⟩
  let c := fun q : Fin (n/t) => f (e (block ht q z))
  refine ⟨c,?_,?_⟩
  · intro i j w
    have eq : (block ht i z).val/t = (block ht j z).val/t := (h _ _).mp w
    rw [block_num,block_num] at eq
    exact Fin.ext eq
  intro i
  let v := fun s => e (block ht i s)
  have unique : ∀ x y, v x = v y → x=y := by
    intro x y eq
    have d := congrArg Fin.val (inj _ _ eq)
    exact Fin.ext (Nat.add_left_cancel d)
  have cover : (List.finRange t).map v ⊆ group A f (c i) := by
    intro p hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    exact member.mpr ((h _ _).mpr ((block_num ht i s).trans (block_num ht i z).symm))
  simpa using (nodup_image (List.nodup_finRange t) unique).length_le_of_subset cover

theorem lower (A : Deck P m) (f : P → Q) (u : Universal n f) : size n ≤ m := by
  classical
  have available (h : Fin n) := large_groups A f u (h.val+1) (by omega)
  let c := fun h => Classical.choose (available h)
  have spec (h) := Classical.choose_spec (available h)
  let atLevel := fun h : Fin n => fun j : Fin (n/(h.val+1)) =>
    (group A f (c h j))[h.val]'((spec h).2 j)
  let witness := fun p : Seat n => atLevel p.1 p.2
  have tag (h j) : f (atLevel h j) = c h j := member.mp (List.getElem_mem _)
  have rank (h j) : (group A f (f (atLevel h j))).idxOf (atLevel h j) = h.val := by
    rw [tag]
    exact (once A f (c h j)).idxOf_getElem _ _
  have inj : ∀ x y, witness x = witness y → x=y := by
    rintro ⟨h,j⟩ ⟨k,l⟩ e
    change atLevel h j = atLevel k l at e
    have d := rank h j
    rw [e,rank] at d
    have same : k=h := Fin.ext d
    subst k
    have eq := congrArg f e
    rw [tag,tag] at eq
    have jl : j=l := (spec h).1 _ _ eq
    subst j
    rfl
  have l := (nodup_image (seats n).once inj).length_le_of_subset (l₂:=A.all)
    (fun {_} _ => A.full _)
  rwa [List.length_map,(seats n).size,A.size] at l

end CriticalLayers.Station.Capacity

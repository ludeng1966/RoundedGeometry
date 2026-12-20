import CriticalLayers.RoofSpectrum

/-! Each seat carries a pair of positions. A permutation assigns
a class at the lower event and an independent bit at the upper event.
Both programs use the same absolute coordinates for every label. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
open Margin Quotients FiltrationCode
namespace Roof
variable {n : Nat} {r : K}

open Capacity
abbrev Position (n : Nat) := Seat n × Bool
def positions (n : Nat) := (seats n).prod Bits.rights
def mark (i : Fin n) : Position n := (designated i,false)
def target (f : Fin n → Fin n) (b : Fin n → Bool) (i : Fin n) : Position n :=
  (place f i,b i)

theorem mark_inj (i j : Fin n) (e : mark i = mark j) : i=j :=
  designated_inj i j (Prod.mk.inj e).1

theorem target_inj (f : Fin n → Fin n) (b : Fin n → Bool) (i j : Fin n)
    (e : target f b i = target f b j) : i=j := place_inj f i j (Prod.mk.inj e).1

def arrange (f : Fin n → Fin n) (b : Fin n → Bool) :=
  extend mark (target f b) (List.finRange n)

theorem arrange_ok (f : Fin n → Fin n) (b : Fin n → Bool) (i : Fin n) :
    (arrange f b).toFun (mark i) = target f b i :=
  extend_ok mark_inj (target_inj f b) _ _ (List.mem_finRange _)

def network (σ : Perm (Position n)) :=
  Clique.net (positions n) (fun x => (σ.toFun x).1.1)

def table (σ : Perm (Position n)) :=
  program (Clique.layout (positions n)) (network σ) (fun x => (σ.toFun x).2)

def compile (f : Fin n → Fin n) (b : Fin n → Bool) := table (arrange f b)

noncomputable def make (a : Token n) := compile a.1.label a.2
noncomputable def perm (a : Token n) := arrange a.1.label a.2

def pins (n : Nat) (i : Fin n) :=
  probe (Clique.layout (positions n)) (network (.identity _)) (mark i)

theorem tower_fixed (σ τ : Perm (Position n)) : SameTower K (table σ) (table τ) := by
  let h := τ.symm.comp σ
  have eq (x) : τ.toFun (h.toFun x) = σ.toFun x := τ.right _
  exact tower (b:=fun x => (σ.toFun x).2) (b':=fun x => (τ.toFun x).2)
    (Clique.rename (positions n) (fun x => (σ.toFun x).1.1) (fun x => (τ.toFun x).1.1) h
       (fun x => congrArg (fun p : Position n => p.1.1) (eq x)))
    rfl (fun x => congrArg Prod.snd (eq x)) _

theorem number (complete : CompleteD K) (z : Fin n) (σ : Perm (Position n))
    (mode : Mode) (n0 : 0 ≤ r) :
    Components (mode.track (table σ).Region r) (counts (size n*2) n false mode r) := by
  have onto (j : Fin n) : ∃ x, (σ.toFun x).1.1 = j :=
    ⟨σ.inv (mark j),congrArg (fun p : Position n => p.1.1) (σ.right (mark j))⟩
  apply counts_from_closed complete (program_grid _) (program_bound _) _ mode n0
  intro t nt
  exact (count_transfer complete (G:=network σ) rfl nt _ _).mp
    (Clique.raw_counts complete (positions n) (Deck.fin n) (mark z)
      (fun x => (σ.toFun x).1.1) onto nt)

def truth (a : Token n) (r : K) (i j : Fin n) :=
  if i=j then r < 3 ∨ r = 3 ∧ a.2 i = true
  else r < 5/2 ∨ r = 5/2 ∧ a.1.rel i j

theorem matrix (complete : CompleteD K) (a : Token n) (i j : Fin n) (n0 : 0 ≤ r) :
    ArcD (SafeMargin (make a).Region r)
      (embedPointD (pins n i)) (embedPointD (pins n j)) ↔ truth a r i j := by
  let L := Clique.layout (positions n)
  let σ := perm a
  let flag := fun x => (σ.toFun x).2
  have e (k) : σ.toFun (mark k) = target a.1.label a.2 k := arrange_ok ..
  unfold truth
  split
  · next eq =>
    subst j
    apply (diagonal (G:=network σ) rfl n0 L flag (mark i)).trans
    unfold flag
    rw [e]
    rfl
  next ne =>
    have d : mark i ≠ mark j := fun m => ne (mark_inj i j m)
    apply (off complete (G:=network σ) rfl n0 L flag d).trans
    unfold network
    rw [Clique.links,e,e]
    have iff : (target a.1.label a.2 i).1.1 = (target a.1.label a.2 j).1.1 ↔
        a.1.rel i j := Iff.trans
      ⟨(orderOf a.1.label).inj,congrArg (orderOf a.1.label).encode⟩ (a.1.label_iff i j)
    exact (or_iff_right d).trans (or_congr Iff.rfl (and_congr Iff.rfl iff))

open Classical in
theorem solve (complete : CompleteD K) (a : Token n) (i j : Fin n) :
    (make a).diagram.solve (pins n i) (pins n j) =
      if i=j then some (3,a.2 i) else some (5/2,decide (a.1.rel i j)) := by
  have spec := Program.correct complete (by omega) (make a) (pins n i) (pins n j)
  split
  · next eq =>
    apply answer_of_spectrum spec 3 _ (by rw [cast3]; grind)
    intro t nt
    rw [cast3,matrix complete _ _ _ nt,truth,ite_eq_left eq]
  next ne =>
    have e : ratLineD (K:=K) (5/2) = 5/2 := cast_rho false
    apply answer_of_spectrum spec (5/2) _ (by rw [e]; grind)
    intro t nt
    rw [e,decide_eq_true_iff,matrix complete _ _ _ nt,truth,ite_eq_right ne]

theorem global_field (complete : CompleteD K) (n : Nat) :
    ∃ c : VecD K (size n*2+1+1) → K, ∀ σ : Perm (Position n), FieldOf (table σ).Region c := by
  let τ := Perm.identity (Position n)
  obtain ⟨c,h⟩ := field_exists complete (by omega) (program_bound (table τ))
  exact ⟨c,fun σ => transfer_field h (interior (Clique.shared (positions n)
    (fun x => (τ.toFun x).1.1) (fun x => (σ.toFun x).1.1)) rfl _ _ _)⟩

end Roof
end Station
end CriticalLayers

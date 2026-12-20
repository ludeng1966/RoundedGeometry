import CriticalLayers.AllRadii
import CriticalLayers.Information

/-! Counting the messages for a whole filtration. The decoder is
chosen once for all dimensions, pin tables, fields, and admissible sets. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Station
namespace FiltrationCode
variable {n : Nat} {pins : Fin n → VecD K d} {i j : Fin n}

variable {k q : Nat} {X : Type}

theorem alphabet (D : Deck X k) (base : X) (h : k ≤ q) :
    ∃ enc : X → Fin q, ∃ dec : Fin q → X, ∀ x, dec (enc x) = x := by
  classical
  let enc := fun x => (D.encode x).castLE h
  let dec := fun i : Fin q => if p : i.val < k then D.decode ⟨i.val,p⟩ else base
  refine ⟨enc,dec,?_⟩
  intro x
  unfold dec enc
  split
  · exact D.decode_encode x
  next no => exact False.elim (no (D.encode x).isLt)

theorem size_bound (D : Deck X k) (m : X → Fin q)
    (inj : ∀ x y, m x = m y → x = y) : k ≤ q := by
  have o := (nodup_image D.once inj).length_le_of_subset
    (l₂:=List.finRange q) (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_map,D.size,List.length_finRange] using o

theorem flag_deck (n : Nat) : Nonempty (Deck (Fin n → Bool) (2^n)) := by
  induction n with
  | zero =>
    let e := fun _ : Fin 0 => false
    exact ⟨[e],fun f => by rw [show f = e by funext i; exact Fin.elim0 i]; simp,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨D⟩ := ih
    let B := D.prod Bits.rights
    let g := fun (x : (Fin n → Bool) × Bool) (i : Fin (n+1)) =>
      Fin.cases (motive:=fun _ => Bool) x.2 x.1 i
    have back (x) : ((fun i : Fin n => g x i.succ),g x 0) = x := by
      simp [g]
    have unique (x y) (e : g x = g y) : x = y := by
      rw [← back x,← back y,e]
    refine ⟨B.all.map g,?_,nodup_image B.once unique,by rw [List.length_map,B.size,Nat.pow_succ]⟩
    intro f
    refine List.mem_map.mpr ⟨((fun i => f i.succ),f 0),B.full _,?_⟩
    funext i
    cases i using Fin.cases <;> simp [g]

abbrev Token (n : Nat) := Partition n × (Fin n → Bool)

noncomputable def tokens (n : Nat) : Deck (Token n) (bell n * 2^n) :=
  (catalog n).prod (Classical.choice (flag_deck n))

def Recovery (K : Type) [LE K] [LT K] [Field K] (n q : Nat) (all : Bool) :=
  ∃ read : ∀ d, (Fin n → VecD K d) → (VecD K d → K) → Fin q →
      Radius K → Fin n → Fin n → Prop,
  ∀ d (pins : Fin n → VecD K d) (c : VecD K d → K) (S : VecD K d → Prop),
    FieldOf S c → ∃ m, ∀ t : Radius K, ∀ i j, (all = true ∨ i ≠ j) →
      (read d pins c m t i j ↔ ArcD (SafeMargin S t.val) (pins i) (pins j))

theorem off_upper (h : bell n ≤ q) : Recovery K n q false := by
  obtain ⟨enc,dec,inv⟩ := alphabet (catalog n) (Partition.diagonal n) h
  refine ⟨fun _ p c m => readPair p c (dec m),?_⟩
  intro d p c S f
  refine ⟨enc (message p c S),?_⟩
  intro r i j ne
  simp only [inv]
  exact off_diagonal f (by grind) r

theorem full_upper (h : bell n * 2^n ≤ q) : Recovery K n q true := by
  classical
  obtain ⟨enc,dec,inv⟩ := alphabet (tokens n) (Partition.diagonal n,fun _ => false) h
  refine ⟨fun _ p c m => readMatrix p c (readFlags p c (fun i => (dec m).2 i = true))
    (dec m).1,?_⟩
  intro d p c S f
  obtain ⟨msg,ok⟩ := all_radii f p
  let b := fun i => decide (flags p c S i)
  refine ⟨enc (msg,b),?_⟩
  intro t i j _
  have e : (fun i => b i = true) = flags p c S :=
    funext fun i => propext (decide_eq_true_iff)
  simp only [inv]
  change readMatrix p c (readFlags p c (fun i => b i = true)) msg t i j ↔ _
  rw [e,diagonal_flags f]
  exact ok t.val t.property i j

theorem off_exact (complete : CompleteD K) (hn : 2 ≤ n) :
    Recovery K n q false ↔ bell n ≤ q := by
  refine ⟨?_,off_upper⟩
  rintro ⟨read,ok⟩
  obtain ⟨_,_,p,_,build,c,_,h⟩ := realize_partition complete n hn
  let pins := fun i => embedPointD (K:=K) (p i)
  have get (a) := ok _ pins c _ (h.common a)
  let m := fun a => Classical.choose (get a)
  let r : Radius K := ⟨5/2,by grind⟩
  have eq (a i j) (ne : i ≠ j) : read _ pins c (m a) r i j ↔ a.rel i j :=
    (Classical.choose_spec (get a) r i j (.inr ne)).trans (h.critical_labels a i j)
  apply size_bound (catalog n) m
  intro a b e
  apply Partition.ext
  intro i j
  by_cases same : i=j
  · subst j
    exact iff_of_true (a.laws.refl i) (b.laws.refl i)
  rw [← eq a i j same,← eq b i j same,e]

end FiltrationCode
end CriticalLayers

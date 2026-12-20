import CriticalLayers.OrthantTower

/-! One sign coordinate per bit. On unused addresses we repeat the
first table. This is sharp for covers indexed by binary addresses,
without imposing any dimension lower bound on unrelated realizations. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile.Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d k n : Nat}
variable {x y : VecD K (k+d)} {p q : VecD K d} {u v : VecD K k} {a r : K}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]


open FiltrationCode Numbering

def digitsOf (k t : Nat) : Address k := fun i => t.testBit i.val

theorem number_digits {t : Nat} (h : t < 2^k) :
    flagsNumber (digitsOf k t) = t := by
  have l := flags_bound (digitsOf k t)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i < k
  · exact flags_read (digitsOf k t) ⟨i,e⟩
  have equal (s : Nat) (b : s < 2^k) : s.testBit i = false := by
    have r := Nat.testBit_mod_two_pow s k i
    rw [Nat.mod_eq_of_lt b] at r
    simpa [e] using r
  rw [equal _ l,equal _ h]

def Cover (H : Matrix K n) (k : Nat) :=
  ∃ read : Address k → Bits n,
    (∀ u, Coherent H (read u)) ∧ ∀ B, Coherent H B → ∃ u, read u = B

def serials (H : Matrix K n) (k : Nat) (B : Bits n) : Address k :=
  digitsOf k (rank H true B)

def table (H : Matrix K n) (u : Address k) :=
  let t := flagsNumber u
  unrank H true (if t < messages H true then t else 0)

variable {H : Matrix K n} {B : Bits n}

theorem table_valid (g : Good H) (u : Address k) : Coherent H (table H u) := by
  obtain ⟨_,v⟩ := (Good.exists_bits g.nonneg).mpr g
  have bound := smaller g v true
  unfold table
  apply (full_range g _).1.1
  split <;> omega

theorem retrieve (g : Good H) (fits : Solver.width (messages H true) ≤ k)
    (ok : Coherent H B) : table H (serials H k B) = B := by
  have u := smaller g ok true
  have l := Nat.lt_of_lt_of_le u ((Solver.width_iff _ _).mp fits)
  simp only [table,serials,number_digits l,ite_eq_left u,round_trip g ok]
  exact unchanged ⟨ok,by intro h; contradiction⟩

theorem cover_iff (g : Good H) :
    Cover H k ↔ Solver.width (messages H true) ≤ k := by
  refine ⟨?_,fun l => ⟨table H,table_valid g,fun _ h => ⟨_,retrieve g l h⟩⟩⟩
  rintro ⟨read,_,surj⟩
  apply (sharp_width g true k).mp
  refine ⟨fun i => read (digitsOf k i.val),?_⟩
  intro B h
  obtain ⟨u,e⟩ := surj B h
  refine ⟨⟨flagsNumber u,flags_bound _⟩,?_⟩
  have v : digitsOf k (flagsNumber u) = u := funext (flags_read u)
  intro i j _
  dsimp only
  rw [v,e]

end CriticalLayers.Profile.Orthant

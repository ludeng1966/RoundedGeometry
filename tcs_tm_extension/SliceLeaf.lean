import SliceTouch

open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
variable {s : Letter I} {u v : Strand I} {j : Nat}

def pinRead (I : Instance) (s : Letter I) (σ b : Bool) (u : Strand I) : Bool :=
  match s.1 with
  | some j => belongs I σ b (shift j u)
  | none => false

theorem pinRead_iff (ok : I.Legal) (h : j < lengthY I) (σ b : Bool) (u : Strand I) :
    pinRead I ((extract I).seam j) σ b u ↔ belongs I σ b (shift j u) := by
  unfold pinRead
  change (match (extract I).marked j with | some k => _ | none => _) = true ↔ _
  cases e : (extract I).marked j with
  | some k =>
    have eq : k=j := by unfold Input.marked at e; split at e <;> simp_all
    subst k; exact Iff.rfl
  | none =>
    exact ⟨by simp,fun m => False.elim ((quiet h e u.1).2.2 (attached_mark ok m))⟩

def liveRead (ok : I.Legal) (s : Letter I) (σ : Bool) : Boundary I → Bool
  | .inl b => pinOK I σ b
  | .inr u => onRow ok s σ u

def linkRead (ok : I.Legal) (s : Letter I) (σ : Bool) : Boundary I → Boundary I → Bool
  | .inl a, .inl b => a == b
  | .inl b, .inr u => pinRead I s σ b u
  | .inr u, .inl b => pinRead I s σ b u
  | .inr u, .inr v => edgeRead ok s σ u v

theorem place_row (j : Nat) (u : Strand I) :
    place j (j+1) (.inr u) = (Sum.inr (shift j u) : Vertex I) := by
  rcases u with ⟨b,r⟩
  cases b <;> rfl

theorem liveRead_iff (ok : I.Legal) (h : j < lengthY I) (σ : Bool) (p : Boundary I) :
    liveRead ok ((extract I).seam j) σ p ↔ present I σ (place j (j+1) p) := by
  rcases p with b|u
  · exact Iff.rfl
  rw [place_row]; exact onRow_iff ok h σ u

theorem linkRead_iff (ok : I.Legal) (h : j < lengthY I) (σ : Bool) (p q : Boundary I) :
    linkRead ok ((extract I).seam j) σ p q ↔
      connects I σ (place j (j+1) p) (place j (j+1) q) := by
  rcases p with a|u <;> rcases q with b|v
  · exact Iff.rfl
  · rw [place_row]; exact pinRead_iff ok h σ a v
  · rw [place_row]; exact pinRead_iff ok h σ b u
  rw [place_row,place_row]; exact edgeRead_iff ok _ σ u v

def test (ok : I.Legal) (σ : Bool) (s : Letter I) (p q : Boundary I) : Bool :=
  liveRead ok s σ p && (liveRead ok s σ q && linkRead ok s σ p q)

def rowList (I : Instance) : List (Row I) := List.finRange I.body.words.length
theorem rows_full (I : Instance) : Full (rowList I) := fun r => List.mem_finRange r

def leaf (ok : I.Legal) (σ : Bool) (s : Letter I) :=
  Slices.base (rowList I) (test ok σ s)

theorem leaf_ok (ok : I.Legal) (σ : Bool) (j : Nat) (h : j < lengthY I) :
    Slices.Valid (network I σ) j (j+1) (leaf ok σ ((extract I).seam j)) := by
  apply base_ok (rows_full I)
  intro p q
  simp only [test,Bool.and_eq_true,liveRead_iff ok h,linkRead_iff ok h]
  exact Iff.rfl

end Wiring.Phase.Guards.Front

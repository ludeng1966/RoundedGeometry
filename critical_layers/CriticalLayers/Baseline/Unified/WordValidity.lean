import Unified.Legacy

/-! Discharge the well-formed word condition at both input parsers. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

private theorem parsed_bind {A B : Type} {x : Option A} {f : A → Option B} {b : B}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem guarded {p : Prop} [Decidable p] {a : Unit}
    (h : (guard p : Option Unit) = some a) : p := by
  unfold guard at h
  split at h
  · assumption
  contradiction

theorem checked_rows (s : Stmt) (length : ∀ i, ∀ h : i < s.words.size,
    s.words[i].size = Dim s - 1)
    (ok : (s.words.all fun row => row.all fun g => -top ≤ g.a && g.a ≤ g.b && g.b ≤ top) = true) :
    ValidWordsD s := by
  intro w h i v
  have k : i.val-1 < s.words[w].size := by rw [length w h]; omega
  have a := (Array.all_eq_true.mp (Array.all_eq_true.mp ok w h)) _ k
  rw [getElem!_pos s.words w h,getElem!_pos s.words[w] (i.val-1) k]
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  unfold Valid; omega

theorem rational_valid {eps : String} {ts : List String} {a : InputQ}
    (h : rationalQ eps ts = some a) : ValidWordsD a.stmt := by
  unfold rationalQ at h
  split at h
  · obtain ⟨d,_,h⟩ := parsed_bind h
    obtain ⟨m,_,h⟩ := parsed_bind h
    obtain ⟨base,_,h⟩ := parsed_bind h
    obtain ⟨_,_,h⟩ := parsed_bind h
    obtain ⟨den,_,h⟩ := parsed_bind h
    obtain ⟨vs,_,h⟩ := parsed_bind h
    obtain ⟨_,_,h⟩ := parsed_bind h
    obtain ⟨_,_,h⟩ := parsed_bind h
    obtain ⟨_,_,h⟩ := parsed_bind h
    obtain ⟨_,u,h⟩ := parsed_bind h
    have words := guarded u
    rw [← Option.some.inj h]
    apply checked_rows _ _ words
    intro i hi
    simp only [Array.getElem_ofFn,Array.size_ofFn,Dim]
  contradiction

theorem binary_valid {file eps : String} {xs : Option (Array Int)} {a : InputQ}
    (h : binaryQ file eps xs = some a) : ValidWordsD a.stmt := by
  unfold binaryQ at h
  split at h
  · rename_i s parsed
    obtain ⟨_,_,h⟩ := parsed_bind h
    obtain ⟨_,_,h⟩ := parsed_bind h
    have valid := (statement_goodD (parse_successD _ _ _ parsed)).valid
    cases xs with
    | none => rw [← Option.some.inj h]; exact valid
    | some x =>
      obtain ⟨_,_,h⟩ := parsed_bind h
      rw [← Option.some.inj h]
      exact valid
  contradiction

theorem parsed_valid {file eps : String} {a : InputQ} (h : parseQ file eps = some a) :
    ValidWordsD a.stmt := by
  unfold parseQ at h
  split at h
  · exact rational_valid h
  · split at h
    · obtain ⟨_,_,h⟩ := parsed_bind h
      exact binary_valid h
    contradiction
  exact binary_valid h

end Legacy
end Unified

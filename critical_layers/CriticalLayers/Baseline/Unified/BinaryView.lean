import Unified.RationalView

/-! Exact input translation on the centimetre route, and a single
canonical view for every successful pair of query parses. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

theorem unscaled_ticks (D : DenQ) (x : Int) :
    tickRatD D (multQ D*x+0) = dyadicD (K:=Rat) x := by
  rw [Int.add_zero,tick_val,vscale]

theorem translated_ticks (h : (100:Int) ∣ multQ D) (x y z : Int) :
    tickRatD D (multQ D*x+(z*(multQ D*unitQ/100)-multQ D*y)) =
    dyadicD (K:=Rat) x + (Rat.divInt z 100 - dyadicD y) := by
  rw [tick_val,vadd,vsub,vscale,vscale,← tick_val,Int.mul_comm z]
  exact congrArg (fun v : Rat => dyadicD x + (v - dyadicD y)) (fraction_val (base:=100) h z)

theorem binary_view {file e r : String} {xs : Option (Array Int)} {a b : InputQ}
    (p : binaryQ file e xs = some a) (q : binaryQ file r xs = some b) : view a = view b := by
  unfold binaryQ at p q
  cases ps : parseAll statement file with
  | error =>
    rw [ps] at p
    contradiction
  | ok s =>
    rw [ps] at p q
    obtain ⟨_,p,q⟩ := two_reads p q
    obtain ⟨d1,u,p⟩ := one_read p
    obtain ⟨d2,v,q⟩ := one_read q
    cases xs with
    | none =>
      rw [← Option.some.inj p,← Option.some.inj q]
      apply View.same
      · rfl
      · rfl
      intro i j h
      have eq : i=j := Fin.ext h
      subst j
      simp only [view,pinsRatD,unscaled_ticks,and_self]
    | some xs =>
      obtain ⟨_,_,p⟩ := one_read p
      obtain ⟨_,_,q⟩ := one_read q
      have m1 : (100:Int) ∣ multQ d1 := denominator u
      have m2 : (100:Int) ∣ multQ d2 := denominator v
      rw [← Option.some.inj p,← Option.some.inj q]
      apply View.same
      · rfl
      · rfl
      intro i j h
      have eq : i=j := Fin.ext h
      subst j
      simp only [view,pinsRatD,translated_ticks m1,translated_ticks m2,and_self]

theorem same_view {file e r : String} {a b : InputQ}
    (p : parseQ file e = some a) (q : parseQ file r = some b) : view a = view b := by
  unfold parseQ at p q
  cases l : splitQ file with
  | nil =>
    rw [l] at p q
    exact binary_view p q
  | cons first tail =>
    rw [l] at p q
    by_cases rs : first = "RSTMT"
    · subst first
      exact rational_view p q
    by_cases ls : first = "LAS100"
    · subst first
      cases a0 : file.splitOn "\n" with
      | nil => simp [a0] at p
      | cons h t =>
        simp only [a0] at p q
        obtain ⟨_,p,q⟩ := two_reads p q
        exact binary_view p q
    split at p
    · grind
    · grind
    split at q
    · grind
    · grind
    exact binary_view p q

end Legacy
end Unified

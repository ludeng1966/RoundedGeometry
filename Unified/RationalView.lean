import Unified.Snapshot

/-! Independence of rational boxes from the radius requested by a certificate. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

theorem get_array {X : Type} [Inhabited X] (n : Nat) (f : Fin n → X) (i : Nat) (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by rwa [Array.size_ofFn]),Array.getElem_ofFn]

theorem two_reads {X Y : Type} {x : Option X} {f g : X → Option Y} {a b : Y}
    (u : (x >>= f) = some a) (v : (x >>= g) = some b) :
    ∃ z, f z = some a ∧ g z = some b := by
  obtain ⟨z,m,n⟩ := Option.bind_eq_some_iff.mp u
  obtain ⟨w,l,k⟩ := Option.bind_eq_some_iff.mp v
  rw [m] at l
  cases l
  exact ⟨z,n,k⟩

theorem one_read {X Y : Type} {x : Option X} {f : X → Option Y} {a : Y}
    (u : (x >>= f) = some a) : ∃ z, x = some z ∧ f z = some a :=
  Option.bind_eq_some_iff.mp u

set_option maxHeartbeats 550000 in
theorem rational_view {ts : List String} {e r : String} {a b : InputQ}
    (p : rationalQ e ts = some a) (q : rationalQ r ts = some b) : view a = view b := by
  unfold rationalQ at p q
  split at p
  · obtain ⟨d,p,q⟩ := two_reads p q
    obtain ⟨m,p,q⟩ := two_reads p q
    obtain ⟨base,p,q⟩ := two_reads p q
    obtain ⟨_,p,q⟩ := two_reads p q
    obtain ⟨d1,u,p⟩ := one_read p
    obtain ⟨d2,v,q⟩ := one_read q
    obtain ⟨data,p,q⟩ := two_reads p q
    obtain ⟨_,p,q⟩ := two_reads p q
    obtain ⟨_,_,p⟩ := one_read p
    obtain ⟨_,_,q⟩ := one_read q
    obtain ⟨_,_,p⟩ := one_read p
    obtain ⟨_,_,q⟩ := one_read q
    obtain ⟨_,_,p⟩ := one_read p
    obtain ⟨_,_,q⟩ := one_read q
    have h1 := fraction_val (denominator u)
    have h2 := fraction_val (denominator v)
    rw [← Option.some.inj p,← Option.some.inj q]
    apply View.same
    · simp only [view,Dim,Array.size_ofFn]
    · rfl
    intro i j same
    have a : i.val < d := by simpa only [view,Dim,Array.size_ofFn] using i.isLt
    have b : j.val < d := by omega
    simp only [view,pinsRatD,pinMargin,get_array _ _ _ a,get_array _ _ _ b,
      get_array 2 _ 0 (by decide),get_array 2 _ 1 (by decide),h1,h2]
    simp only [same,and_self]
  contradiction

end Legacy
end Unified

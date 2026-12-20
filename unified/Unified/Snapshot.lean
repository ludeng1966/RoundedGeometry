import Unified.Certificates

/-!
Canonicalized query data. Adjusting an input multiplier to make a
requested radius integral must leave every coordinate, word and pin
unchanged in physical units. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

set_option exponentiation.threshold 2048

structure View where
  d : Nat
  words : Array (Array Seg)
  lo : Fin d → Rat
  hi : Fin d → Rat
  p : Fin d → Rat
  b : Fin d → Rat

def view (a : InputQ) : View :=
  ⟨Dim a.stmt,a.stmt.words,pinsRatD a.den a.scene.l,pinsRatD a.den a.scene.h,
    pinsRatD a.den a.scene.p,pinsRatD a.den a.scene.b⟩

theorem View.same {a b : View} (d : a.d = b.d) (w : a.words = b.words)
    (axis : ∀ i j, i.val = j.val →
      a.lo i = b.lo j ∧ a.hi i = b.hi j ∧ a.p i = b.p j ∧ a.b i = b.b j) :
    a=b := by
  obtain ⟨x,s,l,h,p,q⟩ := a
  obtain ⟨y,t,u,v,r,m⟩ := b
  dsimp only at d w axis
  subst y t
  have l0 : l=u := funext fun i => (axis i i rfl).1
  have h0 : h=v := funext fun i => (axis i i rfl).2.1
  have p0 : p=r := funext fun i => (axis i i rfl).2.2.1
  have q0 : q=m := funext fun i => (axis i i rfl).2.2.2
  rw [l0,h0,p0,q0]

def View.program (a : View) (h : 0 < a.d) : Program a.d :=
  let gate := fun w (i : Fin a.d) =>
    let r := a.words[w]![i.val-1]!
    Unified.Gate.mk i ⟨0,h⟩ binary32 r.a r.b
  let mk := fun w => ((List.finRange a.d).filter fun i => i.val != 0).map (gate w)
  ⟨fun _ => binary32,a.lo,a.hi,(List.range a.words.size).map mk⟩

def View.solve (a : View) (h : 0 < a.d) := (a.program h).diagram.solve a.p a.b

theorem view_eq (a : InputQ) (h : 0 < Dim a.stmt) :
    (view a).solve h = solve a.den a.scene h := rfl

theorem from_view {a b : InputQ} (same : view a = view b)
    (ha : 0 < Dim a.stmt) (hb : 0 < Dim b.stmt) :
    solve a.den a.scene ha = solve b.den b.scene hb := by
  rw [← view_eq,← view_eq]
  have congr (x y : View) (eq : x=y) (l : 0 < x.d) (m : 0 < y.d) :
      x.solve l = y.solve m := by subst y; rfl
  exact congr _ _ same ha hb

theorem tick_val (D : DenQ) (x : Int) : tickRatD D x = valQ (K:=Rat) D x := by
  rw [tickRatD,Rat.divInt_eq_div,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,
    valQ,dyadicD,Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_mul]
  exact (Semiring.mul_assoc _ _ _).symm

private def scaleAux (factor : Nat → Nat) (base : Nat) (eps : String) : Option DenQ := do
  let b ← match eps.splitOn "/" with
    | [_] => some 1
    | [_,v] => v.toNat?
    | _ => none
  let d := base * (b / factor b)
  if h : 0 < d then return ⟨d,h⟩ else none

private theorem scale_dvd (factor : Nat → Nat) (base : Nat) (eps : String)
    (h : scaleAux factor base eps = some D) : (base:Int) ∣ multQ D := by
  have out (n : Nat) (m : (if h : 0 < base*n then some (⟨base*n,h⟩ : DenQ) else none) = some D) :
      (base:Int) ∣ multQ D := by
    split at m
    · rw [← Option.some.inj m,multQ]
      simp only [Int.natCast_mul]
      exact Int.dvd_mul_right _ _
    contradiction
  unfold scaleAux at h
  split at h
  · exact out (1 / factor 1) h
  · obtain ⟨b,_,v⟩ := Option.bind_eq_some_iff.mp h
    exact out (b / factor b) v
  contradiction

theorem denominator {base : Nat} {eps : String} (h : scaleForQ base eps = some D) :
    (base:Int) ∣ multQ D :=
  scale_dvd (fun b => b.gcd (base*2^1074)) base eps h

theorem fraction_val {base : Nat} (h : (base:Int) ∣ multQ D) (x : Int) :
    tickRatD D (multQ D * unitQ / (base:Int) * x) = Rat.divInt x base := by
  have pos : 0 < multQ D := by unfold multQ; have := D.property; omega
  have b : (base:Int) ≠ 0 := by
    rintro e
    rw [e] at h
    obtain ⟨i,u⟩ := h
    omega
  have n : (2:Int)^1074 * multQ D ≠ 0 :=
    Int.mul_ne_zero (by exact Int.ne_of_gt (Int.pow_pos (by decide))) (by omega)
  rw [tickRatD,Rat.divInt_eq_divInt_iff n b,Int.mul_right_comm,
    Int.ediv_mul_cancel (Int.dvd_mul_of_dvd_left h),unitQ]
  rw [Int.mul_comm _ x,Int.mul_comm (multQ D)]

end Legacy
end Unified

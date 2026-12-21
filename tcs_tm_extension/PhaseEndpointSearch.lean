import PhaseRational

/-! Endpoint searches using the serial arithmetic, including the
negative midpoint and outer ranks. The third bound below concerns
all twelve source coordinates from the parser. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
variable {q : Rat}

def lowerCells (w : Nat) (p : Int → Bool × Nat) : Nat → Int → Int → Int × Nat
  | 0,a,_ => (a,1)
  | t+1,a,b =>
    let h := before w a b
    if h.1 then
      let z := add w a b
      let m := floorBy w z.1 2
      let e := add w m.1 1
      let u := p m.1
      let v := if u.1 then lowerCells w p t a m.1 else lowerCells w p t e.1 b
      (v.1,h.2+z.2+m.2+e.2+u.2+v.2+3)
    else (a,h.2+1)

def unitPrice (w : Nat) := quantum w+7*w+14

theorem lower_cells {p : Int → Bool × Nat} {f : Int → Bool} {A B : Int} {b : Nat}
    (bound : ∀ i, A ≤ i → i < B → (p i).1 = f i ∧ (p i).2 ≤ b)
    (lo : -(2^n:Int) ≤ A) (hi : B ≤ (2^n:Int)) (s : Large n w)
    (l : A ≤ x) (u : y ≤ B) (g : x ≤ y) (k : Nat) :
    (lowerCells w p k x y).1 = (lookup f k x y).1 ∧
    (lowerCells w p k x y).2 ≤ w+3+(lookup f k x y).2.length*(unitPrice w+b) := by
  unfold Large at s
  simp only [← show ((2:Nat):Int) = 2 by rfl,← Int.natCast_pow] at lo hi
  induction k generalizing x y with
  | zero => simp [lowerCells,lookup]
  | succ k ih =>
    have c := before_ok (x:=x) (y:=y) (fits (n:=n) (by omega) (by omega : n<w))
      (fits (n:=n) (by omega) (by omega))
    simp only [lowerCells,lookup,c.1,decide_eq_true_eq]
    by_cases h : x<y
    · have m := bound ((x+y)/2) (by omega) (by omega)
      have i := ih (x:=x) (y:=(x+y)/2) l (by omega) (by omega)
      have j := ih (x:=(x+y)/2+1) (y:=y) (by omega) u (by omega)
      have a := add_ok (x:=x) (y:=y) (fits (n:=n) (by omega) (by omega : n<w))
        (fits (n:=n) (by omega) (by omega))
      have r : (x+y).natAbs ≤ 2^(n+1) := by rw [Nat.pow_succ]; omega
      have z := small w
      have d := floor_ok (fits r (by omega : n+1<w)) (d:=2) (by omega) (by decide)
      have e := add_ok (x:=(x+y)/2) (y:=1) (fits (n:=n) (by omega) (by omega : n<w)) (by omega)
      cases v : f ((x+y)/2) <;>
        simp only [h,↓reduceIte,a.1,d.1,show ((2:Nat):Int)=2 by rfl,m.1,e.1,v,
          Bool.false_eq_true,List.length_cons,Nat.succ_mul,unitPrice] at i j ⊢ <;>
        constructor <;> first | exact i.1 | exact j.1 | omega
    simp only [h,↓reduceIte,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨trivial,by omega⟩

def quickCells (w n : Nat) (F : Rank.Format) (q : Rat) :=
  let r := clearCells w F q
  let z := lowerCells w (leftCells w F r.1) (n+2) (-Unified.limit F-1) (Unified.limit F+1)
  (z.1,r.2+z.2+1)

def lookupBase (w : Nat) := 2*quantum w+w+7
def lookupPrice (w : Nat) := unitPrice w + leftMax w

theorem quick_cells (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q) :
    (quickCells w n F q).1 = quickIndex F q ∧
      (quickCells w n F q).2 ≤ lookupBase w + (quickTrace n F q).2.length * lookupPrice w := by
  have b := rank_limit p
  have h := clear_cells p l a
  have u : Unified.limit F+1 ≤ (2^n:Int) := by
    rw [← show ((2:Nat):Int)=2 by rfl,← Int.natCast_pow];unfold Unified.limit; omega
  have z := lower_cells (fun i m e => left_cells p l a m (Int.le_of_lt_add_one e))
    (by omega : -(2^n:Int) ≤ -Unified.limit F-1) u l (Int.le_refl _) (Int.le_refl _)
    (by unfold Unified.limit; omega) (n+2)
  let f := leftCells w F (numerator F q,denominator F q)
  let j := lowerCells w f (n+2) (-Unified.limit F-1) (Unified.limit F+1)
  have e : j.1 = (quickTrace n F q).1 ∧ j.2 ≤ w+3+(quickTrace n F q).2.length * lookupPrice w := z
  simp only [quickCells,h.1]
  refine ⟨e.1.trans (quick_ok p q).1,?_⟩
  change (clearCells w F q).2 + j.2 + 1 ≤ _
  unfold lookupBase; omega

def endpointWork (w n : Nat) (I : Instance) :=
  Input.sum (coordinates4 I) fun q => (quickCells w n (fmt I) q).2

def endpointMax (w n : Nat) := 12*lookupBase w + 12*(n+2)*lookupPrice w

theorem endpoint_bound (h : readBits3 s = some I) (l : Large s.length w) :
    (endpointWork w s.length I ≤ endpointMax w s.length) ∧
    (coordinates4 I).map (fun q => (quickCells w s.length (fmt I) q).1) =
      (coordinates4 I).map (quickIndex (fmt I)) := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  obtain ⟨sz,v⟩ := finder_bound h
  have m : (coordinates4 I).length = 12 := by
    unfold coordinates4
    rw [flat_size _ _ 4 (by intro; rfl),List.length_finRange]
  refine ⟨?_,List.map_congr_left (fun q z => (quick_cells p l (v q z).1).1)⟩
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right (lookupBase w) (Nat.le_of_eq m))
    (Nat.mul_le_mul_right (lookupPrice w) sz))
  exact sum_fee (fun q z => (quick_cells p l (v q z).1).2)

end Wiring.Phase.Guards.Front.Cost

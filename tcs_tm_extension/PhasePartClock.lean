import PhaseChoice

/-! Clock the same outer bisection for score labels and lattice
labels. The reference label is evaluated once per output run. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open Input
variable {f : Nat → Nat × Nat} {label : Nat → Nat}
variable {a m b N : Nat}

def Labelled (w b a m : Nat) (f : Nat → Nat × Nat) (label : Nat → Nat) :=
  ∀ j, a≤j → j≤a+m → (f j).1 = label j ∧ label j < 2^w ∧ (f j).2 ≤ b

def equalAt (w : Nat) (f : Nat → Nat × Nat) (a v t : Nat) :=
  let i := plus w a t 1
  let z := f i.1
  let g := minus w v z.1 0
  let h := minus w z.1 v 0
  (decide (g.1.2=0 ∧ h.1.2=0),i.2+z.2+g.2+h.2+1)

def equalMax (w b : Nat) := 3*(w+1)+b+1

theorem equal_ok (v : Labelled w b a m f label) (h : a+m < 2^w) (u : j<m) :
    (equalAt w f a (label a) j).1 = decide (label (a+j+1)=label a) ∧
    (equalAt w f a (label a) j).2 ≤ equalMax w b := by
  have d := v _ (Nat.le_refl _) (Nat.le_add_right ..)
  have e := v (a+j+1) (by omega) (by omega)
  have g := borrow d.2.1 e.2.1
  have t := borrow e.2.1 d.2.1
  have i := plus_ok (show a<2^w by omega) (show j<2^w by omega) (Nat.le_refl 1)
  simp only [equalAt,i,e.1,g.1,t.1,g.2.2,t.2.2,equalMax,decide_eq_decide]
  exact ⟨by omega,by omega⟩

def seekLabel (w : Nat) (f : Nat → Nat × Nat) (a m : Nat) :=
  let z := f a
  let k := binaryLength w w m
  let s := seekCells w (equalAt w f a z.1) k.1 0 m
  (s.1,z.2+k.2+s.2+1)

def seekMax (w b : Nat) :=
  b+(1+w*(2*w+3))+(w+2+w*(3*w+6+equalMax w b))+1

theorem seek_label (v : Labelled w b a m f label) (h : a+m < 2^w)
    (l : 2 ≤ w) (rise : ∀ i j, i ≤ j → label i ≤ label j) :
    (seekLabel w f a m).1 = (seekBy label a m).1 ∧ (seekLabel w f a m).2 ≤ seekMax w b := by
  have d := v _ (Nat.le_refl _) (Nat.le_add_right ..)
  have k := binary_length l (show m<2^w by omega) (Nat.le_refl _)
  have s := seek_cells (fun _ u => equal_ok v h u)
    (show m<2^w by omega) (Nat.zero_le _) (Nat.le_refl _) (steps m)
  have t : steps m ≤ w := by
    by_cases z : m=0
    · simp [steps,z];omega
    exact (Nat.log2_lt z).mpr (by omega)
  have u := Nat.mul_le_mul_right (3*w+6+equalMax w b) (Nat.le_trans (seek_ok label rise a m).2.1 t)
  unfold seekBy at u ⊢
  simp only [seekLabel,d.1,k.1,s.1,seekMax]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add d.2.2 k.2)
    (Nat.le_trans s.2 (Nat.add_le_add_left u _))) _⟩

def partitionClock (w : Nat) (f : Nat → Nat × Nat) : Nat → Nat → Nat → List Run × Nat
  | 0,_,_ => ([],1)
  | k+1,a,m =>
    let t := seekLabel w f a m
    let y := minus w t.1 m 0
    if y.1.2=0 then ([⟨a,m,false⟩],t.2+y.2+1)
    else
      let z := plus w a t.1 1
      let g := minus w m t.1 1
      let p := partitionClock w f k z.1 g.1.1
      (⟨a,t.1,true⟩::p.1,t.2+y.2+z.2+g.2+p.2+1)

def partPrice (w b : Nat) := seekMax w b+3*(w+1)+1

theorem partition_clock (v : Labelled w b a m f label) (h : a+m < 2^w)
    (l : 2 ≤ w) (rise : ∀ i j, i ≤ j → label i ≤ label j) (k : Nat) :
    (partitionClock w f k a m).1 = partitionBy label k a m ∧
    (partitionClock w f k a m).2 ≤ 1+(partitionBy label k a m).length*partPrice w b := by
  induction k generalizing a m with
  | zero => simp [partitionClock,partitionBy]
  | succ k ih =>
    have t := seek_label v h l rise
    let r := (seekBy label a m).1
    have u : r ≤ m := (seek_ok label rise a m).1
    have z := borrow (show r < 2^w by omega) (show m < 2^w by omega)
    rw [partitionClock,partitionBy]
    simp only [t.1]
    by_cases e : r<m
    · have p := plus_ok (show a<2^w by omega) (show r<2^w by omega) (Nat.le_refl 1)
      obtain ⟨lt,one,eq,c⟩ := minus_ok (show m<2^w by omega) (show r<2^w by omega) (Nat.le_refl 1)
      have low : (minus w m r 1).1.1 = m-r-1 := by
        by_cases y : (minus w m r 1).1.2=0
        · rw [y,Nat.mul_zero] at eq;omega
        rw [show (minus w m r 1).1.2=1 by omega,Nat.mul_one] at eq
        omega
      have sub : Labelled w b (a+r+1) (m-r-1) f label :=
        fun i x y => v i (by omega) (by omega)
      have g := ih sub (by omega)
      have o : ¬m≤r := by omega
      unfold r at *
      simp only [e,z.1,o,p,low,c,g.1,z.2.2,↓reduceIte,List.length_cons,Nat.succ_mul]
      unfold partPrice at *;exact ⟨trivial,by omega⟩
    have o : m≤r := by omega
    unfold r at *
    simp only [e,z.1,o,z.2.2,↓reduceIte,List.length_cons,List.length_nil,partPrice]
    exact ⟨trivial,by omega⟩

end Wiring.Phase.Guards.Front.Cost

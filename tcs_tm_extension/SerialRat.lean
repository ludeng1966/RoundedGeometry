import SerialBlocks

/-! Exact normalization on a bounded binary representation. The two
fields used to construct Rat are outputs of the serial divisions.
The native normal form is used only in the proof. -/
namespace Serial
variable {w d : Nat} {x : Int}

def parts (w : Nat) (x : Int) (d : Nat) :=
  let g := euclid w (2*w+1) x.natAbs d
  let a := floorBy w x g.1
  let b := divide w g.1 w d
  ((a.1,b.1.1),g.2+a.2+b.2+1)

def partsMax (w : Nat) := euclidMax w (2*w+1)+2*quantum w+2*w+4

theorem parts_ok (a : x.natAbs<2^w) (b : d<2^w) (u : 0<d) :
    (parts w x d).1 = ((mkRat x d).num,(mkRat x d).den) ∧
      (parts w x d).2 ≤ partsMax w := by
  have g := normalized a b
  have k := Nat.lt_of_le_of_lt (Nat.gcd_le_right x.natAbs u) b
  have p := Nat.gcd_pos_of_pos_right x.natAbs u
  have f := floor_ok a k p
  have e := (costs b k).2.2.2 p
  rw [divide_ok b p k] at e
  dsimp only at e
  simp only [parts,g.1,f.1,divide_ok b p k,partsMax,Rat.num_mkRat,Rat.den_mkRat,
    Nat.gcd_comm d x.natAbs,show d≠0 by omega,↓reduceIte]
  exact ⟨trivial,by omega⟩

def fraction (w : Nat) (x : Int) (d : Nat) (a : x.natAbs<2^w) (b : d<2^w) (u : 0<d) :=
  let t := parts w x d
  have e : t.1.1 = (mkRat x d).num := congrArg Prod.fst (parts_ok a b u).1
  have f : t.1.2 = (mkRat x d).den := congrArg Prod.snd (parts_ok a b u).1
  let r : Rat := ⟨t.1.1,t.1.2,by rw [f]; exact (mkRat x d).den_nz,
    by rw [e,f]; exact (mkRat x d).reduced⟩
  (r,t.2)

theorem fraction_ok (a : x.natAbs<2^w) (b : d<2^w) (u : 0<d) :
    (fraction w x d a b u).1 = Rat.divInt x d ∧
    (fraction w x d a b u).2 ≤ partsMax w := by
  rw [Rat.divInt_ofNat]
  obtain ⟨e,q⟩ := parts_ok a b u
  exact ⟨Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e),q⟩

def rational (w : Nat) (x : Int) (d : Nat) : Option Rat × Nat :=
  if h : x.natAbs < 2^w ∧ d < 2^w ∧ 0 < d then
    let r := fraction w x d h.1 h.2.1 h.2.2
    (some r.1,r.2+3)
  else (none,3)

theorem rational_ok (a : x.natAbs<2^w) (b : d<2^w) :
    (rational w x d).1 = (if d=0 then none else some (Rat.divInt x d)) ∧
      (rational w x d).2 ≤ partsMax w+3 := by
  by_cases u : d=0
  · simp [u,rational]
  have h : 0 < d := by omega
  have e := fraction_ok a b h
  rw [rational,dite_eq_left ⟨a,b,h⟩,ite_eq_right u]
  exact ⟨congrArg some e.1,Nat.add_le_add_right e.2 _⟩

end Serial

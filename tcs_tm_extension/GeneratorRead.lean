import GameOrbit

/-! Total readers for the generator and formula encodings. A candidate
is always defined. Re-encoding and testing bitwise equality rejects
malformed words, including out-of-range indices and suffixes. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y Z : Type} {E : Env X} {G : Env Y} {u v : X → Word}
variable {i j n : Nat} {a b : CNF} {x : Chain}
namespace Generator

def rest (w : Word) := w.drop (front w+1)
def positive (w : Word) := max 1 (front w)
def mark (r : Nat) (w : Word) : Mark :=
  ⟨min (val w.tail) (r-1),w.headD false⟩

def pick (r : Nat) (w : Word) (j i : Nat) :=
  mark r (field (field w j (3*markSize r)) i (markSize r))

def formula (w : Word) : CNF where
  r := positive w
  m := positive (rest w)
  lit := pick (positive w) (rest (rest w))
  vars := by unfold positive;omega
  nonempty := by unfold positive;omega
  bound := by
    intro j _ i _
    unfold pick mark positive
    dsimp only
    omega

def chain (w : Word) : Chain :=
  let z := w.tail.tail
  let a := formula (rest z)
  ⟨a,max (precision a.r 3 a.m) (front z),Nat.le_max_left ..⟩

theorem skip (n : Nat) (w : Word) : rest (header n ++ w)=w := by
  rw [rest,front_read,← header_length n,List.drop_left]

theorem keep {n : Nat} (h : 0<n) (w : Word) : positive (header n ++ w)=n := by
  rw [positive,front_read,Nat.max_eq_right h]

theorem vars (a : CNF) : (formula (formulaCode a)).r = a.r := keep a.vars _

theorem clauses (a : CNF) : (formula (formulaCode a)).m = a.m := by
  change positive (rest (formulaCode a))=a.m
  rw [formulaCode,skip,keep a.nonempty]

theorem marks (hj : j<a.m) (hi : i<3) :
    (formula (formulaCode a)).lit j i=a.lit j i := by
  have s : rest (rest (formulaCode a))=payload a := by rw [formulaCode,skip,skip]
  change pick (positive (formulaCode a)) (rest (rest (formulaCode a))) j i=_
  rw [s,show positive (formulaCode a)=a.r from vars _,pick,payload,
    field_read (q:=clauseCode a) (fun _ _ => clauseLength ..) hj,
    clauseCode,field_read (q:=fun t => markCode a.r (a.lit j t)) (fun _ _ => markLength ..) hi]
  simp only [mark,markCode,List.tail_cons,List.headD_cons,val_digits (lit_fit hj hi)]
  rw [Nat.min_eq_left (by have := a.bound _ hj _ hi;omega)]

theorem fields_eq {q r : Nat → Word} (h : ∀ i,i<n → q i=r i) : fields n q=fields n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fields_succ,fields_succ,ih (fun i hi => h _ (by omega)),h n (by omega)]

theorem formula_write (a : CNF) : formulaCode (formula (formulaCode a))=formulaCode a := by
  let u := formula (formulaCode a)
  have r : u.r=a.r := vars _
  have m : u.m=a.m := clauses _
  change formulaCode u=_
  unfold formulaCode
  rw [r,m]
  apply congrArg (fun z => header a.r ++ (header a.m ++ z))
  rw [payload,m,payload]
  exact fields_eq (fun j hj => fields_eq (fun i hi => by rw [r,show u.lit j i=a.lit j i from marks hj hi]))

theorem chain_write (x : Chain) : chainCode (chain (chainCode x))=chainCode x := by
  have h : (chainCode x).tail.tail=header x.frac ++ formulaCode x.a := rfl
  simp only [chain,h,front_read,skip]
  have u := x.scale
  simp only [chainCode,vars,clauses,Nat.max_eq_right u,formula_write]

end Generator
end Uniform

import PhaseDAG
import SpoolPair

/-! Finite-word operations for the streaming layout compiler. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase Wiring.Phase.Slices Wiring.Phase.DAG
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat} {c : Schedule}

theorem low (p : Binary E f) (n : Num E g) :
    Calc E (fun x => digits (g x) (f x)) := by
  obtain ⟨u,q,e⟩ := p
  apply ((q.take n).append ((n.sub q.length).replicate false)).eq
  intro x
  rw [← e]
  generalize u x=t
  generalize g x=k
  induction k generalizing t with
  | zero => simp [digits]
  | succ k ih =>
    cases t with
    | nil => simpa [digits,List.replicate_succ] using ih []
    | cons b t =>
      rw [digits,val_cons,show (b.toNat+2*val t)/2=val t by cases b <;> simp <;> omega,
        show decide ((b.toNat+2*val t)%2=1)=b by cases b <;> simp <;> omega,← ih t]
      simp

theorem load (k : Num E K) (p : Binary E I) :
    Calc E (fun x => Graph.encode (K x) (.load (I x))) :=
  ((low p k).append (low (.const 0) k)).push false

theorem join (k : Num E K) (p : Binary E I) (q : Binary E J) :
    Calc E (fun x => Graph.encode (K x) (.combine (I x) (J x))) :=
  ((low p k).append (low q k)).push true

theorem write_push (k : Nat) (T : Graph.Table) (d : Graph.Node) :
    Graph.write k (T.push d) = Graph.write k T ++ Graph.encode k d := by
  unfold Graph.write
  rw [Array.size_push,fields_succ]
  have e {r t : Nat → Word} (n : Nat) (h : ∀i,i<n → r i=t i) : fields n r=fields n t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [fields_succ,fields_succ,ih (fun i l => h i (by omega)),h n (by omega)]
  congr 1
  · apply e;intro i h
    simp [Graph.payload,Array.getElem?_push,h,Nat.ne_of_lt h]
  simp [Graph.payload]

theorem write_empty (k : Nat) : Graph.write k #[] = [] := rfl

def tip (i n : Nat) := if n=0 then 0 else i+n

def pushes (k i a : Nat) : Schedule → Word
  | .zero => []
  | .bit t b =>
    let u := tip i (rounds t)
    pushes k i a t ++ Graph.encode k (.combine u u) ++
      if b then Graph.encode k (.combine a (i+rounds t+1)) else []

theorem tip_eq (T : Graph.Table) (a : Nat) (c : Schedule) :
    (Graph.powers T a c).addr = tip T.size (rounds c) := by
  cases c with
  | zero => rfl
  | bit t b => cases b <;> simp [Graph.powers,Graph.append,Graph.powers_size,tip,rounds,Nat.add_assoc]

theorem pushes_write (k : Nat) (T : Graph.Table) (a : Nat) (c : Schedule) :
    Graph.write k (Graph.powers T a c).code=Graph.write k T ++ pushes k T.size a c := by
  induction c with
  | zero => simp [pushes,Graph.powers,Graph.skip]
  | bit t b ih =>
    cases b <;> simp [Graph.powers,Graph.append,write_push,tip_eq,Graph.powers_size,pushes,ih]

theorem pushes_size (k i a : Nat) (c : Schedule) :
    (pushes k i a c).length=rounds c*(2*k+1) := by
  induction c with
  | zero => simp [pushes,rounds]
  | bit p b ih =>
    cases b <;> simp [pushes,ih,Graph.encode_size,rounds,Nat.succ_mul,Nat.add_assoc]

theorem count_le (k n : Nat) : rounds (DAG.binary k n) ≤ 2*k := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [DAG.binary,rounds]
    have := ih (n/2)
    cases decide (n%2=1) <;> simp <;> omega

end Writer
end Uniform

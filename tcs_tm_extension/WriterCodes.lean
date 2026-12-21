import WriterPowers

/-! Requests carry the current table size and offset. A reply adds a
root address. The existing engine supplies the next plan operation. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Return Uniform.Rail Uniform.Rail.Engine Wiring.Phase.Slices Input
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat}
variable {q y z z₁ z₂ w₀ : Word} {α : X → Action} {B : X → Book} {s : Book}
variable {R : List Run} {pre : Word} {j₀ i₀ a₀ e₀ d₀ t₀ : Nat} {A₀ : List Nat}
variable {r₀ : Run} {σ : Bool} {α₀ : Action}

def summary (i j a : Nat) := TM.wrap (binary i) (coord j a)
def job (i j : Nat) (q : Word) := header 0 ++ TM.wrap (coord i j) q
def keep := header 1
def singleJoin (a : Nat) := header 2 ++ TM.wrap (binary a) []
def cross (b : Bool) (t : Word) := header 3 ++ b::TM.wrap t []
def doubleJoin (a b : Nat) := header 4 ++ TM.wrap (coord a b) []
def repeatAt (j m : Nat) (t : Word) :=
  header 5 ++ TM.wrap (coord j m) (TM.wrap t [])
def discard := header 6

def select (print : Bool) (a : Action) (z : Word) :=
  if print then done z else a

theorem choose (h : Written E α) (z : Calc E u) (b : Bool) :
    Written E (fun x => select b (α x) (u x)) := by
  cases b
  · exact h
  exact .done z

theorem read_result : Calc E (fun x => summary (I x) (J x) (A x)) ↔
    Binary E I ∧ Binary E J ∧ Binary E A := by
  constructor
  · intro p
    obtain ⟨a,b⟩ := TM.split_wrap (u:=fun x => binary (I x))
      (v:=fun x => coord (J x) (A x)) p
    exact ⟨number a,coordinates.mp b⟩
  exact fun p => TM.wrap_fast p.1.write (coordinates.mpr p.2)

theorem job_fast (i : Binary E I) (j : Binary E J) (v : Calc E u) :
    Calc E (fun x => job (I x) (J x) (u x)) :=
  (Calc.const _).append (TM.wrap_fast (coordinates.mpr ⟨i,j⟩) v)

theorem single_fast (a : Binary E A) : Calc E (fun x => singleJoin (A x)) :=
  (Calc.const _).append (TM.wrap_fast a.write (Calc.nil E))

theorem cross_fast (p : Bit E b) (v : Calc E u) :
    Calc E (fun x => cross (b x) (u x)) :=
  (Calc.const _).append (p.cons (TM.wrap_fast v (Calc.nil E)))

theorem double_fast (a : Binary E A) (b : Binary E D) :
    Calc E (fun x => doubleJoin (A x) (D x)) :=
  (Calc.const _).append (TM.wrap_fast (coordinates.mpr ⟨a,b⟩) (Calc.nil E))

theorem repeat_fast (j : Binary E J) (m : Binary E M) (v : Calc E u) :
    Calc E (fun x => repeatAt (J x) (M x) (u x)) :=
  (Calc.const _).append
    (TM.wrap_fast (coordinates.mpr ⟨j,m⟩) (TM.wrap_fast v (Calc.nil E)))

theorem unpack_fast (v : Calc E u) :
    Calc E (fun x => (unpack (u x)).1) ∧ Calc E (fun x => (unpack (u x)).2) :=
  ⟨(v.drop v.front.succ).take v.front,(v.drop v.front.succ).drop v.front⟩

def afterTag (v : Word) := v.drop (front v+1)
theorem after_tag (n : Nat) (v : Word) : afterTag (header n++v)=v := by
  rw [afterTag,front_read,← header_length,List.drop_left]

def advance (print : Bool) (k i j : Nat) (a : Action) :=
  let t := front a.frame
  let r := unpack (afterTag a.frame)
  let tail := (unpack r.2).1
  if !a.call then select print (done (summary i j 0)) []
  else if t=2 then
    select print (invoke (job (i+1) (j+1) a.target) (singleJoin (i+1)))
      (Graph.encode k (.load j))
  else if t=4 then
    select print (invoke (job i j a.target) (cross (r.1.headD false) tail)) []
  else if t=5 then
    select print (invoke (job i j a.target) (repeatAt j (val r.1) tail)) []
  else select print (invoke (job i j a.target) keep) []

theorem advance_fast (σ : Bool) (k : Num E K) (i : Binary E I) (j : Binary E J)
    (a : Written E α) :
    Written E (fun x => advance σ (K x) (I x) (J x) (α x)) := by
  have t := a.frame.front
  have r := unpack_fast (a.frame.drop t.succ)
  have z := (unpack_fast r.2).1
  have n := i.add (.const 1)
  have c := job_fast i j a.target
  have l := choose (.done (read_result.mpr ⟨i,j,.const 0⟩)) (.nil _) σ
  have h := choose (.invoke (job_fast n (j.add (.const 1)) a.target)
    (single_fast n)) (load k j) σ
  have p := choose (.invoke c (cross_fast (r.1.head false) z)) (.nil _) σ
  have u := choose (.invoke c (repeat_fast j r.1.val z)) (.nil _) σ
  have d := choose (.invoke c (.const keep)) (.nil _) σ
  apply (Written.choose a.call.not l (Written.choose (t.binary.same (.const 2)) h
    (Written.choose (t.binary.same (.const 4)) p (Written.choose (t.binary.same (.const 5)) u d)))).eq
  intro x
  simp only [advance,afterTag,decide_eq_true_eq]

end Writer
end Uniform

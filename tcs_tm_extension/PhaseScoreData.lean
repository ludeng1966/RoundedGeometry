import PhaseCollar

/-! Bounded partial sums provide the input to the outer search.
Probe indices on the unused flank can be one slice beyond the clip. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def natSum {X : Type} (w : Nat) (f : X → Nat × Nat) : List X → Nat × Nat
  | [] => (0,1)
  | x::xs =>
    let a := f x
    let b := natSum w f xs
    let h := plus w a.1 b.1 0
    (h.1,a.2+b.2+h.2+1)

theorem nat_sum {X : Type} {T : List X} {d : Nat} {f : X → Nat × Nat} {g : X → Nat}
    (a : ∀ x ∈ T, (f x).1 = g x ∧ (f x).2 ≤ d)
    (u : Input.sum T g < 2^w) :
    (natSum w f T).1 = Input.sum T g ∧
      (natSum w f T).2 ≤ 1+T.length*(d+w+2) := by
  induction T with
  | nil => simp [natSum,Input.sum]
  | cons t ts ih =>
    change g t+Input.sum ts g < 2^w at u
    have p := ih (fun y m => a _ (List.mem_cons_of_mem _ m)) (by omega)
    have e := a t (by simp)
    have z := plus_ok (show (f t).1<2^w by omega)
      (show (natSum w f ts).1<2^w by omega) (Nat.zero_le 1)
    simp only [natSum,z,Nat.add_zero,List.length_cons,Nat.succ_mul ts.length]
    exact ⟨by rw [e.1,p.1];rfl,by omega⟩

def deltaCells (w : Nat) (g : Input) (j : Nat) (c : Rule) :=
  let a := colorCells w g c 0
  let b := colorCells w g c j
  let z := add w a.1 (-b.1)
  (z.1.toNat,a.2+b.2+z.2+1)

def deltaMax (n w : Nat) := 2*colorMax n w+2*w+4

theorem delta_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (u : j ≤ H I) (c : Rule) (m : c ∈ (extract I).rules) :
    let g := extract I
    (deltaCells w g j c).1 = g.change j c ∧ (deltaCells w g j c).2 ≤ deltaMax s.length w := by
  have x := color_cells h ok l m (j:=0) (Nat.zero_le _)
  have y := color_cells h ok l m (j:=j) (Nat.le_trans u (Nat.le_max_right ..))
  have v (i) : ((extract I).color c i).natAbs ≤ 7*(s.length+4) :=
    tag_width (read_charge h 0) (rule_ok ok m) _
  have g := small w
  have := v 0; have := v j
  unfold Room at l
  have t := add_ok (x:=(extract I).color c 0) (y:=-((extract I).color c j)) (w:=w)
    (by omega) (by rw [Int.natAbs_neg]; omega)
  simp only [deltaCells,x.1,y.1,t.1,deltaMax]
  exact ⟨rfl,by omega⟩

theorem home_in (ok : I.Legal) (b : Bool) (t : Fin 3) :
    (box I t).a ≤ home I b t ∧ home I b t ≤ (box I t).b :=
  sample_in ok (σ:=false) (b:=b) (by simp [samples]) t

theorem mark_bound (ok : I.Legal) (m : j ∈ (extract I).marks) : j ≤ H I+1 := by
  have u (b : Bool) (v : j ∈ flanks I (pin I b 0)) : j ≤ H I+1 := by
    have t := home_in ok b 0
    simp only [home,flanks,List.mem_cons,List.not_mem_nil,or_false] at v t
    have e : start I 0 = (box I 0).a := rfl
    rw [e] at v
    unfold H
    rcases v with rfl|rfl <;> repeat' first | omega | split
  simp only [extract,List.mem_cons,List.mem_append] at m
  rcases m with (rfl|rfl|v)|v
  · omega
  · omega
  · exact u false v
  exact u true v

def markCells (w j m : Nat) :=
  let z := minus w j m 0
  let t := minus w m j 0
  (if z.1.2≠0 then 0 else if t.1.2=0 then 1 else 2,z.2+t.2+2)

theorem mark_cells {m : Nat} (a : j < 2^w) (b : m < 2^w) :
    (markCells w j m).1 = Input.pin j m ∧ (markCells w j m).2 ≤ 2*w+4 := by
  have z := borrow a b
  have t := borrow b a
  simp only [markCells,Input.pin,z.2.2,t.2.2]
  constructor
  · repeat' first | omega | split
  omega

end Wiring.Phase.Guards.Front.Cost

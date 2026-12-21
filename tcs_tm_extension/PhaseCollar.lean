import PhaseBandCells

/-! Seven-point collar labels on bounded registers. The accumulator
is bounded for every prefix, even where signs differ. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def signedSum {X : Type} (w : Nat) (f : X → Int × Nat) : List X → Int × Nat
  | [] => (0,1)
  | x::xs =>
    let a := f x
    let b := signedSum w f xs
    let h := add w a.1 b.1
    (h.1,a.2+b.2+h.2+1)

theorem signed_sum {X : Type} {T : List X} {b d : Nat}
    {f : X → Int × Nat} {g : X → Int}
    (a : ∀ x ∈ T, (f x).1 = g x ∧ (f x).1.natAbs ≤ b ∧ (f x).2 ≤ d)
    (u : T.length*b < 2^w) :
    (signedSum w f T).1 = (T.map g).sum ∧
      (signedSum w f T).1.natAbs ≤ T.length*b ∧
      (signedSum w f T).2 ≤ 1+T.length*(d+2*w+4) := by
  induction T with
  | nil => simp [signedSum]
  | cons t ts ih =>
    rw [List.length_cons,Nat.succ_mul] at u
    have p := ih (fun y m => a _ (List.mem_cons_of_mem _ m)) (by omega)
    have e := a t (by simp)
    have z := add_ok (x:=(f t).1) (y:=(signedSum w f ts).1) (w:=w) (by omega) (by omega)
    simp only [signedSum,z.1,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ts.length]
    exact ⟨by rw [e.1,p.1],by omega,by omega⟩

def offsets : List Int := [3,2,1,0,-1,-2,-3]

def tagCells (w : Nat) (F : Rank.Format) (A : Axis) (r : Int) :=
  signedSum w (shadeCells w F A r) offsets

def tagMax (w : Nat) := 1+7*(shadeMax w+2*w+4)

theorem tag_cells (p : formatCharge F ≤ n) (l : Room n w) (m : LegalRule F c)
    (a : r.natAbs ≤ Rank.K F+1) :
    (tagCells w F c.axis r).1 = tag F c.axis r ∧
    (tagCells w F c.axis r).2 ≤ tagMax w := by
  have t : ∀ x ∈ offsets, x.natAbs ≤ 3 := by
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false]
    intro i b
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have u : offsets.length*(n+4) < 2^w := by
    have := small w; unfold Room at l
    rw [show offsets.length=7 by rfl];omega
  obtain ⟨e,_,b⟩ := signed_sum (fun x i => shade_cells p l m a (t x i)) u
  refine ⟨e.trans ?_,b⟩
  simp only [offsets,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,tag,Int.add_zero,
    show r+(-1)=r-1 by omega,show r+(-2)=r-2 by omega,show r+(-3)=r-3 by omega]
  omega

def colorCells (w : Nat) (g : Input) (c : Rule) (j : Nat) :=
  let x := rankCells w g c j
  let s := tagCells w g.fmt c.axis x.1
  (s.1,x.2+s.2+1)

def colorMax (n w : Nat) := oneRank n w+tagMax w+1

theorem color_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (m : c ∈ (extract I).rules) (u : j ≤ lengthY I) :
    let g := extract I
    (colorCells w g c j).1 = g.color c j ∧
      (colorCells w g c j).2 ≤ colorMax s.length w := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have z := rule_ok ok m
  have t := one_rank h ok l.large ⟨c,m⟩ u
  have i : (tagCells w (extract I).fmt c.axis ((extract I).pos c j)).1 = (extract I).color c j ∧
      (tagCells w (extract I).fmt c.axis ((extract I).pos c j)).2 ≤ tagMax w :=
    tag_cells p l z (locate_width p z ((extract I).Y j)).2.2.1
  simp only [colorCells,t.1,i.1,colorMax]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add t.2 i.2) _⟩

end Wiring.Phase.Guards.Front.Cost

import EndValues
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

/-- A monotone integer initial segment with witnesses on both sides
has a last element. No grid enumeration is used. -/
private theorem last_int {a b : Int} {P : Int → Prop}
    (closed : ∀ {x y : Int}, P y → x ≤ y → P x) (l : P a) (h : ¬ P b) :
    ∃ m : Int, ∀ x, P x ↔ x ≤ m := by
  have lt : a < b := by
    by_cases v : b ≤ a
    · exact False.elim (h (closed l v))
    omega
  by_cases split : P (a+1)
  · exact last_int closed split h
  refine ⟨a,fun x => ⟨fun t => ?_,closed l⟩⟩
  by_cases u : a+1 ≤ x
  · exact False.elim (split (closed t u))
  omega
termination_by (b-a).toNat
decreasing_by omega

private theorem first_int {P : Int → Prop}
    (closed : ∀ {x y : Int}, P x → x ≤ y → P y) (l : ¬ P a) (h : P b) :
    ∃ m : Int, ∀ x, P x ↔ m ≤ x := by
  obtain ⟨r,t⟩ := last_int (P:=fun x => ¬ P x) (fun n s v => n (closed v s)) l (fun n => n h)
  exact ⟨r+1,fun x => by have := t x; by_cases p : P x <;> simp [p] at * <;> omega⟩

structure Ends (f : Formula) (k : Int) where
  L : Layout f
  col : ∀ j, L.col j = column f k j
  far : L.farL = farL f
  farTest : ∀ x, farRight f k x ↔ x ≤ L.farR
  nearTest : ∀ x, nearRight f k x ↔ x ≤ L.nearR
  leftTest : ∀ x, backLeft f k x ↔ L.retL ≤ x
  rightTest : ∀ x, backRight f k x ↔ x ≤ L.retR

theorem find_ends (a : Anchor f k) : Nonempty (Ends f k) := by
  obtain ⟨fa,fb⟩ := far_ends a
  obtain ⟨na,nb⟩ := near_ends a
  obtain ⟨ra,rb,rc,rd⟩ := return_ends a
  obtain ⟨y,fy⟩ := last_int (P:=farRight f k) (fun h => upper_mono h) fa fb
  obtain ⟨z,nz⟩ := last_int (P:=nearRight f k) (fun h => upper_mono h) na nb
  obtain ⟨u,lu⟩ := first_int (P:=backLeft f k) (fun h => lower_mono h) ra rb
  obtain ⟨v,rv⟩ := last_int (P:=backRight f k) (fun h => upper_mono h) rc rd
  rw [fy] at fa fb
  rw [nz] at na nb
  rw [lu] at ra rb
  rw [rv] at rc rd
  have := tick_size f
  have := right_limits f
  refine ⟨⟨⟨column f k,farL f,y,z,u,v,fun _ _ e d => col_apart a a e d,fa,?_,?_,by omega,by omega⟩,
    fun _ => rfl,rfl,fy,nz,lu,rv⟩⟩
  · have := col_bounds a (j:=f.n) (by omega)
    unfold column farEnd at *; omega
  have := col_bounds a (j:=0) (by omega)
  unfold beforeNear at na
  unfold column
  rw [show exponent 0 = 4 by rfl]; omega

noncomputable def ends (a : Anchor f k) : Ends f k := Classical.choice (find_ends a)
noncomputable def layout (f : Formula) (k : Int) : Layout f := by
  classical
  exact if a : Anchor f k then (ends a).L else (ends (first_anchor f).2.1).L

theorem layout_eq (a : Anchor f k) : layout f k = (ends a).L := by simp [layout,a]
theorem col_eq (a : Anchor f k) (j : Nat) : (layout f k).col j = column f k j := by
  rw [layout_eq a,(ends a).col]

def holes (f : Formula) (k : Int) (b : Bridge) (x : Int) :=
  ∃ t ∈ rowTests f b, Hit f k x (mark f t)

noncomputable def geom (f : Formula) : Geometry f where
  lay := layout f
  holes := holes f
  fixed := by
    intro j k l _ ak al h
    rw [col_eq ak,col_eq al,column,column,colM,colM,h]
  apart := by
    intro i j k l lt hj ak al
    rw [col_eq ak,col_eq al]
    exact col_apart ak al lt hj

theorem geom_col (a : Anchor f k) (j : Nat) : ((geom f).lay k).col j = column f k j := col_eq a _

theorem x_bounds (a : Anchor f k) :
    ((geom f).lay k).farL = farL f ∧ ((geom f).lay k).retR < xHi f := by
  change (layout f k).farL = _ ∧ (layout f k).retR < _
  rw [layout_eq a,(ends a).far]
  have u := (return_ends a).2.2.2
  rw [(ends a).rightTest] at u
  have := right_limits f; omega

end Wiring.Frame

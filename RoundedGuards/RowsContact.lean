import RowsPaths
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

inductive Code where
  | bus (top : Bool)
  | node (j h : Nat)
  | island (j c i h : Nat)
  deriving DecidableEq, Repr

def terminal (f : Spec) (t : Bool) : Code := .bus (t && !wins f)
def tag (f : Spec) (j h : Nat) : Code :=
  if 1 ≤ f.b ∧ h=0 then .bus false
  else if 2 ≤ f.b ∧ h=failures f j then terminal f true
  else .node j h
def vertex (f : Spec) (j v : Nat) := tag f j (loss f j v)
def atSide (c : Nat) (s : Bool) := if side c = s then c else c+1
def strip (f : Spec) (j c i h : Nat) :=
  if h=0 then vertex f j (atSide c false)
  else if h=(holes f j c i).length then vertex f j (atSide c true)
  else Code.island j c i h

inductive Paint (f : Spec) (p : Site) : Code → Prop where
  | line {j c i : Nat} : Line f j c i p → Paint f p (strip f j c i (before (holes f j c i) p.x))
  | rail {j v : Nat} : Rail f j v p → Paint f p (vertex f j v)
  | tower {t : Bool} : Tower f t p → Paint f p (terminal f t)

theorem painted (h : On f p) : ∃ col, Paint f p col := by
  rcases h with ⟨_,_,_,h⟩|⟨_,_,h⟩|⟨_,h⟩
  · exact ⟨_,.line h⟩
  · exact ⟨_,.rail h⟩
  exact ⟨_,.tower h⟩

theorem end_tag (a : j < N f) (e : enabled f t) :
    vertex f j (endV f t) = terminal f t := by
  cases t
  · simp [vertex,endV,loss,tag,terminal,show 1 ≤ f.b from e]
  have eb : 2 ≤ f.b := e
  by_cases h : failures f j = 0
  · have win : wins f = true := wins_iff.mpr ⟨_,a,h⟩
    simp [vertex,endV,tag,← show failures f j = loss f j f.m from rfl,h,terminal,win,
      show 1 ≤ f.b by omega]
  simp [vertex,endV,tag,← show failures f j = loss f j f.m from rfl,h,eb]

theorem side_at (c : Nat) (s : Bool) :
    (atSide c s = c ∨ atSide c s = c+1) ∧ side (atSide c s) = s := by
  have := side_ne c
  unfold atSide; split
  · exact ⟨.inl rfl,by assumption⟩
  rename_i e
  exact ⟨.inr rfl,by cases s <;> cases h₁ : side c <;> cases h₂ : side (c+1) <;> simp_all⟩

theorem at_unique (e : v=c ∨ v=c+1) : atSide c (side v) = v := by
  have := side_ne c; rcases e with rfl|rfl <;> simp [atSide,this]

theorem cap_same (a : Anch f k) (b : Anch f z) (u : Cap f k s x) (v : Cap f z t y)
    (h : Next x y) : s=t := by
  have l := cap_bound a u; have r := cap_bound b v
  have := core_bounds f; unfold Next at h
  cases s <;> cases t <;> simp at l r ⊢ <;> omega

theorem edge_eq (a : j < N f) (b : c < f.m) (d : i < f.d)
    (e : v=c ∨ v=c+1) (ak : Anch f k) (g : Cap f k (side v) y) (n : Next x y) :
    strip f j c i (before (holes f j c i) x) = vertex f j v := by
  have u := cap_bound ak g
  unfold Next at n
  cases t : side v
  · simp [t] at u
    have h := before_low (x:=x) (L:=holes f j c i)
      (fun z hz => by have := hole_bound a b d hz; omega)
    rw [strip,h,ite_eq_left rfl,← t,at_unique e]
  simp [t] at u
  have h := before_high (x:=x) (L:=holes f j c i)
    (fun z hz => by have := hole_bound a b d hz; omega)
  rw [strip,h]
  split
  · rename_i l
    have ok := (no_break (f:=f) (j:=j) (c:=c)).mpr
      ⟨_,d,List.length_eq_zero_iff.mp l⟩
    have eq : vertex f j (c+1) = vertex f j c := by simp [vertex,loss,ok]
    rcases (side_at c false).1 with m|m <;> rw [m] <;>
      rcases e with rfl|rfl <;> simp only [eq]
  rw [ite_eq_left rfl,← t,at_unique e]

theorem same_slice (u : p.k = liveK j) (v : q.k = liveK l) (h : Touch p q) : j=l := by
  have := h.1; unfold Next liveK at *; omega

theorem row_adj (a : c < f.m) (b : i < f.d) (d : Rod f v r)
    (h : Next (lane f c i) r) : v=c ∨ v=c+1 := by
  have := lane_bounds a b; rw [rod_iff] at d; unfold Next at h
  by_cases l : v < c
  · have := base_step f l; omega
  by_cases u : c+1 < v
  · have := base_step f u; rw [base_succ] at this; omega
  omega

theorem rod_adj (a : Rod f v x) (b : Rod f w y) (h : Next x y)
    (e : side v = side w) : v=w := by
  rw [rod_iff] at a b; unfold Next at h
  by_cases l : v+1 < w
  · have := base_step f l; rw [base_succ] at this; omega
  by_cases u : w+1 < v
  · have := base_step f u; rw [base_succ] at this; omega
  unfold side at e; simp at e; omega

theorem line_line (u : Line f j c i p) (v : Line f l w v' q) (h : Touch p q) :
    strip f j c i (before (holes f j c i) p.x) =
    strip f l w v' (before (holes f l w v') q.x) := by
  obtain ⟨_,b,d,k,r,_,g⟩ := u
  obtain ⟨_,b',d',k',r',_,g'⟩ := v
  have eq := same_slice k k' h; subst l
  have := h.2.2; unfold Next at this
  have a := lane_bounds b d; have a' := lane_bounds b' d'
  have e : c=w := by
    by_cases l : c<w
    · have := base_step f l; omega
    by_cases u : w<c
    · have := base_step f u; omega
    omega
  subst w
  have e : i=v' := by unfold lane at r r'; omega
  subst v'
  rw [before_near h.2.1 g g']

theorem rail_anch (h : Rail f j v p) : Anch f p.k := h.2.1.symm ▸ anch h.1

theorem line_rail (u : Line f j c i p) (v' : Rail f l v q) (h : Touch p q) :
    strip f j c i (before (holes f j c i) p.x) = vertex f l v := by
  obtain ⟨a,b,d,k,r,_⟩ := u
  have eq := same_slice k v'.2.1 h; subst l
  have n := h.2.2; unfold Next at n
  exact edge_eq a b d (row_adj b d v'.2.2.1 (by unfold Next; omega))
    (rail_anch v') v'.2.2.2 h.2.1

theorem rail_rail (u : Rail f j v p) (w' : Rail f l w q) (h : Touch p q) :
    vertex f j v = vertex f l w := by
  have eq := same_slice u.2.1 w'.2.1 h; subst l
  have n := h.2.2; unfold Next at n
  have e := cap_same (rail_anch u) (rail_anch w') u.2.2.2 w'.2.2.2 h.2.1
  rw [rod_adj u.2.2.1 w'.2.2.1 (by unfold Next; omega) e]

theorem near_end (v' : Tower f t q) (h : Touch p q) (k : p.k = liveK j)
    (l : 0 ≤ p.z+j) (u : p.z+j ≤ J f) : Next (p.z+j) (endR f t) := by
  have n := h.1; rw [k] at n
  have r := flank n v'.2.2.2.2
  have := h.2.2; unfold Next at *
  cases t <;> simp [endR] at r ⊢ <;> omega

theorem line_tower (u : Line f j c i p) (v' : Tower f t q) (h : Touch p q) :
    strip f j c i (before (holes f j c i) p.x) = terminal f t := by
  obtain ⟨a,b,d,k,r,_⟩ := u
  have g := lane_bounds b d
  have z := near_end v' h k (by omega) (by omega)
  rw [r] at z
  exact (edge_eq a b d (row_adj b d (rod_end f t) z)
    v'.2.1 v'.2.2.1 h.2.1).trans (end_tag a v'.1)

theorem rail_tower (u : Rail f j v p) (v' : Tower f t q) (h : Touch p q) :
    vertex f j v = terminal f t := by
  have g := rod_iff.mp u.2.2.1
  have z := near_end v' h u.2.1 g.2.1 g.2.2.1
  have e := cap_same (rail_anch u) v'.2.1 u.2.2.2 v'.2.2.1 h.2.1
  rw [rod_adj u.2.2.1 (rod_end f t) z e,end_tag u.1 v'.1]

theorem tower_tower (u : Tower f s p) (v' : Tower f t q) (h : Touch p q) : s=t := by
  have e := cap_same u.2.1 v'.2.1 u.2.2.1 v'.2.2.1 h.2.1
  have r := u.2.2.2.2; have r' := v'.2.2.2.2
  have z := h.2.2; have k := h.1
  have m := stride_pos f
  have pos : f.m = 1 ∨ 2 ≤ J f := by
    by_cases b : 1 < f.m
    · have l := base_step f b
      rw [base_last,show (1:Nat) = 0+1 from rfl,base_succ,base_zero] at l
      omega
    have := f.blocks; omega
  unfold Next at z k
  cases s <;> cases t <;> simp [foot,endSide,endV,side] at e r r' ⊢ <;> omega

theorem contact {u v : Code} (h : Touch p q) (l : Paint f p u) (r : Paint f q v) : u=v := by
  cases l with
  | line a =>
    cases r with
    | line b => exact line_line a b h
    | rail b => exact line_rail a b h
    | tower b => exact line_tower a b h
  | rail a =>
    cases r with
    | line b => exact (line_rail b a h.flip).symm
    | rail b => exact rail_rail a b h
    | tower b => exact rail_tower a b h
  | tower a =>
    cases r with
    | line b => exact (line_tower b a h.flip).symm
    | rail b => exact (rail_tower b a h.flip).symm
    | tower b => rw [tower_tower a b h]

theorem same_code {u v : Code} (h : Path f p q) (l : Paint f p u) (r : Paint f q v) :
    u=v :=
  h.paint (Paint f) (fun _ => painted)
    (fun x _ => ⟨Touch.self x,.inl ⟨rfl,rfl⟩⟩)
    (fun _ _ _ _ e _ _ => contact e.1) _ _ l r

end Wiring.Rows

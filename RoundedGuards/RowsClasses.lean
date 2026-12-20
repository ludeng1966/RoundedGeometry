import RowsContact
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

def Valid (f : Spec) : Code → Prop
  | .bus t => enabled f t ∧ (t = true → wins f = false)
  | .node j h => j < N f ∧ h ≤ failures f j ∧
    ¬(1 ≤ f.b ∧ h=0) ∧ ¬(2 ≤ f.b ∧ h=failures f j)
  | .island j c i h => j < N f ∧ c < f.m ∧ i < f.d ∧ 0 < h ∧ h < (holes f j c i).length

def Center (f : Spec) (p : Site) : Code → Prop
  | .bus t => p = probe f t
  | .node j h => ∃ v, v ≤ f.m ∧ loss f j v = h ∧ p = dot f j v
  | .island j c i h => Line f j c i p ∧ before (holes f j c i) p.x = h

def Leads (f : Spec) (p : Site) (u : Code) :=
  Valid f u ∧ ∃ q, Center f q u ∧ Path f p q

theorem Leads.pre {u : Code} (h : Path f p q) (t : Leads f q u) : Leads f p u := by
  obtain ⟨e,y,m,k⟩ := t
  exact ⟨e,y,m,h.join k⟩

theorem probe_yes (b : 2 ≤ f.b) (h : wins f = true) :
    Path f (probe f true) (probe f false) := by
  obtain ⟨j,a,e⟩ := wins_iff.mp h
  have l := end_path a (t:=false) (show 1 ≤ f.b by omega)
  have r := end_path a (t:=true) b
  exact (r.rev.join (transports a (Nat.le_refl _) (Nat.zero_le _) e)).join l

theorem end_leads (e : enabled f t) : Leads f (probe f t) (terminal f t) := by
  have m : Path f (probe f t) (probe f t) := .point (.inr (.inr ⟨_,probe_on e⟩))
  cases t with
  | false => exact ⟨⟨e,by simp⟩,_,rfl,m⟩
  | true =>
    cases h : wins f
    · simp only [terminal,h,Bool.not_false,Bool.and_true]
      exact ⟨⟨e,fun _ => h⟩,_,rfl,m⟩
    simp only [terminal,h,Bool.not_true,Bool.and_false]
    have b : 2 ≤ f.b := e
    exact ⟨⟨show 1 ≤ f.b by omega,by simp⟩,_,rfl,probe_yes b h⟩

theorem vertex_leads (a : j < N f) (b : v ≤ f.m) :
    Leads f (dot f j v) (vertex f j v) := by
  unfold vertex tag
  split
  · rename_i g
    have e : enabled f false := g.1
    exact (end_leads e).pre ((transports a b (Nat.zero_le _) g.2).join (end_path a e))
  rename_i l
  split
  · rename_i g
    have e : enabled f true := g.1
    exact (end_leads e).pre ((transports a b (Nat.le_refl _) g.2).join (end_path a e))
  rename_i r
  exact ⟨⟨a,loss_mono _ _ b,l,r⟩,_,⟨_,b,rfl,rfl⟩,.point (.inr (.inl ⟨_,_,dot_rail a b⟩))⟩

theorem line_side (u : Line f j c i p) (s : Bool)
    (h : before (holes f j c i) p.x = if s then (holes f j c i).length else 0) :
    Leads f p (vertex f j (atSide c s)) := by
  have b := u.2.1; have d := u.2.2.1
  obtain ⟨m,t⟩ := side_at c s
  have w := joint_ok u.1 b d m
  have e : before (holes f j c i) p.x =
      before (holes f j c i) (joint f j c i (atSide c s)).x := by
    rw [h]; simp only [joint,t]
    have a := core_bounds f
    cases s
    · exact (before_low (fun z hz => by have := hole_bound u.1 b d hz; omega)).symm
    exact (before_high (fun z hz => by have := hole_bound u.1 b d hz; omega)).symm
  have g : atSide c s ≤ f.m := by omega
  exact (vertex_leads u.1 g).pre ((segment_path u w.1 e).join (rail_path w.2 (dot_rail u.1 g)))

theorem leads {u : Code} (h : Paint f p u) : Leads f p u := by
  cases h with
  | tower g => exact (end_leads g.1).pre (tower_path g)
  | rail g =>
    have b := g.2.2.1.1
    exact (vertex_leads g.1 b).pre (rail_path g (dot_rail g.1 b))
  | @line j c i g =>
    rw [strip]
    split
    · exact line_side g false (by simpa)
    rename_i lo
    split
    · exact line_side g true (by simpa)
    rename_i hi
    have := before_le (holes f j c i) p.x
    exact ⟨⟨g.1,g.2.1,g.2.2.1,by omega,by omega⟩,p,⟨g,rfl⟩,.point (.inl ⟨_,_,_,g⟩)⟩

theorem represented {u : Code} (h : Valid f u) : ∃ p, On f p ∧ Paint f p u := by
  cases u with
  | bus t =>
    obtain ⟨e,w⟩ := h
    have g := probe_on e
    have eq : terminal f t = .bus t := by
      cases t
      · rfl
      simp [terminal,w rfl]
    exact ⟨_,.inr (.inr ⟨_,g⟩),eq ▸ (Paint.tower g)⟩
  | node j n =>
    obtain ⟨a,b,l,r⟩ := h
    obtain ⟨v,hv,g⟩ := loss_surj f j b
    have ok := dot_rail a hv
    have eq : vertex f j v = .node j n := by
      rw [vertex,g,tag,ite_eq_right l,ite_eq_right r]
    exact ⟨_,.inr (.inl ⟨_,_,ok⟩),eq ▸ (Paint.rail ok)⟩
  | island j c i n =>
    obtain ⟨a,b,d,l,r⟩ := h
    obtain ⟨p,g,m⟩ := segment_exists a b d (Nat.le_of_lt r)
    have eq : strip f j c i (before (holes f j c i) p.x) = .island j c i n := by
      rw [m,strip,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨_,.inl ⟨_,_,_,g⟩,eq ▸ (Paint.line g)⟩

theorem connected {u : Code} (l : Paint f p u) (r : Paint f q u) : Path f p q := by
  obtain ⟨h,x,b,g⟩ := leads l
  obtain ⟨_,y,c,k⟩ := leads r
  suffices mid : Path f x y from (g.join mid).join k.rev
  cases u with
  | bus t =>
    change x = probe f t at b; change y = probe f t at c
    rw [b,c]; exact .point (.inr (.inr ⟨_,probe_on h.1⟩))
  | node j n =>
    obtain ⟨v,a,e,rfl⟩ := b
    obtain ⟨w,d,t,rfl⟩ := c
    exact transports h.1 a d (e.trans t.symm)
  | island j v i n => exact segment_path b.1 c.1 (b.2.trans c.2.symm)

theorem faithful (f : Spec) : Faithful f (words f) := by
  unfold Faithful; rw [words_exact]
  intro p q a b h
  obtain ⟨u,l⟩ := painted a; obtain ⟨v,r⟩ := painted b
  have := contact h l r; subst v; exact connected l r

theorem probe_iff (b : 2 ≤ f.b) :
    Path f (probe f false) (probe f true) ↔ wins f = true := by
  refine ⟨fun h => ?_,fun w => (probe_yes b w).rev⟩
  have e := same_code h (.tower (probe_on (t:=false) (show 1 ≤ f.b by omega)))
    (.tower (probe_on (t:=true) b))
  simpa [terminal] using e.symm

theorem transport (f : Spec) (L : List Code) (n : L.Nodup) (m : ∀ u, u ∈ L ↔ Valid f u) :
    Count (On f) (Path f) L.length := by
  classical
  let rep (u : Code) := if h : Valid f u then Classical.choose (represented h) else probe f false
  have ok (u : Code) (h : Valid f u) : On f (rep u) ∧ Paint f (rep u) u := by
    simp only [rep,dite_eq_left h]
    exact Classical.choose_spec (represented h)
  refine ⟨L.map rep,⟨?_,?_,?_⟩,by simp⟩
  · intro p hp
    obtain ⟨u,t,rfl⟩ := List.mem_map.mp hp
    exact (ok u ((m u).mp t)).1
  · intro p hp
    obtain ⟨u,h⟩ := painted hp
    have t := (leads h).1
    exact ⟨_,List.mem_map.mpr ⟨_,(m u).mpr t,rfl⟩,connected h (ok u t).2⟩
  apply List.pairwise_map.mpr
  exact n.imp_of_mem (fun {u v} a b ne h => ne (same_code h
    (ok u ((m u).mp a)).2 (ok v ((m v).mp b)).2))

end Wiring.Rows

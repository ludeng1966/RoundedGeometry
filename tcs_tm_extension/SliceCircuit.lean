import SliceMeasure

/-! Two probes are public in every span. A row port is public only on
the first or last slice. A probe with no host in a span is isolated
there, and its label is identified at the next join. -/
namespace Wiring.Phase.Slices
open Wiring.Summary
variable {R A B D : Type} {i j k : Nat}

abbrev Label (A R : Type) := Bool ⊕ (A × R)
abbrev Node (R : Type) := Label Nat R
abbrev Port (R : Type) := Label Bool R
abbrev Hub (R : Type) := Label (Fin 3) R

def labels (L : List A) (rows : List R) : List (Label A R) :=
  .inl false :: .inl true :: L.flatMap fun t => rows.map fun r => .inr (t,r)

theorem labels_full {L : List A} {rows : List R} (all : Full L) (h : Full rows) :
    Full (labels L rows) := by
  rintro (b|⟨t,r⟩)
  · cases b <;> simp [labels]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨t,all t,List.mem_map.mpr ⟨r,h r,rfl⟩⟩))

def ports (rows : List R) : List (Port R) := labels [false,true] rows
def hubs (rows : List R) : List (Hub R) := labels [0,1,2] rows

theorem ports_full {rows : List R} (h : Full rows) : Full (ports rows) :=
  labels_full (by intro b; cases b <;> simp) h
theorem hubs_full {rows : List R} (h : Full rows) : Full (hubs rows) :=
  labels_full (by intro t; simp; omega) h

theorem ports_size (rows : List R) : (ports rows).length = 2*rows.length+2 := by
  simp [ports,labels]; omega
theorem hubs_size (rows : List R) : (hubs rows).length = 3*rows.length+2 := by
  simp [hubs,labels]; omega

def move (f : A → B) : Label A R → Label B R
  | .inl b => .inl b
  | .inr (t,r) => .inr (f t,r)

theorem move_inj {f : A → B} (h : ∀ u v, f u=f v → u=v) (u v : Label A R) :
    move f u = move f v → u=v := by
  rcases u with p|⟨t,r⟩ <;> rcases v with q|⟨s,a⟩ <;> simp [move]
  exact fun e m => ⟨h _ _ e,m⟩

def side (x y : A) (b : Bool) := if b then y else x
def spot (i j k : Nat) (t : Fin 3) := if t=0 then i else if t=1 then j else k

def place (i j : Nat) : Port R → Node R := move (side i j)
def locate (i j k : Nat) : Hub R → Node R := move (spot i j k)
def liftPort (s t : Fin 3) : Port R → Hub R := move (side s t)

theorem place_inj (h : i < j) (u v : Port R) : place i j u = place i j v → u=v := by
  apply move_inj
  intro a b
  cases a <;> cases b <;> simp [side] <;> omega

theorem locate_inj (h : i < j) (t : j < k) (u v : Hub R) :
    locate i j k u = locate i j k v → u=v := by
  apply move_inj
  intro a b
  unfold spot
  repeat' first | omega | split

theorem lift_eq (i j k : Nat) (s t : Fin 3) (u : Port R) :
    locate i j k (liftPort s t u) = place (spot i j k s) (spot i j k t) u := by
  rcases u with x|⟨p,r⟩
  · rfl
  cases p <;> rfl

structure Net (R : Type) where
  live : Node R → Prop
  edge : Node R → Node R → Prop
  loop : ∀ x, live x → edge x x
  step : ∀ a b r s, edge (.inr (a,r)) (.inr (b,s)) → a ≤ b+1 ∧ b ≤ a+1

namespace Net
variable (G : Net R) {x y : Node R}

def graph (G : Net R) : Summary.Graph (Node R) where
  atSlice x := match x with | .inl _ => none | .inr (a,_) => some a
  edge := G.edge
  localStep := by
    rintro (b|⟨t,r⟩) (c|⟨s,q⟩) k l <;> simp
    rintro rfl rfl e
    have := G.step _ _ _ _ e
    omega

def span (i j : Nat) (x : Node R) := G.live x ∧ G.graph.span i j x
def pub (i j : Nat) (x : Node R) := G.live x ∧ G.graph.ports i j x

theorem sub (h : i ≤ j) (b : G.pub i j x) : G.span i j x := by
  refine ⟨b.1,?_⟩
  have := b.2
  unfold Summary.Graph.ports at this; unfold Summary.Graph.span
  cases e : G.graph.atSlice x <;> simp [e] at * <;> omega

theorem cut (a : i ≤ j) (b : j ≤ k) :
    Summary.Cut G.edge (G.span i j) (G.span j k) (G.pub i j) (G.pub j k) := by
  have h := G.graph.join_cut (Int.ofNat_le.mpr a) (Int.ofNat_le.mpr b)
  refine ⟨fun _ => G.sub a,fun _ => G.sub b,?_,?_⟩
  · intro x v w
    have g := h.shared x v.2 w.2
    exact ⟨⟨v.1,g.1⟩,w.1,g.2⟩
  intro x y p q e
  have m {u} (s : either (G.span i j) (G.span j k) u) :
      G.live u ∧ either (G.graph.span i j) (G.graph.span j k) u :=
    s.elim (fun v => ⟨v.1,.inl v.2⟩) (fun v => ⟨v.1,.inr v.2⟩)
  rcases h.localEdge x y (m p).2 (m q).2 e with v|v
  · exact .inl ⟨⟨(m p).1,v.1⟩,(m q).1,v.2⟩
  exact .inr ⟨⟨(m p).1,v.1⟩,(m q).1,v.2⟩

theorem union (a : i ≤ j) (b : j ≤ k) :
    either (G.span i j) (G.span j k) = G.span i k := by
  funext x
  unfold span
  rw [← G.graph.spans (Int.ofNat_le.mpr a) (Int.ofNat_le.mpr b)]
  apply propext; unfold either; grind

theorem outer (i j k : Nat) (x : Node R) (h : G.pub i k x) :
    either (G.pub i j) (G.pub j k) x :=
  (G.graph.outer i j k x h.2).imp (fun p => ⟨h.1,p⟩) (fun p => ⟨h.1,p⟩)

theorem place_pub (i j : Nat) (u : Port R) :
    G.pub i j (place i j u) ↔ G.live (place i j u) := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rcases u with b|⟨t,r⟩
  · trivial
  cases t
  · exact .inl rfl
  exact .inr rfl

theorem pub_onto (i j : Nat) (x : Node R) (h : G.pub i j x) :
    ∃ u, place i j u = x := by
  rcases x with b|⟨t,r⟩
  · exact ⟨.inl b,rfl⟩
  have c := h.2
  simp [Summary.Graph.ports,graph] at c
  rcases (show t=i ∨ t=j by omega) with rfl|rfl
  · exact ⟨.inr (false,r),rfl⟩
  exact ⟨.inr (true,r),rfl⟩

def part (i j : Nat) := pi G.edge (G.span i j) (G.pub i j)
def hidden (i j : Nat) := sealedAt G.edge (G.span i j) (G.pub i j)

theorem small (a : i ≤ j) (b : j ≤ i+1) : G.span i j = G.pub i j := by
  funext u; apply propext
  unfold span pub
  apply and_congr_right; intro _
  unfold Summary.Graph.span Summary.Graph.ports
  cases G.graph.atSlice u <;> simp <;> omega

theorem root_count (a : i ≤ j) {n m : Nat}
    (p : Count (G.hidden i j) (Walk G.edge (G.span i j)) n)
    (q : Count (G.pub i j) (G.part i j) m) :
    Count (G.span i j) (Walk G.edge (G.span i j)) (n+m) := by
  obtain ⟨U,u,rfl⟩ := p
  obtain ⟨V,v,rfl⟩ := q
  refine ⟨U++V,⟨?_,?_,List.pairwise_append.mpr ⟨u.distinct,?_,?_⟩⟩,by simp⟩
  · intro x h
    rcases List.mem_append.mp h with r|r
    · exact (u.inside _ r).1
    exact G.sub a (v.inside _ r)
  · intro x h
    by_cases b : ∃ y, G.pub i j y ∧ Walk G.edge (G.span i j) x y
    · obtain ⟨y,h,g⟩ := b
      obtain ⟨z,m,r⟩ := v.covers _ h
      exact ⟨_,List.mem_append.mpr (.inr m),g.join r.2.2⟩
    obtain ⟨z,m,r⟩ := u.covers x ⟨h,fun y k l => b ⟨y,k,l⟩⟩
    exact ⟨_,List.mem_append.mpr (.inl m),r⟩
  · exact v.distinct.imp_of_mem fun l r ne e =>
      ne ⟨v.inside _ l,v.inside _ r,e⟩
  intro x l y r
  exact (u.inside _ l).2 _ (v.inside _ r)

end Net
end Wiring.Phase.Slices

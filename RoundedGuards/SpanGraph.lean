import SpanJoin
namespace Wiring.Summary

/-- none is a live probe, some k is a live guard section at slice k.
Dead ports never enter the graph. -/
structure Graph (X : Type) where
  atSlice : X → Option Int
  edge : X → X → Prop
  localStep : ∀ x y k l, atSlice x = some k → atSlice y = some l → edge x y →
    k-1 ≤ l ∧ l ≤ k+1

namespace Graph
variable {X : Type} (G : Graph X) {i j k l : Int}
def span (i j : Int) (x : X) :=
  match G.atSlice x with
  | none => True
  | some p => i ≤ p ∧ p ≤ j
def ports (i j : Int) (x : X) :=
  match G.atSlice x with
  | none => True
  | some p => p=i ∨ p=j
def Closed (i j : Int) := sealedAt G.edge (G.span i j) (G.ports i j)
def SealedCount (i j : Int) := Count (G.Closed i j) (Walk G.edge (G.span i j))
def New (i j k : Int) :=
  Count (lost G.edge (G.span i j) (G.span j k) (G.ports i j) (G.ports j k) (G.ports i k))
    (merge G.edge (G.span i j) (G.span j k) (G.ports i j) (G.ports j k))

theorem join_cut (a : i ≤ j) (b : j ≤ k) :
    Cut G.edge (G.span i j) (G.span j k) (G.ports i j) (G.ports j k) := by
  constructor
  · intro x; unfold ports span; cases G.atSlice x <;> simp <;> omega
  · intro x; unfold ports span; cases G.atSlice x <;> simp <;> omega
  · intro x; unfold ports span; cases G.atSlice x <;> simp <;> omega
  intro x y d e h
  unfold either span at *
  cases u : G.atSlice x <;> cases v : G.atSlice y <;> simp [u,v] at d e ⊢
  all_goals first | omega | (have := G.localStep x y _ _ u v h; omega)

theorem spans (a : i ≤ j) (b : j ≤ k) :
    either (G.span i j) (G.span j k) = G.span i k := by
  funext x; apply propext
  unfold either span; cases G.atSlice x <;> simp <;> omega

theorem outer (i j k : Int) (x : X) (h : G.ports i k x) :
    either (G.ports i j) (G.ports j k) x := by
  unfold either ports at *
  cases u : G.atSlice x <;> simp [u] at * <;> omega

theorem partition (a : i ≤ j) (b : j ≤ k) {x y : X} (u : G.ports i k x) (v : G.ports i k y) :
    merge G.edge (G.span i j) (G.span j k) (G.ports i j) (G.ports j k) x y ↔
    Walk G.edge (G.span i k) x y := by
  rw [(G.join_cut a b).exact_merge (G.outer i j k x u) (G.outer i j k y v),G.spans a b]

theorem joined (a : i ≤ j) (b : j ≤ k) {n m d : Nat}
    (p : G.SealedCount i j n) (q : G.SealedCount j k m) (t : G.New i j k d) :
    G.SealedCount i k (n+m+d) := by
  have h := (G.join_cut a b).merge_count (G.outer i j k) p q t
  rw [G.spans a b] at h
  exact h

/-- Both parenthesizations give the same counts of sealed components.
Their partitions coincide by partition, applied at the two possible final cuts. -/
theorem associative (a : i ≤ j) (b : j ≤ k) (c : k ≤ l)
    {n m r d u v w : Nat} (p : G.SealedCount i j n)
    (q : G.SealedCount j k m) (s : G.SealedCount k l r)
    (left : G.New i j k d) (right : G.New j k l u)
    (lastL : G.New i k l v) (lastR : G.New i j l w) :
    n+m+d+r+v = n+(m+r+u)+w ∧
      ∀ x y, G.ports i l x → G.ports i l y →
        (merge G.edge (G.span i k) (G.span k l) (G.ports i k) (G.ports k l) x y ↔
         merge G.edge (G.span i j) (G.span j l) (G.ports i j) (G.ports j l) x y) := by
  have h := G.joined (Int.le_trans a b) c (G.joined a b p q left) s lastL
  have g := G.joined a (Int.le_trans b c) p (G.joined b c q s right) lastR
  have cl : Classes (G.Closed i l) (Walk G.edge (G.span i l)) :=
    ⟨fun _ t => .point t.1,fun t => t.rev,fun t u => t.join u⟩
  exact ⟨h.unique cl g,fun _ _ hx hy =>
    (G.partition (Int.le_trans a b) c hx hy).trans (G.partition a (Int.le_trans b c) hx hy).symm⟩

theorem count_root (a : i ≤ j) {n m : Nat} (p : G.SealedCount i j n)
    (q : Count (G.ports i j) (Walk G.edge (G.span i j)) m) :
    Count (G.span i j) (Walk G.edge (G.span i j)) (n+m) := by
  obtain ⟨U,u,rfl⟩ := p; obtain ⟨V,v,rfl⟩ := q
  refine ⟨U++V,⟨?_,?_,List.pairwise_append.mpr ⟨u.distinct,v.distinct,?_⟩⟩,by simp⟩
  · intro x h; rcases List.mem_append.mp h with b|b
    · exact (u.inside _ b).1
    have := v.inside _ b
    unfold ports at this; unfold span; cases t : G.atSlice x <;> simp [t] at * <;> omega
  · intro x h
    by_cases e : ∃ z, G.ports i j z ∧ Walk G.edge (G.span i j) x z
    · obtain ⟨z,l,r⟩ := e
      obtain ⟨y,m,g⟩ := v.covers _ l
      exact ⟨_,List.mem_append.mpr (.inr m),r.join g⟩
    obtain ⟨y,m,g⟩ := u.covers x ⟨h,fun z l r => e ⟨z,l,r⟩⟩
    exact ⟨_,List.mem_append.mpr (.inl m),g⟩
  intro x l y r; exact (u.inside _ l).2 _ (v.inside _ r)

end Graph
end Wiring.Summary

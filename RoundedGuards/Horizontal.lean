import WordSize
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

theorem live_post (a : Anchor f k) (l : Live k) (lo : farL f ≤ x) (u : ValidPost f q) :
    (lower f (postX f q).lo (sum f k x) ↔ left ((geom f).lay k) q ≤ x) ∧
    (upper f (postX f q).hi (sum f k x) ↔ x ≤ right ((geom f).lay k) q) := by
  have eq : (geom f).lay k = (ends a).L := layout_eq a
  cases q with
  | station j v =>
    simp only [postX,left,right,geom_col a]; exact live_threshold a l u.1 x
  | clause c b =>
    cases b
    · simp only [postX,left,right,geom_col a]
      exact ⟨(live_threshold a l (j:=0) (by omega) x).1,by rw [eq]; exact (ends a).nearTest _⟩
    simp only [postX,left,right,eq,(ends a).far]
    exact ⟨⟨fun _ => lo,fun _ => left_end a lo⟩,(ends a).farTest _⟩
  | back =>
    simp only [postX,left,right,eq]
    exact ⟨(ends a).leftTest _,(ends a).rightTest _⟩

theorem live_post_span (a : Anchor f k) (l : Live k) (lo : farL f ≤ x) (u : ValidPost f q) :
    Interval.Uses f k x (postX f q) ↔
      left ((geom f).lay k) q ≤ x ∧ x ≤ right ((geom f).lay k) q := by
  rw [Interval.Uses,tests,(live_post a l lo u).1,(live_post a l lo u).2]

theorem ends_eq (f : Formula) (b : Bridge) :
    edgeX f b = ⟨(postX f (bridgeLeft f b)).lo,(postX f (bridgeRight b)).hi⟩ := by
  cases b <;> rfl

def SpanRow (L : Layout f) (D : Stops) (b : Bridge) (x r : Int) :=
  ValidBridge f b ∧ left L (bridgeLeft f b) ≤ x ∧ x ≤ right L (bridgeRight b) ∧
  r = height f b ∧ ¬ D b x

theorem live_edge (a : Anchor f k) (l : Live k) (lo : farL f ≤ x) (u : ValidBridge f b') :
    Interval.Uses f k x (edgeX f b') ↔
      left ((geom f).lay k) (bridgeLeft f b') ≤ x ∧ x ≤ right ((geom f).lay k) (bridgeRight b') := by
  have h := u.ends ((geom f).lay k)
  rw [ends_eq,Interval.Uses,tests]
  exact and_congr (live_post a l lo h.1.1).1 (live_post a l lo h.2.1).2

theorem span_in (L : Layout f) (D : Stops) (h : SpanRow L D b' x r) : Slice L D x r := by
  obtain ⟨u,l,v,rfl,n⟩ := h
  have g := u.ends L
  by_cases b1 : x ≤ west L b'
  · exact .inl ⟨_,g.1.1,l,b1,g.1.2.2.2⟩
  by_cases b2 : east L b' ≤ x
  · exact .inl ⟨_,g.2.1,b2,v,g.2.2.2.2⟩
  exact .inr ⟨_,⟨u,by omega,by omega,rfl⟩,n⟩

theorem in_span (L : Layout f) (D : Stops) (h : InLink L b' x r) (n : ¬ D b' x) :
    SpanRow L D b' x r := by
  have := h.1.ends L
  unfold InPost at this
  unfold InLink at h
  exact ⟨h.1,by omega,by omega,h.2.2.2,n⟩

theorem span_at_left (a : Anchor f k) (l : Live k) (u : ValidBridge f b')
    (h : InPost ((geom f).lay k) (bridgeLeft f b') x r) (e : r = height f b') :
    SpanRow ((geom f).lay k) ((geom f).holes k) b' x r := by
  have g := u.span ((geom f).lay k)
  have t := (u.ends ((geom f).lay k)).2.2.2.1
  have y : x ≤ west ((geom f).lay k) b' := h.2.2.1
  exact ⟨u,h.2.1,by omega,e,outside a l u (.inl y)⟩

theorem span_at_right (a : Anchor f k) (l : Live k) (u : ValidBridge f b')
    (h : InPost ((geom f).lay k) (bridgeRight b') x r) (e : r = height f b') :
    SpanRow ((geom f).lay k) ((geom f).holes k) b' x r := by
  have g := u.span ((geom f).lay k)
  have t := (u.ends ((geom f).lay k)).1.2.1
  have y : east ((geom f).lay k) b' ≤ x := h.2.1
  exact ⟨u,by omega,h.2.2.1,e,outside a l u (.inr y)⟩

end Wiring.Frame

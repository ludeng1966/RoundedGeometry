import Horizontal
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

def Decoded (f : Formula) (p : Site) : Rule → Prop
  | .tower j v => Station (geom f) j v p
  | .edge b => Live p.k ∧ SpanRow ((geom f).lay p.k) ((geom f).holes p.k)
      b p.x (p.z+phase p.k)
  | .pad q r => Live p.k ∧ p.z+phase p.k = r ∧
      InPost ((geom f).lay p.k) q p.x (p.z+phase p.k)
  | .fill => Fill (geom f) p

def Target (f : Formula) (plus : Bool) (p : Site) :=
  Occupied (geom f) p ∨ plus = true ∧ Fill (geom f) p

theorem at_clause {c : Nat} {b : Bool} (h : ValidPost f (.clause c b))
    (u : low f (.clause c b) ≤ r) (v : r ≤ high f (.clause c b)) :
    Pad f (.clause c b) r ∨ ∃ i : Nat, i ≤ 3 ∧ r = height f (.lane c i) := by
  by_cases pad : Pad f (.clause c b) r
  · exact .inl pad
  right
  have p : r = row c ∨ r = row c-2 ∨ r = row c-4 ∨ r = row c-6 := by
    simp only [Pad,ValidPost,low,high,row] at *
    split at u <;> split at v <;> grind
  rcases p with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by simp [height]⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  exact ⟨3,by decide,rfl⟩

theorem post_decoded (a : Anchor f p.k) (l : Live p.k)
    (h : InPost ((geom f).lay p.k) q p.x (p.z+phase p.k)) (plus : Bool) :
    ∃ t, Issued f plus t ∧ Decoded f p t := by
  by_cases pad : Pad f q (p.z+phase p.k)
  · exact ⟨.pad q _,pad,l,rfl,h⟩
  cases q with
  | station j b => exact ⟨.tower j b,h.1,live_station a l h⟩
  | back =>
    have z := h.2.2.2
    simp only [low,high] at z
    simp only [Pad] at pad
    by_cases e : p.z + phase p.k = bottom f
    · have u : ValidBridge f .bottom := trivial
      exact ⟨.edge .bottom,u,l,span_at_right a l u h e⟩
    have u : ValidBridge f .top := trivial
    exact ⟨.edge .top,u,l,span_at_right a l u h (by simp only [height]; omega)⟩
  | clause c b =>
    have hz := h.2.2.2
    obtain ⟨i,v,e⟩ := (at_clause h.1 hz.1 hz.2).resolve_left pad
    have u : ValidBridge f (.lane c i) := ⟨h.1,v⟩
    refine ⟨.edge (.lane c i),u,l,?_⟩
    cases b
    · exact span_at_right a l u h e
    exact span_at_left a l u h e

theorem expand (a : Anchor f p.k) :
    Target f plus p ↔ ∃ t, Issued f plus t ∧ Decoded f p t := by
  constructor
  · rintro ((⟨j,v,h⟩|⟨_,l,⟨q,h⟩|⟨b,u,n⟩⟩)|⟨on,h⟩)
    · exact ⟨.tower j v,h.2.1,h⟩
    · exact post_decoded a l h plus
    · exact ⟨.edge b,u.1,l,in_span _ _ u n⟩
    exact ⟨.fill,on,h⟩
  rintro ⟨t,u,h⟩
  cases t with
  | tower j v => exact .inl (.inl ⟨j,v,h⟩)
  | edge b => exact .inl (.inr ⟨a,h.1,span_in _ _ h.2⟩)
  | pad q r => exact .inl (.inr ⟨a,h.1,.inl ⟨q,h.2.2⟩⟩)
  | fill => exact .inr ⟨u,h⟩

end Wiring.Frame

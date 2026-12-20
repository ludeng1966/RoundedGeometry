import CriticalLayers.ClearanceFlow

/-! Metric consequences on the entire ambient space. The two sums are
existential, which also handles an empty terminal set. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

def Nearest (T : VecD K d → Prop) (x y : VecD K d) (δ : K) :=
  T y ∧ 0 ≤ δ ∧ ClosedBallD x δ y ∧
    ∀ z e, T z → 0 ≤ e → ClosedBallD x e z → δ ≤ e

theorem nearest_core (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (hx : a < c x) (lo : a < v) (hi : v ≤ b) :
    Nearest (SafeOpenD S v) x (push W c v x) (raised (c x) v - c x) := by
  have := g.nonneg
  have pos : 0 < v := by grind
  have := raised_spec (c x) v
  refine ⟨(f.limit_iff pos).mpr ?_,by grind,push_displacement W c v x,?_⟩
  · rw [push_height g grid f hx hi]
    grind
  intro z e tz ne near
  have := (f.limit_iff pos).mp tz
  have := f.lip ne near
  grind

theorem push_range (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (complete : CompleteD K) (lo : a < v) (hi : v ≤ b) :
    SafeOpenD S v y ↔ ∃ x, SafeMargin (InteriorD S) a x ∧ push W c v x = y := by
  have an := g.nonneg
  constructor
  · intro m
    have h := (f.limit_iff (by grind)).mp m
    exact ⟨y,(f.strict_iff complete an).mpr (by grind),push_fixed W h⟩
  rintro ⟨x,m,rfl⟩
  exact (nearest_core g grid f ((f.strict_iff complete an).mp m) lo hi).1

theorem recover_closed (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (lo : a < u) (hi : u ≤ b) :
    SafeOpenD S u x ↔ ∃ y, SafeOpenD S b y ∧ ClosedBallD x (b-u) y := by
  have := g.nonneg
  rw [f.limit_iff (by grind)]
  constructor
  · intro h
    obtain ⟨m,_,near,_⟩ := nearest_core g grid f (by grind : a < c x) g.lt (by grind)
    have := raised_spec (c x) b
    exact ⟨_,m,fun i => by have := near i; grind⟩
  rintro ⟨y,m,h⟩
  have := (f.limit_iff (by grind)).mp m
  have := f.lip (by grind) h
  grind

theorem recover_open (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (complete : CompleteD K) (lo : a ≤ u) (hi : u < b) :
    SafeMargin (InteriorD S) u x ↔ ∃ y, SafeOpenD S b y ∧ BallD x (b-u) y := by
  have := g.nonneg
  rw [f.strict_iff complete (by grind)]
  constructor
  · intro h
    obtain ⟨m,_,near,_⟩ := nearest_core g grid f (by grind : a < c x) g.lt (by grind)
    have := raised_spec (c x) b
    exact ⟨_,m,fun i => by have := near i; grind⟩
  rintro ⟨y,m,h⟩
  have := (f.limit_iff (by grind)).mp m
  have := f.field_continuous (by grind) h
  grind

theorem closure_iff (S : VecD K d → Prop) (x : VecD K d) :
    (metricD K d).closure S x ↔ ∀ e, 0 < e → ∃ y, BallD x e y ∧ S y := by
  constructor
  · exact fun h e pos => h (BallD x e) ⟨e,pos,fun _ m => m⟩
  rintro h U ⟨e,pos,k⟩
  obtain ⟨y,m,r⟩ := h e pos
  exact ⟨y,k y m,r⟩

theorem closure_between (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (lo : a < u) (hi : u < b) (sub : ∀ x, u < c x → T x) (sup : ∀ x, T x → u ≤ c x) :
    (metricD K d).closure T = SafeOpenD S u := by
  have := g.nonneg
  funext x
  apply propext
  rw [closure_iff,f.limit_iff (by grind)]
  constructor
  · intro h
    by_cases k : u ≤ c x
    · exact k
    obtain ⟨y,m,q⟩ := h (u-c x) (by grind)
    have := sup y q
    have := f.field_continuous (by grind) m
    grind
  intro h e he
  obtain ⟨z,hz,_,_⟩ := small he (by grind : 0 < b-u)
  let w := u+z/2
  have uw : u < w := by unfold w; grind
  have wb : w ≤ b := by unfold w; grind
  have we : w < u+e := by unfold w; grind
  have := raised_spec (c x) w
  refine ⟨push W c w x,fun i => by have := push_displacement W c w x i; grind,sub _ ?_⟩
  rw [push_height g grid f (by grind : a < c x) wb]
  grind

theorem closure_levels (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (complete : CompleteD K) (lo : a < u) (hi : u < b) :
    (metricD K d).closure (SafeMargin (InteriorD S) u) = SafeOpenD S u ∧
    (metricD K d).closure (SafeMargin S u) = SafeOpenD S u := by
  have := g.nonneg
  have n : 0 ≤ u := by grind
  exact ⟨closure_between g grid f lo hi (fun _ => (f.strict_iff complete n).mpr)
    (fun _ m => by have := (f.strict_iff complete n).mp m; grind),
    closure_between g grid f lo hi (fun _ => f.closed_of_lt n) (fun _ => f.closed_bound n)⟩

end CriticalLayers

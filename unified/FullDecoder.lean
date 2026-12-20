import EndLayout
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {t' : Test} {g : Gate} {b' : Bridge}

theorem wire_level (h : t' ∈ rowTests f (.wire j g)) : Level t' = j := by
  simp only [rowTests,List.mem_cons] at h
  rcases h with rfl | h
  · rfl
  split at h
  · simp at h; rw [h]; rfl
  contradiction

theorem test_bound (h : ValidBridge f b') (u : t' ∈ rowTests f b') : Level t' < f.n := by
  cases b' with
  | wire j g => rw [wire_level u]; exact h.1
  | lane c i =>
    simp only [rowTests] at u
    split at u
    · rename_i ok
      simp at u; rw [u]; exact f.scope _ h.1 _ ok
    simp at u; rw [u]; change f.n-1 < f.n
    have := f.depth; omega
  | top | bottom => contradiction

theorem placement (a : Anchor f k) (h : ValidBridge f b') (u : t' ∈ rowTests f b') :
    west ((geom f).lay k) b' < loc f k t' ∧ loc f k t' < east ((geom f).lay k) b' := by
  have bnd := test_bound h u
  have b := inside_test a t' bnd
  rw [← geom_col a,← geom_col a] at b
  cases b' with
  | wire j g =>
    rw [wire_level u] at b
    exact b
  | lane c i =>
    have := ((geom f).lay k).bounds (j:=Level t'+1) (by omega)
    have := ((geom f).lay k).bounds (j:=Level t') (by omega)
    simp only [west,east,bridgeLeft,bridgeRight,left,right]
    omega
  | top | bottom => contradiction

theorem failures (a : Anchor f k) (l : Live k) (h : ValidBridge f b') (x : Int) :
    (geom f).holes k b' x ↔ ∃ t ∈ rowTests f b', ¬ Pass k t ∧ x = loc f k t := by
  constructor
  · rintro ⟨t,u,v⟩
    obtain ⟨lo,hi⟩ := exp_small (test_bound h u)
    exact ⟨t,u,(read_cell a l t lo hi x).mp v⟩
  rintro ⟨t,u,v⟩
  obtain ⟨lo,hi⟩ := exp_small (test_bound h u)
  exact ⟨t,u,(read_cell a l t lo hi x).mpr v⟩

theorem outside (a : Anchor f k) (l : Live k) (h : ValidBridge f b')
    (e : x ≤ west ((geom f).lay k) b' ∨ east ((geom f).lay k) b' ≤ x) :
    ¬ (geom f).holes k b' x := by
  intro hit
  obtain ⟨t,u,_,eq⟩ := (failures a l h _).mp hit
  have := placement a h u; omega

/-- Both the metric layout and all missing ranks are now derived. -/
noncomputable def decoder (f : Formula) : Decoder (geom f) where
  loc := loc f
  inside := fun _ a _ _ v _ u _ => placement a v u
  deletes := fun _ a l _ v x _ _ => failures a l v x

end Wiring.Frame

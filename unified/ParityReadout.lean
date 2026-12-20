import BandContacts

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

def translate (a : Int) (p : Site) := Site.mk p.k p.x (p.z+a)
def Copy (G : Geometry f) (p : Site) := Filled G (translate (-shift f) p)
def Doubled (G : Geometry f) := Unite (Occupied G) (Copy G)

theorem reverse_shift (a : Int) (p : Site) : translate (-a) (translate a p) = p := by
  simp only [translate,show p.z+a+ -a = p.z by omega]
theorem forward_shift (a : Int) (p : Site) : translate a (translate (-a) p) = p := by
  simp only [translate,show p.z+ -a+a=p.z by omega]

theorem shift_touch (b : Int) (h : Touch p q) : Touch (translate b p) (translate b q) := by
  simp only [Touch,Next,translate] at *; omega
theorem shift_facet (b : Int) (h : Facet p q) : Facet (translate b p) (translate b q) := by
  exact ⟨shift_touch b h.1,by simp only [translate]; grind [Facet]⟩

theorem copy_up (a : Filled G p) : Copy G (translate (shift f) p) := by
  unfold Copy; rwa [reverse_shift]

theorem up_walk (h : Walk Facet (Filled G) p q) :
    Walk Facet (Copy G) (translate (shift f) p) (translate (shift f) q) :=
  h.map _ (fun _ g => copy_up g)
    (fun _ _ a b e => .step (copy_up a) (copy_up b) (shift_facet _ e))

theorem copy_no_shortcuts (a : Copy G p) (b : Copy G q) (h : Touch p q) :
    Walk Facet (Copy G) p q := by
  have w := up_walk (filled_no_shortcuts (G:=G) a b (shift_touch (-shift f) h))
  rwa [forward_shift,forward_shift] at w

theorem copy_equiv (track : Track E) :
    Walk E (Copy G) (translate (shift f) p) (translate (shift f) q) ↔ Walk E (Filled G) p q := by
  constructor
  · intro t
    have w : Walk Facet (Filled G) (translate (-shift f) (translate (shift f) p))
        (translate (-shift f) (translate (shift f) q)) :=
      t.map (translate (-shift f)) (fun _ v => v)
        (fun _ _ a b e => filled_no_shortcuts a b (shift_touch _ (track.upper _ _ e)))
    rw [reverse_shift,reverse_shift] at w
    exact (filled_either track).mpr w
  intro t
  exact (up_walk ((filled_either track).mp t)).mono (fun _ h => h) track.lower

theorem copy_count (track : Track E) {c : Nat} (h : Count (Filled G) (Walk E (Filled G)) c) :
    Count (Copy G) (Walk E (Copy G)) c := by
  apply h.transport (walkClasses E _) (translate (shift f)) (fun _ h => copy_up h)
    (fun _ _ _ _ => copy_equiv track)
  intro z hz
  exact ⟨translate (-shift f) z,hz,by rw [forward_shift]; exact .point hz⟩

/-- Translation creates no cross-contact, even at a diagonal and even
between different phases of two adjacent anchor slices. -/
theorem copy_separated (a : Occupied G p) (b : Copy G q) : ¬ Touch p q := by
  have low : 4*bottom f-1 < 4*(q.z-shift f)+q.k-2 := by
    rcases b with old|band
    · have := old.bounds.2.2.1
      simp only [translate] at this
      omega
    have h := band.2.2.2.1
    unfold bottom
    simp only [translate] at h
    omega
  have up := a.bounds.2.2.2
  intro near
  unfold Touch Next at near
  unfold shift bottom at low
  omega

theorem union_no_shortcuts (a : Doubled G p) (b : Doubled G q) (h : Touch p q) :
    Walk Facet (Doubled G) p q := by
  rcases a with u|u <;> rcases b with v|v
  · exact (no_shortcuts u v h).include (fun _ w => .inl w)
  · exact False.elim (copy_separated u v h)
  · exact False.elim (copy_separated v u h.flip)
  exact (copy_no_shortcuts u v h).include (fun _ w => .inr w)

theorem union_count (track : Track E) {c d : Nat}
    (a : Count (Occupied G) (Walk E (Occupied G)) c)
    (b : Count (Filled G) (Walk E (Filled G)) d) :
    Count (Doubled G) (Walk E (Doubled G)) (c+d) := by
  apply separated_sum a (copy_count track b)
  intro x y sx ty h
  apply copy_separated sx ty
  rcases h with rfl|e|e
  · exact Touch.self _
  · exact track.upper _ _ e
  exact (track.upper _ _ e).flip

/-- Existence and uniqueness of counts are stated separately, so the result
can also be applied to independently computed values. -/
theorem Decoder.all_counts (d : Decoder G) (track : Track E) :
    ∃ c b, Count (Occupied G) (Walk E (Occupied G)) c ∧
      Count (Filled G) (Walk E (Filled G)) b ∧
      Count (Doubled G) (Walk E (Doubled G)) (c+b) ∧
      ((Truth f ∧ c = b) ∨ (¬ Truth f ∧ c = b+1)) := by
  obtain ⟨k,B,trueCase,falseCase⟩ := root_surgery G track
  by_cases h : Truth f
  · have A := trueCase ((d.root_iff track).mpr h)
    exact ⟨_,_,A,B,union_count track A B,.inl ⟨h,rfl⟩⟩
  have A := falseCase fun w => h ((d.root_iff track).mp w)
  exact ⟨_,_,A,B,union_count track A B,.inr ⟨h,rfl⟩⟩

theorem Decoder.difference (d : Decoder G) (track : Track E) {c b : Nat}
    (old : Count (Occupied G) (Walk E (Occupied G)) c)
    (new : Count (Filled G) (Walk E (Filled G)) b) :
    (Truth f ↔ c = b) ∧ (¬ Truth f ↔ c = b+1) := by
  obtain ⟨_,_,x,y,_,m⟩ := d.all_counts track
  have := old.unique (walkClasses _ _) x
  have := new.unique (walkClasses _ _) y
  rcases m with ⟨h,e⟩|⟨h,e⟩ <;> simp [h] <;> omega

theorem Decoder.parity (d : Decoder G) (track : Track E) {z : Nat}
    (both : Count (Doubled G) (Walk E (Doubled G)) z) :
    (Truth f ↔ z%2 = 0) ∧ (¬ Truth f ↔ z%2 = 1) := by
  obtain ⟨_,_,_,_,count,m⟩ := d.all_counts track
  have := both.unique (walkClasses _ _) count
  rcases m with ⟨h,e⟩|⟨h,e⟩ <;> simp [h] <;> omega

end Wiring

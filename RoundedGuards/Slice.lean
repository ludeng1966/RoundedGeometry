import LinkContacts
namespace Wiring
variable {f : Formula} {L : Layout f} {p q : Post} {b c : Bridge} {x y r s : Int} {j k a i : Nat}

abbrev Stops := Bridge → Int → Prop

def Through (L : Layout f) (D : Stops) (b : Bridge) :=
  ∀ x, west L b < x → x < east L b → ¬ D b x

def Slice (L : Layout f) (D : Stops) (x r : Int) :=
  (∃ p, InPost L p x r) ∨ ∃ b, InLink L b x r ∧ ¬ D b x

variable {D : Stops}

/-- A diagonal encounter inside a slice always has one occupied intermediate
corner. This includes all surviving fragments after any number of deletions. -/
theorem slice_corner (a : Slice L D x r) (b : Slice L D y s) (h : Planar x r y s) :
    Slice L D y r ∨ Slice L D x s := by
  rcases a with ⟨p,u⟩|⟨c,u,k⟩ <;> rcases b with ⟨q,v⟩|⟨d,v,m⟩
  · rcases (post_contact u v h).overlap L u v with t|t
    · exact .inl (.inl ⟨p,t⟩)
    exact .inr (.inl ⟨q,t⟩)
  · rcases link_post v u h.flip with ⟨e,_⟩|⟨e,_⟩
    · exact .inr (.inl ⟨bridgeLeft f d,by rw [e,v.2.2.2]; exact (v.1.ends L).1⟩)
    exact .inr (.inl ⟨bridgeRight d,by rw [e,v.2.2.2]; exact (v.1.ends L).2⟩)
  · rcases link_post u v h with ⟨e,_⟩|⟨e,_⟩
    · exact .inl (.inl ⟨bridgeLeft f c,by rw [e,u.2.2.2]; exact (u.1.ends L).1⟩)
    exact .inl (.inl ⟨bridgeRight c,by rw [e,u.2.2.2]; exact (u.1.ends L).2⟩)
  have e := (link_contact u v h).2
  exact .inl (by rw [e]; exact .inr ⟨d,v,m⟩)

theorem Slice.bounds (a : Slice L D x r) :
    L.farL ≤ x ∧ x ≤ L.retR ∧ bottom f ≤ r ∧ r ≤ H f := by
  rcases a with ⟨p,u⟩|⟨b,v,_⟩
  · have := u.1.bounds; have := u.1.width L
    unfold InPost at u; omega
  obtain ⟨l,w⟩ := v.1.ends L
  have := l.1.width L; have := w.1.width L
  have := l.1.bounds
  unfold InPost at l w
  unfold InLink at v
  omega

/-- Post labels need agree only at actual post joins and on intact links.
They are extended to *all* fragments, including a possible isolated middle. -/
structure Compatible (L : Layout f) (D : Stops) (ink : Post → Bool) : Prop where
  mates : ∀ p q, ValidPost f p → ValidPost f q → Joins f p q → ink p = ink q
  link : ∀ b, ValidBridge f b → Through L D b → ink (bridgeLeft f b) = ink (bridgeRight b)

def BrokenBefore (L : Layout f) (D : Stops) (b : Bridge) (x : Int) :=
  ∃ u, west L b < u ∧ u < x ∧ D b u

noncomputable def tint (L : Layout f) (D : Stops) (ink : Post → Bool) (b : Bridge) (x : Int) :=
  open Classical in
  if BrokenBefore L D b x then ink (bridgeRight b) else ink (bridgeLeft f b)

def Paint (L : Layout f) (D : Stops) (ink : Post → Bool) (x r : Int) (c : Bool) :=
  (∃ p, InPost L p x r ∧ ink p = c) ∨ ∃ b, InLink L b x r ∧ ¬ D b x ∧ tint L D ink b x = c

variable {ink : Post → Bool}

theorem Slice.paint (a : Slice L D x r) (ink : Post → Bool) : ∃ c, Paint L D ink x r c := by
  rcases a with ⟨p,u⟩|⟨b,v,k⟩
  · exact ⟨_,.inl ⟨p,u,rfl⟩⟩
  exact ⟨_,.inr ⟨b,v,k,rfl⟩⟩

theorem Compatible.posts (k : Compatible L D ink) (a : InPost L p x r) (b : InPost L q y s)
    (h : Planar x r y s) : ink p = ink q := by
  rcases post_contact a b h with rfl|e|e
  · rfl
  · exact k.mates p q a.1 b.1 e
  exact (k.mates q p b.1 a.1 e).symm

theorem Compatible.link_end (k : Compatible L D ink) (u : InLink L b x r) (z : ¬ D b x)
    (v : InPost L p y s) (h : Planar x r y s) : tint L D ink b x = ink p := by
  obtain ⟨a,w⟩ := u.1.ends L
  rcases link_post u v h with ⟨e,t⟩|⟨e,t⟩
  · have no : ¬ BrokenBefore L D b x := by rintro ⟨m,l,v,_⟩; omega
    unfold tint
    rw [ite_eq_right no]
    exact k.posts a v (by rw [← e,← u.2.2.2]; exact ⟨by unfold Next; omega,h.2⟩)
  have right := k.posts w v (by rw [← e,← u.2.2.2]; exact ⟨by unfold Next; omega,h.2⟩)
  unfold tint
  split
  · exact right
  rename_i clean
  refine (k.link b u.1 ?_).trans right
  intro i l m bad
  by_cases e' : i = x
  · exact z (e' ▸ bad)
  exact clean ⟨i,l,by omega,bad⟩

theorem tint_same (z : ¬ D b x) (w : ¬ D b y) (h : Next x y) :
    tint L D ink b x = tint L D ink b y := by
  have aux {a b' : Int} (m : ¬ D b b') (n : Next a b')
      (c : BrokenBefore L D b a) : BrokenBefore L D b b' := by
    obtain ⟨i,l,u,g⟩ := c
    have ne : i ≠ b' := by rintro rfl; contradiction
    exact ⟨i,l,by unfold Next at n; omega,g⟩
  have e : BrokenBefore L D b x ↔ BrokenBefore L D b y := ⟨aux w h,aux z h.flip⟩
  unfold tint; split <;> split <;> grind

theorem Compatible.equal (k : Compatible L D ink) {u v : Bool}
    (a : Paint L D ink x r u) (b : Paint L D ink y s v)
    (h : Planar x r y s) : u = v := by
  rcases a with ⟨p,a,rfl⟩|⟨c,a,z,rfl⟩ <;> rcases b with ⟨q,b,rfl⟩|⟨d,b,w,rfl⟩
  · exact k.posts a b h
  · exact (k.link_end b w a h.flip).symm
  · exact k.link_end a z b h
  obtain ⟨rfl,_⟩ := link_contact a b h
  exact tint_same z w h.1

end Wiring

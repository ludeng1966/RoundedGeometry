import ComponentCount

/-! Boundary summaries of induced span graphs. A port is a vertex, so a
shared probe is identified in exactly the same way as a seam section. -/
namespace Wiring.Summary
variable {X : Type} {E : X → X → Prop} {A B P Q O : X → Prop} {x y : X}
def either (A B : X → Prop) (x : X) := A x ∨ B x
def sealedAt (E : X → X → Prop) (A P : X → Prop) (x : X) :=
  A x ∧ ∀ p, P p → ¬ Walk E A x p

structure Cut (E : X → X → Prop) (A B P Q : X → Prop) : Prop where
  left : ∀ x, P x → A x
  right : ∀ x, Q x → B x
  shared : ∀ x, A x → B x → P x ∧ Q x
  localEdge : ∀ x y, either A B x → either A B y → E x y →
    (A x ∧ A y) ∨ (B x ∧ B y)

def pi (E : X → X → Prop) (A P : X → Prop) (x y : X) :=
  P x ∧ P y ∧ Walk E A x y
def merge (E : X → X → Prop) (A B P Q : X → Prop) :=
  Walk (fun x y => pi E A P x y ∨ pi E B Q x y) (either P Q)
def lost (E : X → X → Prop) (A B P Q O : X → Prop) (x : X) :=
  either P Q x ∧ ∀ y, O y → ¬ merge E A B P Q x y

namespace Cut
variable (s : Cut E A B P Q)
include s
theorem flip : Cut E B A Q P :=
  ⟨s.right,s.left,fun _ b a => (s.shared _ a b).symm,
    fun x y hx hy e => (s.localEdge x y (Or.symm hx) (Or.symm hy) e).symm⟩

theorem ports (h : either P Q x) : either A B x :=
  Or.imp (s.left _) (s.right _) h
theorem in_left (h : either P Q x) (a : A x) : P x :=
  Or.elim h id (fun q => (s.shared _ a (s.right _ q)).1)
theorem in_right (h : either P Q x) (b : B x) : Q x :=
  s.flip.in_left (Or.symm h) b

theorem sound (h : merge E A B P Q x y) : Walk E (either A B) x y := by
  induction h with
  | point p => exact .point (s.ports p)
  | step _ _ e =>
    rcases e with l|r
    · exact l.2.2.include (fun _ a => .inl a)
    exact r.2.2.include (fun _ b => .inr b)
  | rev _ t => exact t.rev
  | join _ _ l r => exact l.join r

def localPath (E : X → X → Prop) (A B : X → Prop) (x y : X) :=
  Walk E A x y ∨ Walk E B x y

theorem short (l : either P Q x) (r : either P Q y) (t : localPath E A B x y) :
    merge E A B P Q x y := by
  refine .step l r ?_
  rcases t with h|h
  · exact .inl ⟨s.in_left l h.ends.1,s.in_left r h.ends.2,h⟩
  exact .inr ⟨s.in_right l h.ends.1,s.in_right r h.ends.2,h⟩

theorem advance {z : X} (m : either P Q x)
    (l : localPath E A B x y) (r : localPath E A B y z) :
    ∃ a, merge E A B P Q x a ∧ localPath E A B a z := by
  by_cases b : either P Q y
  · exact ⟨y,s.short m b l,r⟩
  refine ⟨x,.point m,?_⟩
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (l.join r)
  · exact False.elim (b (.inl (s.shared y l.ends.2 r.ends.1).1))
  · exact False.elim (b (.inl (s.shared y r.ends.1 l.ends.2).1))
  exact .inr (l.join r)

theorem compress (h : Walk E (either A B) x y) :
    ∀ u v, (x=u ∧ y=v ∨ y=u ∧ x=v) → ∀ start, either P Q start → localPath E A B start u →
      ∃ a, merge E A B P Q start a ∧ localPath E A B a v := by
  induction h with
  | point a =>
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) z m t <;> exact ⟨_,.point m,t⟩
  | step a b e =>
    have m : localPath E A B _ _ := (s.localEdge _ _ a b e).imp
      (fun g => .step g.1 g.2 e) (fun g => .step g.1 g.2 e)
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) z n t
    · exact s.advance n t m
    exact s.advance n t (Or.imp Walk.rev Walk.rev m)
  | rev _ ih => exact fun u v e => ih u v e.symm
  | join _ _ i j =>
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) z m t
    · obtain ⟨a,h,g⟩ := i _ _ (.inl ⟨rfl,rfl⟩) z m t
      obtain ⟨b,k,q⟩ := j _ _ (.inl ⟨rfl,rfl⟩) a h.ends.2 g
      exact ⟨_,h.join k,q⟩
    obtain ⟨a,h,g⟩ := j _ _ (.inr ⟨rfl,rfl⟩) z m t
    obtain ⟨b,k,q⟩ := i _ _ (.inr ⟨rfl,rfl⟩) a h.ends.2 g
    exact ⟨_,h.join k,q⟩

theorem exact_merge (l : either P Q x) (r : either P Q y) :
    merge E A B P Q x y ↔ Walk E (either A B) x y := by
  refine ⟨s.sound,fun h => ?_⟩
  obtain ⟨a,m,t⟩ := s.compress h _ _ (.inl ⟨rfl,rfl⟩) x l
    (Or.imp Walk.point Walk.point (s.ports l))
  exact m.join (s.short m.ends.2 r t)

theorem isolated (a : sealedAt E A P x) (h : Walk E (either A B) x y) :
    sealedAt E A P y ∧ Walk E A x y := by
  have lift {u v} (w : Walk E A u v) (k : sealedAt E A P u) : sealedAt E A P v :=
    ⟨w.ends.2,fun p b r => k.2 p b (w.join r)⟩
  have aux {i j} (t : Walk E (either A B) i j) :
      (sealedAt E A P i → Walk E A i j) ∧ (sealedAt E A P j → Walk E A j i) := by
    induction t with
    | point _ => exact ⟨fun g => .point g.1,fun g => .point g.1⟩
    | step l r e =>
      rcases s.localEdge _ _ l r e with ⟨u,v⟩|⟨u,v⟩
      · exact ⟨fun _ => .step u v e,fun _ => (.step u v e : Walk E A _ _).rev⟩
      exact ⟨fun g => False.elim (g.2 _ (s.shared _ g.1 u).1 (.point g.1)),
        fun g => False.elim (g.2 _ (s.shared _ g.1 v).1 (.point g.1))⟩
    | rev _ ih => exact ih.symm
    | join _ _ i j =>
      exact ⟨fun g => (i.1 g).join (j.1 (lift (i.1 g) g)),
        fun g => (j.2 g).join (i.2 (lift (j.2 g) g))⟩
  exact ⟨lift ((aux h).1 a) a,(aux h).1 a⟩

theorem sealed_away (a : sealedAt E A P x) : ¬ B x ∧ ¬ either P Q x :=
  ⟨fun b => a.2 _ (s.shared _ a.1 b).1 (.point a.1),
    fun m => a.2 _ (s.in_left m a.1) (.point a.1)⟩

theorem persists (o : ∀ x, O x → either P Q x) (a : sealedAt E A P x) :
    sealedAt E (either A B) O x :=
  ⟨.inl a.1,fun y b h => (s.sealed_away (s.isolated a h).1).2 (o y b)⟩

theorem lost_exact (o : ∀ x, O x → either P Q x) :
    lost E A B P Q O x ↔ either P Q x ∧ sealedAt E (either A B) O x := by
  constructor
  · intro h
    exact ⟨h.1,s.ports h.1,fun y a r => h.2 _ a ((s.exact_merge h.1 (o _ a)).mpr r)⟩
  intro h
  exact ⟨h.1,fun _ a r => h.2.2 _ a (s.sound r)⟩

theorem merge_count (o : ∀ x, O x → either P Q x) {i j n : Nat}
    (a : Count (sealedAt E A P) (Walk E A) i)
    (b : Count (sealedAt E B Q) (Walk E B) j)
    (d : Count (lost E A B P Q O) (merge E A B P Q) n) :
    Count (sealedAt E (either A B) O) (Walk E (either A B)) (i+j+n) := by
  obtain ⟨U,u,rfl⟩ := a; obtain ⟨V,v,rfl⟩ := b; obtain ⟨W,w,rfl⟩ := d
  have mid (x) (h : sealedAt E (either A B) O x) (p) (m : either P Q p)
      (t : Walk E (either A B) x p) : ∃ y ∈ W, Walk E (either A B) x y := by
    have g := (s.lost_exact (x:=p) o).mpr ⟨m,t.ends.2,fun y b c => h.2 _ b (t.join c)⟩
    obtain ⟨y,r,l⟩ := w.covers _ g
    exact ⟨y,r,t.join (s.sound l)⟩
  have swap {x y} (h : Walk E (either A B) x y) : Walk E (either B A) x y :=
    h.include (fun _ k => Or.symm k)
  refine ⟨U++V++W,⟨?_,?_,?_⟩,by simp [Nat.add_assoc]⟩
  · intro x h
    rcases List.mem_append.mp h with a|a
    · rcases List.mem_append.mp a with g|g
      · exact s.persists o (u.inside _ g)
      have t := s.flip.persists (fun x h => Or.symm (o x h)) (v.inside _ g)
      exact ⟨Or.symm t.1,fun y m k => t.2 _ m (swap k)⟩
    exact ((s.lost_exact o).mp (w.inside _ a)).2
  · intro x h
    by_cases g : ∃ p, either P Q p ∧ Walk E (either A B) x p
    · obtain ⟨p,m,t⟩ := g
      obtain ⟨y,l,k⟩ := mid x h p m t
      exact ⟨y,by simp [l],k⟩
    rcases h.1 with l|r
    · obtain ⟨y,m,k⟩ := u.covers x ⟨l,fun p a t => g ⟨p,.inl a,t.include (fun _ h => .inl h)⟩⟩
      exact ⟨y,by simp [m],k.include (fun _ a => .inl a)⟩
    obtain ⟨y,m,k⟩ := v.covers x ⟨r,fun p a t => g ⟨p,.inr a,t.include (fun _ h => .inr h)⟩⟩
    exact ⟨y,by simp [m],k.include (fun _ a => .inr a)⟩
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact u.distinct.imp_of_mem fun l _ ne h => ne (s.isolated (u.inside _ l) h).2
  · exact v.distinct.imp_of_mem fun l _ ne h => ne (s.flip.isolated (v.inside _ l) (swap h)).2
  · intro x l y r h
    exact (s.sealed_away (s.isolated (u.inside _ l) h).1).1 (v.inside _ r).1
  · exact w.distinct.imp_of_mem fun l r ne h =>
      ne ((s.exact_merge (w.inside _ l).1 (w.inside _ r).1).mpr h)
  intro x l y r h
  rcases List.mem_append.mp l with g|g
  · exact (s.sealed_away (s.isolated (u.inside _ g) h).1).2 (w.inside _ r).1
  exact (s.flip.sealed_away (s.flip.isolated (v.inside _ g) (swap h)).1).2
    (Or.symm (w.inside _ r).1)

end Cut
end Wiring.Summary

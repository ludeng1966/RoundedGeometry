import Walk
namespace Wiring

variable {X Y : Type} {S T : X → Prop} {R E : X → X → Prop}
variable {U : Y → Prop} {Q : Y → Y → Prop} {n m : Nat}

/-- A component is represented once, regardless of the size or finiteness
of its point set. This works for a finite graph and for the continuous sets. -/
structure Reps (S : X → Prop) (R : X → X → Prop) (L : List X) : Prop where
  inside : ∀ x ∈ L, S x
  covers : ∀ x, S x → ∃ y ∈ L, R x y
  distinct : L.Pairwise (fun x y => ¬ R x y)

def Count (S : X → Prop) (R : X → X → Prop) (n : Nat) :=
  ∃ L : List X, Reps S R L ∧ L.length = n

def FiniteOn (S : X → Prop) := ∃ L : List X, ∀ x, S x → x ∈ L

structure Classes (S : X → Prop) (R : X → X → Prop) : Prop where
  refl : ∀ x, S x → R x x
  flip : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z

theorem walkClasses (E : X → X → Prop) (S : X → Prop) : Classes S (Walk E S) :=
  ⟨fun _ h => .point h,fun h => h.rev,fun h k => h.join k⟩

theorem FiniteOn.sub (finite : FiniteOn S) (h : ∀ x, T x → S x) : FiniteOn T := by
  obtain ⟨L,b⟩ := finite
  exact ⟨L,fun x tx => b x (h x tx)⟩

theorem FiniteOn.enumerate (finite : FiniteOn S) (c : Classes S R) : ∃ L, Reps S R L := by
  obtain ⟨A,all⟩ := finite
  have aux (L : List X) : ∃ B : List X, (∀ x ∈ B, S x) ∧
      B.Pairwise (fun x y => ¬ R x y) ∧ ∀ x ∈ L, S x → ∃ y ∈ B, R x y := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons x xs ih =>
      obtain ⟨B,b,i,k⟩ := ih
      by_cases new : S x ∧ ∀ y ∈ B, ¬ R x y
      · refine ⟨x::B,?_,List.pairwise_cons.mpr ⟨new.2,i⟩,?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact new.1
          exact b _ hy
        intro y hy sy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨y,by simp,c.refl _ sy⟩
        obtain ⟨z,hz,g⟩ := k y hy sy
        exact ⟨z,List.mem_cons_of_mem _ hz,g⟩
      refine ⟨B,b,i,?_⟩
      intro y hy sy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Classical.byContradiction fun no => new ⟨sy,fun z hz e => no ⟨z,hz,e⟩⟩
      exact k y hy sy
  obtain ⟨L,v,d,g⟩ := aux A
  exact ⟨L,v,fun x sx => g x (all x sx) sx,d⟩

private theorem count_bound (c : Classes S R) {A B : List X}
    (a : A.Pairwise (fun x y => ¬ R x y)) (b : ∀ x ∈ A, ∃ y ∈ B, R x y) :
    A.length ≤ B.length := by
  classical
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,r⟩ := b x (by simp)
    obtain ⟨sep,m⟩ := List.pairwise_cons.mp a
    have smaller : xs.length ≤ (B.erase y).length := by
      apply ih m
      intro z hz
      obtain ⟨w,hw,h⟩ := b z (List.mem_cons_of_mem _ hz)
      have ne : w ≠ y := by
        rintro rfl
        exact sep z hz (c.trans r (c.flip h))
      exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,h⟩
    rw [List.length_erase_of_mem hy] at smaller
    have := List.length_pos_of_mem hy
    rw [List.length_cons]
    omega

theorem Count.unique (c : Classes S R) (h : Count S R n) (k : Count S R m) : n = m := by
  obtain ⟨A,a,rfl⟩ := h
  obtain ⟨B,b,rfl⟩ := k
  exact Nat.le_antisymm (count_bound c a.distinct (fun x hx => b.covers _ (a.inside x hx)))
    (count_bound c b.distinct (fun x hx => a.covers _ (b.inside x hx)))

theorem Count.transport (h : Count S R n) (c : Classes U Q) (f : X → Y)
    (inside : ∀ x, S x → U (f x))
    (exactly : ∀ x y, S x → S y → (Q (f x) (f y) ↔ R x y))
    (onto : ∀ z, U z → ∃ x, S x ∧ Q z (f x)) : Count U Q n := by
  obtain ⟨L,r,rfl⟩ := h
  refine ⟨L.map f,⟨?_,?_,?_⟩,by simp⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact inside x (r.inside _ hx)
  · intro z hz
    obtain ⟨x,sx,g⟩ := onto z hz
    obtain ⟨y,hy,m⟩ := r.covers x sx
    exact ⟨f y,List.mem_map.mpr ⟨y,hy,rfl⟩,c.trans g
      ((exactly _ _ sx (r.inside _ hy)).mpr m)⟩
  apply List.pairwise_map.mpr
  exact r.distinct.imp_of_mem fun a b no h => no
    ((exactly _ _ (r.inside _ a) (r.inside _ b)).mp h)

end Wiring

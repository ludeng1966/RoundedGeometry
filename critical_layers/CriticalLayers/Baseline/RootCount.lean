import ComponentCount
import EightRows
namespace Wiring
variable {X : Type} {S B U : X → Prop} {E : X → X → Prop} {p q : X} {n m : Nat}

def Unite (S B : X → Prop) (x : X) := S x ∨ B x

theorem Walk.trap (path : Walk E U p q) (start : S p)
    (closed : ∀ x y, S x → U y → (E x y ∨ E y x) → S y) : Walk E S p q := by
  have both {x y : X} (h : Walk E U x y) :
      (S x → Walk E S x y) ∧ (S y → Walk E S y x) := by
    induction h with
    | point => exact ⟨fun a => .point a,fun a => .point a⟩
    | step a b e =>
      exact ⟨fun k => .step k (closed _ _ k b (.inl e)) e,
        fun k => .rev (.step (closed _ _ k a (.inr e)) k e)⟩
    | rev _ h => exact h.symm
    | join _ _ a b =>
      exact ⟨fun k => (a.1 k).join (b.1 (a.1 k).ends.2),
        fun k => (b.2 k).join (a.2 (b.2 k).ends.2)⟩
  exact (both path).1 start

/-- Components apart from either terminal. These include every isolated
fragment of a broken wire and every disconnected inactive subtree. -/
def Away (E : X → X → Prop) (S : X → Prop) (p q x : X) :=
  S x ∧ ¬ Walk E S x p ∧ ¬ Walk E S x q

/-- The surgery calculation. The local condition concerns *single-edge*
contacts only. Proving it for actual rows is separate from the count. -/
theorem add_band (finite : FiniteOn S)
    (hp : S p) (hq : S q) (bp : B p) (bq : B q)
    (conn : ∀ x, B x → Walk E B x p)
    (contact : ∀ x y, S x → B y → (x = y ∨ E x y ∨ E y x) →
      Walk E S x p ∨ Walk E S x q) :
    ∃ k, Count (Unite S B) (Walk E (Unite S B)) (k+1) ∧
      (Walk E S p q → Count S (Walk E S) (k+1)) ∧
      (¬ Walk E S p q → Count S (Walk E S) (k+2)) := by
  let A := Away E S p q
  have persist (x y : X) (a : A x) (w : Walk E S x y) : A y :=
    ⟨w.ends.2,fun m => a.2.1 (w.join m),fun m => a.2.2 (w.join m)⟩
  have untouched {x y} (a : A x) (w : Walk E (Unite S B) x y) : Walk E S x y := by
    have k := w.trap a (by
      intro u v au uv e
      rcases uv with s|b
      · rcases e with e|e
        · exact persist _ _ au (.step au.1 s e)
        exact persist _ _ au (.rev (.step s au.1 e))
      exact False.elim ((contact _ _ au.1 b (.inr e)).elim au.2.1 au.2.2))
    exact k.include (fun _ h => h.1)
  have sub : FiniteOn A := finite.sub fun _ h => h.1
  obtain ⟨L,r⟩ := sub.enumerate (R:=Walk E S) ⟨fun _ h => .point h.1,
    fun h => h.rev,fun h k => h.join k⟩
  have oldp : ∀ z ∈ L, ¬ Walk E S p z := fun z hz a => (r.inside z hz).2.1 a.rev
  have oldq : ∀ z ∈ L, ¬ Walk E S q z := fun z hz a => (r.inside z hz).2.2 a.rev
  have main (x : X) (sx : S x) : Walk E S x p ∨ Walk E S x q ∨ ∃ y ∈ L, Walk E S x y := by
    by_cases a : Walk E S x p
    · exact .inl a
    by_cases b : Walk E S x q
    · exact .inr (.inl b)
    exact .inr (.inr (r.covers _ ⟨sx,a,b⟩))
  have addS {x y} (h : Walk E S x y) : Walk E (Unite S B) x y := h.include fun _ z => .inl z
  have addB {x y} (h : Walk E B x y) : Walk E (Unite S B) x y := h.include fun _ z => .inr z
  refine ⟨L.length,⟨p::L,⟨?_,?_,?_⟩,by simp⟩,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact .inl hp
    exact .inl (r.inside _ hz).1
  · intro x h
    rcases h with sx|bx
    · rcases main _ sx with a|a|⟨y,hy,k⟩
      · exact ⟨p,by simp,addS a⟩
      · exact ⟨p,by simp,(addS a).join (addB (conn _ bq))⟩
      exact ⟨y,by simp [hy],addS k⟩
    exact ⟨p,by simp,addB (conn _ bx)⟩
  · exact List.pairwise_cons.mpr
      ⟨fun z hz a => oldp _ hz (untouched (r.inside _ hz) a.rev).rev,
       r.distinct.imp_of_mem (fun h _ no a => no (untouched (r.inside _ h) a))⟩
  · intro pq
    refine ⟨p::L,⟨?_,?_,List.pairwise_cons.mpr ⟨oldp,r.distinct⟩⟩,by simp⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hp
      exact (r.inside _ hz).1
    intro x sx
    rcases main _ sx with a|a|⟨y,hy,k⟩
    · exact ⟨p,by simp,a⟩
    · exact ⟨p,by simp,a.join pq.rev⟩
    exact ⟨y,by simp [hy],k⟩
  intro no
  refine ⟨p::q::L,⟨?_,?_,?_⟩,by simp⟩
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|hz
    · exact hp
    · exact hq
    exact (r.inside _ hz).1
  · intro x sx
    rcases main _ sx with a|a|⟨y,hy,k⟩
    · exact ⟨p,by simp,a⟩
    · exact ⟨q,by simp,a⟩
    exact ⟨y,by simp [hy],k⟩
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨oldq,r.distinct⟩⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact no
  exact oldp _ hz

theorem separated_sum (a : Count S (Walk E S) n) (b : Count B (Walk E B) m)
    (sep : ∀ x y, S x → B y → ¬(x = y ∨ E x y ∨ E y x)) :
    Count (Unite S B) (Walk E (Unite S B)) (n+m) := by
  obtain ⟨L,h,rfl⟩ := a
  obtain ⟨R,k,rfl⟩ := b
  have left {x y} (s : S x) (w : Walk E (Unite S B) x y) : Walk E S x y :=
    w.trap s (fun i j si u e => u.elim id (fun bj => False.elim (sep _ _ si bj (.inr e))))
  have right {x y} (s : B x) (w : Walk E (Unite S B) x y) : Walk E B x y :=
    w.trap s (fun i j bi u e => u.elim (fun sj =>
      False.elim (sep _ _ sj bi (.inr e.symm))) id)
  refine ⟨L++R,⟨?_,?_,?_⟩,List.length_append⟩
  · intro x hx
    exact (List.mem_append.mp hx).imp (h.inside _) (k.inside _)
  · intro x hx
    rcases hx with sx|bx
    · obtain ⟨y,hy,w⟩ := h.covers _ sx
      exact ⟨y,List.mem_append.mpr (.inl hy),w.include fun _ v => .inl v⟩
    obtain ⟨y,hy,w⟩ := k.covers _ bx
    exact ⟨y,List.mem_append.mpr (.inr hy),w.include fun _ v => .inr v⟩
  exact List.pairwise_append.mpr
    ⟨h.distinct.imp_of_mem (fun hx _ no w => no (left (h.inside _ hx) w)),
     k.distinct.imp_of_mem (fun hx _ no w => no (right (k.inside _ hx) w)),
     fun _ hx _ hy w => sep _ _ (left (h.inside _ hx) w).ends.2 (k.inside _ hy) (.inl rfl)⟩

end Wiring

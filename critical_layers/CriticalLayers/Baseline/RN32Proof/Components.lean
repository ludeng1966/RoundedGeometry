import GeometryCore.Paths
import RN32Proof.PortMonoid
namespace RN
namespace Space
variable {X : Type} (T : Space X)
def unionOf (B : Nat → X → Prop) (n : Nat) (x : X) := ∃ i, i < n ∧ B i x
def hits (B : Nat → X → Prop) (n i j : Nat) :=
  i < n ∧ j < n ∧ ∃ x, B i x ∧ T.closure (B j) x

theorem avoid (B : Nat → X → Prop) (x : X) (n : Nat) :
    ∃ U, T.nh x U ∧ ∀ y, U y → ∀ i, i < n → B i y → T.closure (B i) x := by
  classical
  induction n with
  | zero => exact ⟨_,T.all x,by intros; omega⟩
  | succ n ih =>
    obtain ⟨U,hu,h⟩ := ih
    by_cases c : T.closure (B n) x
    · refine ⟨U,hu,?_⟩
      intro y hy i a b
      by_cases e : i = n
      · exact e ▸ c
      · exact h y hy i (by omega) b
    · unfold closure at c
      have miss : ∃ V, T.nh x V ∧ ¬ ∃ y, V y ∧ B n y := by
        apply Classical.byContradiction
        intro e
        exact c fun V hv => Classical.byContradiction fun m => e ⟨V,hv,m⟩
      obtain ⟨V,hv,hv'⟩ := miss
      refine ⟨_,T.inter x U V hu hv,?_⟩
      rintro y ⟨u,v⟩ i a b
      by_cases e : i = n
      · subst i; exact False.elim (hv' ⟨y,v,b⟩)
      · exact h y u i (by omega) b

theorem component_iff (B : Nat → X → Prop) (n : Nat)
    (connected : ∀ i, i < n → ∀ x y, B i x → B i y → T.component (B i) x y)
    {i j : Nat} (hi : i < n) (hj : j < n) {x y : X} (hx : B i x) (hy : B j y) :
    T.component (unionOf B n) x y ↔ Walk (T.hits B n) i j := by
  classical
  rw [← reach_walk]
  constructor
  · intro h f hf
    let pick (z : X) := if a : unionOf B n z then Classical.choose a else 0
    have hp (z : X) (a : unionOf B n z) : pick z < n ∧ B (pick z) z := by
      simp only [pick,dite_eq_left a]; exact Classical.choose_spec a
    have eq (z : X) (k : Nat) (hk : k < n) (hz : B k z) : f (pick z) = f k := by
      obtain ⟨a,b⟩ := hp z ⟨k,hk,hz⟩
      exact hf _ _ ⟨a,hk,z,b,fun U u => ⟨z,T.centre _ _ u,hz⟩⟩
    refine (eq x i hi hx).symm.trans (Eq.trans (h (fun z => f (pick z)) ?_) (eq y j hj hy))
    intro z hz
    obtain ⟨u,v⟩ := hp z hz
    obtain ⟨U,hu,avoidance⟩ := T.avoid B z n
    refine ⟨U,hu,?_⟩
    intro t ht hst
    obtain ⟨a,b⟩ := hp t hst
    exact (hf _ _ ⟨u,a,z,v,avoidance t ht _ a b⟩).symm
  · intro h f hf
    let pick (k : Nat) := if a : ∃ z, B k z then Classical.choose a else x
    have eq (k : Nat) (hk : k < n) (z : X) (hz : B k z) : f (pick k) = f z := by
      have a : ∃ t, B k t := ⟨z,hz⟩
      have b : B k (pick k) := by simp only [pick,dite_eq_left a]; exact Classical.choose_spec a
      apply connected k hk _ _ b hz f
      intro t ht
      obtain ⟨U,u,v⟩ := hf t ⟨k,hk,ht⟩
      exact ⟨U,u,fun w hw bw => v w hw ⟨k,hk,bw⟩⟩
    refine (eq i hi x hx).symm.trans (Eq.trans (h (fun k => f (pick k)) ?_) (eq j hj y hy))
    rintro k r ⟨a,b,z,hz,c⟩
    obtain ⟨U,u,v⟩ := hf z ⟨k,a,hz⟩
    obtain ⟨t,ht,bt⟩ := c U u
    exact (eq k a z hz).trans ((v t ht ⟨r,b,bt⟩).symm.trans (eq r b t bt).symm)
end Space
end RN

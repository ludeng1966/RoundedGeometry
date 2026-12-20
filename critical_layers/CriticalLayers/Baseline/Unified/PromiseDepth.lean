import RN32Proof.Flood

/-! The usual bounded-reachability recurrence from the polynomial-space
upper bound. Squaring is a proposition on vertices, so no array of
visited nodes is assumed to be available to an implementation. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper


variable {A : Type} {V : List A} {E : A → A → Bool}
variable {x y z : A} {n d : Nat}

inductive Chain (V : List A) (E : A → A → Bool) : Nat → A → A → Prop where
  | nil {x : A} : x ∈ V → Chain V E 0 x x
  | step {x y z : A} {n : Nat} : Chain V E n x y → z ∈ V → E y z = true → Chain V E (n+1) x z

theorem Chain.ends (h : Chain V E n x y) : x ∈ V ∧ y ∈ V := by
  induction h with
  | nil u => exact ⟨u,u⟩
  | step _ v _ ih => exact ⟨ih.1,v⟩

theorem Chain.bisect (h : Chain V E n x y) (b : n ≤ d+d) :
    ∃ z ∈ V, (∃ i, i ≤ d ∧ Chain V E i x z) ∧ (∃ j, j ≤ d ∧ Chain V E j z y) := by
  have aux {n : Nat} {p} (a : Chain V E n x p) :
      ∃ r ∈ V, (∃ i, i ≤ d ∧ Chain V E i x r) ∧ Chain V E (n-d) r p := by
    clear h b
    induction a with
    | nil m => rw [Nat.zero_sub]; exact ⟨_,m,⟨0,by omega,.nil m⟩,.nil m⟩
    | @step l r s i t m e ih =>
      by_cases small : i < d
      · rw [show i+1-d=0 by omega]
        exact ⟨_,m,⟨i+1,by omega,.step t m e⟩,.nil m⟩
      obtain ⟨u,hu,j,c⟩ := ih
      rw [show i+1-d=i-d+1 by omega]
      exact ⟨u,hu,j,.step c m e⟩
  obtain ⟨u,v,a,c⟩ := aux h
  exact ⟨u,v,a,n-d,by omega,c⟩

def Sq (V : List A) (E : A → A → Bool) : Nat → A → A → Prop
  | 0, x,y => x ∈ V ∧ y ∈ V ∧ (x=y ∨ E x y=true)
  | n+1, x,y => ∃ z ∈ V, Sq V E n x z ∧ Sq V E n z y

theorem Chain.squared (h : Chain V E n x y) (b : n ≤ 2^d) : Sq V E d x y := by
  induction d generalizing x y n with
  | zero =>
    rw [Sq]
    refine ⟨h.ends.1,h.ends.2,?_⟩
    cases h with
    | nil => exact .inl rfl
    | @step _ _ _ i t _ e =>
      have z : i=0 := by rw [Nat.pow_zero] at b; omega
      subst i
      cases t; exact .inr e
  | succ d ih =>
    rw [Nat.pow_succ] at b
    obtain ⟨r,m,⟨_,a,u⟩,⟨_,c,v⟩⟩ := h.bisect (d:=2^d) (by omega)
    rw [Sq]
    exact ⟨r,m,ih u a,ih v c⟩

theorem Sq.sound {R : A → A → Prop} (h : Sq V E d x y)
    (refl : ∀ a ∈ V, R a a)
    (edge : ∀ a ∈ V, ∀ b ∈ V, E a b=true → R a b)
    (trans : ∀ {a b c}, R a b → R b c → R a c) : R x y := by
  induction d generalizing x y with
  | zero =>
    rw [Sq] at h
    rcases h with ⟨u,v,rfl|e⟩
    · exact refl _ u
    exact edge _ u _ v e
  | succ d ih =>
    rw [Sq] at h
    obtain ⟨_,_,a,b⟩ := h
    exact trans (ih a) (ih b)

def Near (V : List A) (E : A → A → Bool) (x : A) (d : Nat) (y : A) :=
  ∃ n, n ≤ d ∧ Chain V E n x y

theorem flood_bound (seen todo : List A)
    (m : ∀ u ∈ todo, u ∈ V) (a : ∀ u ∈ seen, Near V E x d u)
    (h : y ∈ Flood.visit E n seen todo) : Near V E x (d+n) y := by
  induction n generalizing d seen todo with
  | zero => exact a y h
  | succ n ih =>
    simp only [Flood.visit] at h
    split at h
    · obtain ⟨i,b,c⟩ := a y h
      exact ⟨i,by omega,c⟩
    rw [show d+(n+1)=d+1+n by omega]
    refine ih _ _ (fun u t => m u (List.mem_filter.mp t).1) ?_ h
    intro u v
    rcases List.mem_append.mp v with g|g
    · obtain ⟨w,e⟩ := List.mem_filter.mp g
      obtain ⟨z,l,k⟩ := List.any_eq_true.mp e
      obtain ⟨i,b,c⟩ := a _ l
      exact ⟨i+1,by omega,.step c (m _ w) k⟩
    obtain ⟨i,b,c⟩ := a _ g
    exact ⟨i,by omega,c⟩

theorem flood_sq (h : y ∈ Flood.visit E V.length [x] V) (m : x ∈ V)
    (size : V.length ≤ 2^d) : Sq V E d x y := by
  have g : ∀ u ∈ [x], Near V E x 0 u := by
    intro u v
    rw [List.mem_singleton.mp v]
    exact ⟨0,Nat.le_refl _,.nil m⟩
  obtain ⟨n,b,t⟩ := flood_bound [x] V (fun _ a => a) g h
  exact t.squared (by omega)

end Upper

end Endpoint
end Rails
end Unified

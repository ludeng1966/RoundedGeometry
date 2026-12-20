namespace Wiring
variable {X Y : Type}

/-- Undirected walks in the induced subgraph. Isolated accessible vertices
are included. There are no paths with absent endpoints. -/
inductive Walk (E : X → X → Prop) (S : X → Prop) : X → X → Prop where
  | point {x} : S x → Walk E S x x
  | step {x y} : S x → S y → E x y → Walk E S x y
  | rev {x y} : Walk E S x y → Walk E S y x
  | join {x y z} : Walk E S x y → Walk E S y z → Walk E S x z

variable {E F : X → X → Prop} {S T : X → Prop} {x y z : X}

theorem Walk.ends (h : Walk E S x y) : S x ∧ S y := by
  induction h with
  | point s => exact ⟨s,s⟩
  | step a b _ => exact ⟨a,b⟩
  | rev _ u => exact u.symm
  | join _ _ u v => exact ⟨u.1,v.2⟩

theorem Walk.map {G : Y → Y → Prop} {U : Y → Prop} (h : Walk E S x y) (f : X → Y)
    (on : ∀ a, S a → U (f a))
    (edge : ∀ a b, S a → S b → E a b → Walk G U (f a) (f b)) :
    Walk G U (f x) (f y) := by
  induction h with
  | point s => exact .point (on _ s)
  | step a b e => exact edge _ _ a b e
  | rev _ u => exact u.rev
  | join _ _ u v => exact u.join v

theorem Walk.mono (h : Walk E S x y) (sub : ∀ a, S a → T a)
    (edge : ∀ a b, E a b → F a b) : Walk F T x y :=
  h.map id sub fun a b sa sb e => .step (sub a sa) (sub b sb) (edge _ _ e)

theorem Walk.include (h : Walk E S x y) (sub : ∀ a, S a → T a) :
    Walk E T x y := h.mono sub (fun _ _ e => e)

theorem Walk.refine (h : Walk E S x y)
    (edge : ∀ a b, S a → S b → E a b → Walk F S a b) :
    Walk F S x y := h.map id (fun _ a => a) edge

/-- A labelled cover need not have unique witnesses for occupied vertices.
All incident witnesses must agree, including at a vertex shared by two pieces. -/
theorem Walk.paint {C : Type} (h : Walk E S x y) (P : X → C → Prop)
    (existsC : ∀ a, S a → ∃ c, P a c)
    (same : ∀ a, S a → E a a)
    (contact : ∀ a b, S a → S b → E a b → ∀ c d, P a c → P b d → c = d) :
    ∀ c d, P x c → P y d → c = d := by
  induction h with
  | point s => exact contact _ _ s s (same _ s)
  | step a b e => exact contact _ _ a b e
  | rev _ u => exact fun _ _ a b => (u _ _ b a).symm
  | join a _ u v =>
    obtain ⟨e,p⟩ := existsC _ a.ends.2
    exact fun _ _ l r => (u _ _ l p).trans (v _ _ p r)

theorem Walk.const {C : Type} (h : Walk E S x y) (f : X → C)
    (edge : ∀ a b, S a → S b → E a b → f a = f b) : f x = f y := by
  induction h with
  | point => rfl
  | step a b e => exact edge _ _ a b e
  | rev _ u => exact u.symm
  | join _ _ u v => exact u.trans v

/-- Concatenate an arbitrary finite chain of integer slices in either order. -/
theorem intChain {R : X → X → Prop} (flip : ∀ {x y}, R x y → R y x)
    (trans : ∀ {x y z}, R x y → R y z → R x z) (f : Int → X)
    {l u a b : Int} (la : l ≤ a) (au : a ≤ u) (lb : l ≤ b) (bu : b ≤ u)
    (here : ∀ k, l ≤ k → k ≤ u → R (f k) (f k))
    (succ : ∀ k, l ≤ k → k < u → R (f k) (f (k+1))) : R (f a) (f b) := by
  have grow (m n : Int) (lm : l ≤ m) (mn : m ≤ n) (nu : n ≤ u) : R (f m) (f n) := by
    have aux (d : Nat) (h : m+d ≤ u) : R (f m) (f (m+d)) := by
      induction d with
      | zero => simpa using here m lm (by omega)
      | succ d ih =>
        rw [Int.natCast_succ,← Int.add_assoc]
        exact trans (ih (by omega)) (succ _ (by omega) (by omega))
    have := aux (n-m).toNat (by omega)
    rwa [show m+(↑(n-m).toNat) = n by omega] at this
  by_cases le : a ≤ b
  · exact grow a b la le bu
  exact flip (grow b a lb (by omega) au)

theorem Walk.chain (f : Int → X) {l u a b : Int}
    (la : l ≤ a) (au : a ≤ u) (lb : l ≤ b) (bu : b ≤ u)
    (occ : ∀ k, l ≤ k → k ≤ u → S (f k))
    (edge : ∀ k, l ≤ k → k < u → E (f k) (f (k+1))) :
    Walk E S (f a) (f b) :=
  intChain (fun h => h.rev) (fun h k => h.join k) f la au lb bu
    (fun k m n => .point (occ k m n))
    (fun k m n => .step (occ k m (by omega)) (occ _ (by omega) n) (edge k m n))

end Wiring

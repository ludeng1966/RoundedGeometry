import RN32Proof.Components
import RN32Proof.OrthotopeTopology
namespace RN
abbrev Point (d : Nat) := Fin d → Int
def Star (x y : Int) := x = y ∨ (x%2 = 1 ∧ x-1 ≤ y ∧ y ≤ x+1)
def starSpace (d : Nat) : Space (Point d) where
  nh x U := ∀ y : Point d, (∀ i, Star (x i) (y i)) → U y
  all _ _ _ := trivial
  inter _ _ _ a b y t := ⟨a y t,b y t⟩
  centre _ _ u := u _ (fun _ => .inl rfl)
variable {d : Nat}
def region (x : Box d) (p : Point d) := ∀ i, body (x i) (p i)
theorem star_closure (x : Box d) (hx : ∀ i, (x i).live) (p : Point d) :
    (starSpace d).closure (region x) p ↔ ∀ i, hull (x i) (p i) := by
  constructor
  · intro c i
    obtain ⟨y,t,u⟩ := c (fun z => ∀ j, Star (p j) (z j)) (fun _ h => h)
    have a := t i; have b := (u i).1
    unfold Star at a; unfold hull at *; omega
  · intro c U hU
    let y := fun i => max (2*(x i).a) (min (2*(x i).b) (p i))
    refine ⟨y,hU y ?_,?_⟩
    · intro i
      have a := c i; have b := hx i
      unfold hull at a; unfold Seg.live at b; unfold Star y; omega
    · intro i
      have b := hx i
      unfold Seg.live at b; unfold body hull y; omega

theorem true_contact (x y : Box d) (hx : ∀ i, (x i).live) (hy : ∀ i, (y i).live) :
    ((∃ p, region x p ∧ (starSpace d).closure (region y) p) ∨
      (∃ p, region y p ∧ (starSpace d).closure (region x) p)) ↔
    (∀ i, owns (x i) (y i)) ∨ (∀ i, owns (y i) (x i)) := by
  rw [← contact x y hx hy]
  simp only [star_closure y hy,star_closure x hx,region,meets,forall_and]

theorem const_interval (r : Seg) (g : Int → Nat)
    (stepG : ∀ u, body r u → body r (u+1) → g u = g (u+1)) (a b : Int)
    (ha : body r a) (hb : body r b) : g a = g b := by
  have aux (u v : Int) (hu : body r u) (hv : body r v) (uv : u ≤ v) : g u = g v := by
    have run (n : Nat) (hn : u+n ≤ v) : g u = g (u+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Int.natCast_succ,← Int.add_assoc]
        apply (ih (by omega)).trans
        apply stepG <;> unfold body hull at * <;> omega
    simpa only [show u + ((v-u).toNat : Int) = v by omega] using run (v-u).toNat (by omega)
  by_cases e : a ≤ b
  · exact aux a b ha hb e
  · exact (aux b a hb ha (by omega)).symm

theorem box_connected (x : Box d) (p q : Point d) (hp : region x p) (hq : region x q) :
    (starSpace d).component (region x) p q := by
  intro f hf
  have adj (a b : Point d) (ha : region x a) (hb : region x b)
      (e : ∀ i, Star (a i) (b i)) : f a = f b := by
    obtain ⟨_,u,v⟩ := hf a ha
    exact (v b (u b e) hb).symm
  let z := fun (n : Nat) (i : Fin d) => if i.val < n then q i else p i
  have run (n : Nat) (h : n ≤ d) : f p = f (z n) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      let k : Fin d := ⟨n,by omega⟩
      let y := fun (v : Int) (i : Fin d) => if i = k then v else z n i
      have inside (v) (hv : body (x k) v) : region x (y v) := by
        intro i; unfold y; split
        · subst i; exact hv
        · unfold z; split
          · exact hq i
          · exact hp i
      have unit (u : Int) (a : body (x k) u) (b : body (x k) (u+1)) :
          f (y u) = f (y (u+1)) := by
        by_cases e : u%2 = 1
        · apply adj _ _ (inside _ a) (inside _ b)
          intro i; unfold Star y; split <;> omega
        · symm; apply adj _ _ (inside _ b) (inside _ a)
          intro i; unfold Star y; split <;> omega
      have line := const_interval (x k) (fun v => f (y v)) unit _ _ (hp k) (hq k)
      have before : y (p k) = z n := by
        funext i; unfold y; split
        · subst i; simp [z,k]
        · rfl
      have after : y (q k) = z (n+1) := by
        funext i; unfold y z
        by_cases e : i = k
        · subst i; simp [k]
        · have ne : i.val ≠ n := fun a => e (Fin.ext a)
          rw [ite_eq_right e]; split <;> split <;> first | rfl | omega
      rw [before,after] at line
      exact (ih (by omega)).trans line
  have last : z d = q := by funext i; simp [z,i.isLt]
  simpa only [last] using run d (by omega)

theorem union_components (B : Nat → Box d) (n : Nat)
    {i j : Nat} (hi : i < n) (hj : j < n) {x y : Point d}
    (hx : region (B i) x) (hy : region (B j) y) :
    (starSpace d).component (Space.unionOf (fun k => region (B k)) n) x y ↔
      Walk ((starSpace d).hits (fun k => region (B k)) n) i j :=
  (starSpace d).component_iff _ _ (fun k _ => box_connected (B k)) hi hj hx hy
end RN

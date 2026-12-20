import RN32Proof.Segment
open Lean.Grind Std
namespace RN
variable {s : Stmt}
abbrev TickVector (s : Stmt) := Fin (Dim s) → Int
def pinMargin (s : Stmt) (n : Nat) : TickVector s := fun i => s.pts[n]![i.val]!
def sumMargin (a b : Int) := plus (q a + q b)
theorem monoMargin {a b c f : Int} (h : a ≤ c) (g : b ≤ f) : sumMargin a b ≤ sumMargin c f :=
  plus_mono (Int.add_le_add (q_monoD h) (q_monoD g))
def guardMargin (s : Stmt) (z : Fin (Dim s)) (x : TickVector s) :=
  (List.range s.words.size).any fun w => decide (∀ i : Fin (Dim s), i.val ≠ 0 →
    (s.words[w]![i.val-1]!).has (sumMargin (x i) (x z)) = true)
def enumMargin (a b : TickVector s) (g : TickVector s → Bool) : List (Fin (Dim s)) → TickVector s → Bool
  | [], x => g x
  | i::is, x => (List.range (b i - a i + 1).toNat).all fun n =>
    enumMargin a b g is (fun j => if j = i then a i + n else x j)
theorem enumOKMargin {a b u x : TickVector s} {g : TickVector s → Bool} {l : List (Fin (Dim s))}
    (h : enumMargin a b g l x) (bounds : ∀ i, a i ≤ u i ∧ u i ≤ b i)
    (same : ∀ i, i ∉ l → x i = u i) : g u := by
  induction l generalizing x with
  | nil =>
    have eq : x = u := funext fun i => same i (by simp)
    subst x; exact h
  | cons i l ih =>
    have := bounds i
    apply ih (List.all_eq_true.mp h (u i-a i).toNat (List.mem_range.mpr (by omega)))
    intro j hj
    split
    · subst j; omega
    · exact same j (by simp_all)
def enumCoverMargin (s : Stmt) (a b : TickVector s) :=
  if hd : 0 < s.axes.size then
    enumMargin a b (guardMargin s ⟨0,hd⟩) (List.finRange (Dim s)) a
  else false

namespace RankCover

def Inside (a b x : TickVector s) := ∀ i, a i ≤ x i ∧ x i ≤ b i

def Holds (s : Stmt) (z : Fin (Dim s)) (a b : TickVector s) :=
  ∀ x, Inside a b x → guardMargin s z x = true

/-- The reference search is exact also on an empty box. -/
theorem full_iff (z : Fin (Dim s)) (a b : TickVector s) :
    enumMargin a b (guardMargin s z) (List.finRange (Dim s)) a = true ↔ Holds s z a b := by
  refine ⟨fun h _ v => enumOKMargin h v (by simp),?_⟩
  intro all
  have aux (l : List (Fin (Dim s))) (x : TickVector s)
      (m : ∀ i, i ∉ l → a i ≤ x i ∧ x i ≤ b i) :
      enumMargin a b (guardMargin s z) l x = true := by
    induction l generalizing x with
    | nil => exact all x (fun i => m i (by simp))
    | cons i is ih =>
      apply List.all_eq_true.mpr
      intro n hn
      have hn' := List.mem_range.mp hn
      apply ih
      intro j hj
      split
      · subst j; omega
      next ne => exact m j (by simp [ne,hj])
  exact aux _ _ (by simp)

/-- Compare with an output rank wall without first computing the
rounded sum. The sentinel cases make the equality unconditional. -/
def beyond (x k : Int) : Bool :=
  if k < -top-1 then true else if top < k then false else
    let w := wall2 k
    decide (2*x > w ∨ (2*x = w ∧ k%2 ≠ 0))

theorem beyond_iff (x k : Int) : beyond x k = true ↔ k < plus x := by
  obtain ⟨l,h,m⟩ := plus_spec x
  unfold beyond
  split
  · exact iff_of_true rfl (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  simp only [decide_eq_true_eq]
  exact (m k (by omega) (by omega)).symm

def spans (s : Stmt) (z : Fin (Dim s)) (a b : TickVector s) :=
  (List.range s.words.size).any fun w =>
    (List.finRange (Dim s)).all fun i =>
      i.val == 0 ||
        let gate := s.words[w]![i.val-1]!
        beyond (q (a i) + q (a z)) (gate.a-1) &&
          !beyond (q (b i) + q (b z)) gate.b

theorem spans_iff (z : Fin (Dim s)) (a b : TickVector s) :
    spans s z a b = true ↔ ∃ w ∈ List.range s.words.size, ∀ i : Fin (Dim s), i.val ≠ 0 →
      (s.words[w]![i.val-1]!).a ≤ sumMargin (a i) (a z) ∧
      sumMargin (b i) (b z) ≤ (s.words[w]![i.val-1]!).b := by
  simp only [spans,List.any_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,
    beyond_iff,sumMargin]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [Ne,beyond_iff]
  omega

theorem spans_ok {z : Fin (Dim s)} {a b : TickVector s} (ok : spans s z a b = true) :
    Holds s z a b := by
  obtain ⟨w,m,h⟩ := (spans_iff z a b).mp ok
  intro x hx
  refine List.any_eq_true.mpr ⟨w,m,_root_.decide_eq_true ?_⟩
  intro i ne
  have := h i ne
  have := monoMargin (hx i).1 (hx z).1
  have := monoMargin (hx i).2 (hx z).2
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem spans_point (z : Fin (Dim s)) (a : TickVector s) :
    spans s z a a = guardMargin s z a := by
  apply Bool.eq_iff_iff.mpr
  simp only [spans_iff,guardMargin,List.any_eq_true,decide_eq_true_eq,Seg.has,Bool.and_eq_true]

def force (a : TickVector s) (i : Fin (Dim s)) (k : Int) : TickVector s :=
  fun j => if j = i then k else a j

/-- Try a one-word proof for the entire remaining product before
enumerating an axis. If no single word suffices, different slices may
still be covered by different words. -/
def walk (s : Stmt) (z : Fin (Dim s)) : List (Fin (Dim s)) → TickVector s → TickVector s → Bool
  | [], a, _ => spans s z a a
  | i::is, a, b =>
    spans s z a b || (List.range (b i-a i+1).toNat).all fun n =>
      let k := a i + n
      walk s z is (force a i k) (force b i k)

theorem walk_iff (z : Fin (Dim s)) (l : List (Fin (Dim s))) (a b : TickVector s)
    (fixed : ∀ i, i ∉ l → a i = b i) :
    walk s z l a b = true ↔ Holds s z a b := by
  induction l generalizing a b with
  | nil =>
    have eq := funext fun i => fixed i (by simp)
    subst b
    rw [walk,spans_point]
    refine ⟨fun ok x hx => ?_,fun ok => ok a (fun _ => by omega)⟩
    rwa [show x = a by funext i; have := hx i; omega]
  | cons i is ih =>
    have tail (k : Int) : ∀ j, j ∉ is → force a i k j = force b i k j := by
      intro j hj
      by_cases e : j=i
      · simp [force,e]
      simp only [force,e,ite_false,fixed j (by simp [e,hj])]
    rw [walk,Bool.or_eq_true,List.all_eq_true]
    constructor
    · rintro (one|all)
      · exact spans_ok one
      intro x hx
      have := hx i
      have t := all (x i-a i).toNat (List.mem_range.mpr (by omega))
      apply (ih _ _ (tail _)).mp t x
      intro j
      simp only [force,show a i + ((x i-a i).toNat:Int) = x i by omega]
      by_cases e : j=i
      · simp [e]
      simpa only [e,ite_false] using hx j
    intro ok
    right
    intro n hn
    have hn' := List.mem_range.mp hn
    apply (ih _ _ (tail _)).mpr
    intro x hx
    apply ok x
    intro j
    have v := hx j
    by_cases e : j=i
    · subst j; simp [force] at v; omega
    simpa only [force,e,ite_false] using v

end RankCover

def coverMargin (s : Stmt) (a b : TickVector s) :=
  if hd : 0 < s.axes.size then
    RankCover.walk s ⟨0,hd⟩ (List.finRange (Dim s)) a b
  else false

theorem cover_eq_enum (s : Stmt) (a b : TickVector s) :
    coverMargin s a b = enumCoverMargin s a b := by
  unfold coverMargin enumCoverMargin
  split
  · apply Bool.eq_iff_iff.mpr
    rw [RankCover.walk_iff _ _ _ _ (by simp),RankCover.full_iff]
  rfl

end RN

namespace RN.Flood
variable {X : Type}

def neighbour (edge : X → X → Bool) (seen : List X) (x : X) :=
  seen.any (fun y => edge y x)

/-- Saturate by layers. Repeated vertices are harmless. Fuel is the initial
length of the unseen list and decreases once per nonempty new layer. -/
def visit (edge : X → X → Bool) : Nat → List X → List X → List X
  | 0, seen, _ => seen
  | n+1, seen, todo =>
    let found := todo.filter (neighbour edge seen)
    if found.isEmpty then seen else
      visit edge n (found ++ seen) (todo.filter (fun x => !neighbour edge seen x))

private theorem split_count (p : X → Bool) (xs : List X) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    cases b : p x <;> simp [b] <;> omega

/-- Soundness for any invariant of propagation, inclusion of the seeds and
closure under every edge into the original list. -/
theorem visit_spec (edge : X → X → Bool) (P : X → Prop)
    (n : Nat) (seen todo : List X) (fuel : todo.length ≤ n)
    (start : ∀ x ∈ seen, P x)
    (step : ∀ y, P y → ∀ x ∈ todo, edge y x = true → P x) :
    let done := visit edge n seen todo
    (∀ x ∈ done, P x) ∧ (∀ x ∈ seen, x ∈ done) ∧
    ∀ y ∈ done, ∀ x ∈ todo, edge y x = true → x ∈ done := by
  induction n generalizing seen todo with
  | zero =>
    have eq : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨start,fun _ h => h,by simp [eq]⟩
  | succ n ih =>
    simp only [visit]
    let test := neighbour edge seen
    let fresh := todo.filter test
    let rest := todo.filter (fun x => !test x)
    split
    · rename_i stop
      refine ⟨start,fun _ h => h,?_⟩
      intro y hy x hx ex
      have m : x ∈ fresh := List.mem_filter.mpr ⟨hx,List.any_eq_true.mpr ⟨y,hy,ex⟩⟩
      have eq : fresh = [] := List.isEmpty_iff.mp stop
      simp [eq] at m
    rename_i keep
    have pos : 0 < fresh.length := List.length_pos_iff.mpr
      (fun h => keep (List.isEmpty_iff.mpr h))
    have cnt : fresh.length + rest.length = todo.length := split_count test todo
    have sub (x : X) (hx : x ∈ rest) : x ∈ todo := (List.mem_filter.mp hx).1
    have seeds : ∀ x ∈ fresh ++ seen, P x := by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨xt,found⟩ := List.mem_filter.mp h
        obtain ⟨y,hy,yx⟩ := List.any_eq_true.mp found
        exact step y (start y hy) x xt yx
      exact start x h
    obtain ⟨a,b,c⟩ := ih (fresh ++ seen) rest (by omega) seeds
      (fun y hy x hx => step y hy x (sub x hx))
    refine ⟨a,fun _ h => b _ (List.mem_append.mpr (.inr h)),?_⟩
    intro y hy x hx ex
    by_cases t : test x = true
    · exact b x (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,t⟩)))
    exact c y hy x (List.mem_filter.mpr ⟨hx,by simp [t]⟩) ex

end RN.Flood

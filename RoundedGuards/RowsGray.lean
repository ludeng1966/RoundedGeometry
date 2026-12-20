import RowsResults
namespace Wiring.Rows
abbrev Bits := Nat → Bool
def put (r : Nat) (b : Bool) (v : Bits) : Bits := fun i => if i=r then b else v i

/-- Fix all padding bits to true, the Gray value above the active word. -/
def cube : Nat → List Bits
  | 0 => [fun _ => true]
  | r+1 => (cube r).map (put r false) ++ (cube r).map (put r true)

def weight (r : Nat) (g : Bits → Nat) := ((cube r).map g).sum
def count (r : Nat) (p : Bits → Bool) := weight r (fun v => (p v).toNat)
theorem cube_length (r : Nat) : (cube r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

theorem cube_mem (r : Nat) (v : Bits) : v ∈ cube r ↔ ∀ i, r ≤ i → v i = true := by
  induction r generalizing v with
  | zero => simp [cube,funext_iff]
  | succ r ih =>
    rw [cube,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨x,a,rfl⟩|⟨x,a,rfl⟩) i b <;>
        simp [put,show i ≠ r by omega,(ih _).mp a i (by omega)]
    intro h
    let w := put r true v
    have m : w ∈ cube r := (ih _).mpr (by
      intro i a; unfold w put; split; rfl; exact h i (by omega))
    have e : put r (v r) w = v := by
      funext i; simp only [put,w]; split <;> simp_all
    cases t : v r
    · exact .inl ⟨w,m,by rw [t] at e; exact e⟩
    exact .inr ⟨w,m,by rw [t] at e; exact e⟩

theorem cube_unique (r : Nat) : (cube r).Nodup := by
  induction r with
  | zero => simp [cube]
  | succ r ih =>
    have d (t : Bool) : ((cube r).map (put r t)).Nodup := by
      apply List.pairwise_map.mpr
      apply ih.imp_of_mem
      intro a b u v h e
      apply h; funext i
      by_cases k : i=r
      · subst i; rw [(cube_mem _ _).mp u r (by omega),(cube_mem _ _).mp v r (by omega)]
      simpa [put,k] using congrFun e i
    rw [cube,List.nodup_append]
    refine ⟨d _,d _,?_⟩
    intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    have := congrFun e r; simp [put] at this

theorem gray_inj {r j k : Nat} (a : j < 2^r) (b : k < 2^r)
    (e : ∀ i, i < r → gray j i = gray k i) : j=k := by
  have go (u : Nat) (h : u ≤ r) : j/2^(r-u) = k/2^(r-u) := by
    induction u with
    | zero => simp [Nat.div_eq_of_lt a,Nat.div_eq_of_lt b]
    | succ u ih =>
      let i := r-(u+1)
      have d := ih (by omega)
      rw [show r-u = i+1 by unfold i; omega] at d
      have q : gray j i = true ↔ gray k i = true := by rw [e i (by unfold i; omega)]
      rw [gray_digit,gray_digit,d] at q
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at d
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at q
      change j/2^i = k/2^i
      omega
  simpa using go r (Nat.le_refl _)

theorem gray_perm (r : Nat) : ((List.range (2^r)).map gray).Perm (cube r) := by
  let A := (List.range (2^r)).map gray
  have nd : A.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp_of_mem fun {_ _} a b ne e =>
      ne (gray_inj (r:=r) (List.mem_range.mp a) (List.mem_range.mp b) (fun _ _ => congrFun e _))
  have sub : A ⊆ cube r := by
    intro x h
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp h
    apply (cube_mem _ _).mpr; intro i b
    have l := Nat.lt_of_lt_of_le (List.mem_range.mp a) (Nat.pow_le_pow_right (by decide) b)
    simp [gray,Nat.div_eq_of_lt l]
  apply (List.perm_ext_iff_of_nodup nd (cube_unique r)).mpr
  intro x; refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction; intro no
  have h' : x::A ⊆ cube r := by
    intro y a; rcases List.mem_cons.mp a with rfl|m
    · exact h
    exact sub m
  have := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset h'
  simp [A,cube_length] at this; omega

theorem gray_onto (r : Nat) (v : Bits) : ∃ j, j < 2^r ∧ ∀ i, i < r → gray j i = v i := by
  let x := fun i => if i < r then v i else true
  have m := (cube_mem r x).mpr (by intro i a; simp [x,show ¬i<r by omega])
  obtain ⟨j,h,e⟩ := List.mem_map.mp ((gray_perm r).mem_iff.mpr m)
  exact ⟨_,List.mem_range.mp h,fun i b => by rw [e]; simp [x,b]⟩

theorem sum_perm {A B : List Nat} (h : A.Perm B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem gray_weight (r : Nat) (g : Bits → Nat) :
    total (2^r) (fun j => g (gray j)) = weight r g := by
  simpa [total,weight,Function.comp_def] using sum_perm ((gray_perm r).map g)

theorem weight_step (r : Nat) (g : Bits → Nat) :
    weight (r+1) g = weight r (fun v => g (put r false v)) +
      weight r (fun v => g (put r true v)) := by
  simp [weight,cube,Function.comp_def,List.sum_append]
theorem weight_add (r : Nat) (g h : Bits → Nat) :
    weight r (fun v => g v + h v) = weight r g + weight r h := by
  induction r generalizing g h with
  | zero => simp [weight,cube]
  | succ r ih =>
    rw [weight_step,weight_step r g,weight_step r h,ih,ih]; omega
theorem weight_mul (r n : Nat) (g : Bits → Nat) :
    weight r (fun v => g v * n) = weight r g * n := by
  induction r generalizing g with
  | zero => simp [weight,cube]
  | succ r ih => rw [weight_step,weight_step r g,ih,ih,Nat.add_mul]
theorem ext_weight {r : Nat} {g h : Bits → Nat}
    (e : ∀ v, g v = h v) : weight r g = weight r h := by rw [funext e]

/-- A partial assignment is a table of allowed Boolean values. Its
cardinality takes two tests per bit and no enumeration of full words. -/
abbrev Mask := Nat → Bool → Bool
def matchesAll (p : Mask) (v : Bits) (r : Nat) :=
  (List.range r).all (fun i => p i (v i))
def choices (p : Mask) : Nat → Nat
  | 0 => 1
  | r+1 => choices p r * ((p r false).toNat + (p r true).toNat)
theorem matches_step (p : Mask) (v : Bits) (r : Nat) (b : Bool) :
    matchesAll p (put r b v) (r+1) = (matchesAll p v r && p r b) := by
  have e : (List.range r).all (fun i => p i (put r b v i)) = matchesAll p v r := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,matchesAll]
    exact ⟨fun h i a => by simpa [put,show i ≠ r by omega] using h i a,
      fun h i a => by simpa [put,show i ≠ r by omega] using h i a⟩
  rw [matchesAll,List.range_succ,List.all_append,e]; simp [put]

theorem choices_count (p : Mask) (r : Nat) :
    count r (fun v => matchesAll p v r) = choices p r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold count at ih ⊢
    have step (b : Bool) :
        weight r (fun v => (matchesAll p (put r b v) (r+1)).toNat) =
        choices p r * (p r b).toNat := by
      rw [← ih,← weight_mul]
      apply ext_weight; intro v
      simp only [matches_step]; cases matchesAll p v r <;> cases p r b <;> rfl
    rw [weight_step,step,step,choices,Nat.mul_add]

end Wiring.Rows

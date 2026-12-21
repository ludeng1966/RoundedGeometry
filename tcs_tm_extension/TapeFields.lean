import CountBinary

/-! Unary headers and repeated fields of fixed length. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def header (n : Nat) := unary n ++ [false]

@[simp] theorem header_length (n : Nat) : (header n).length=n+1 := by simp [header]

theorem Num.header (p : Num E f) : Calc E (fun x => Uniform.header (f x)) :=
  Calc.append p (Calc.const [false])

def front (s : Word) := (s.takeWhile id).length

theorem front_read (n : Nat) (u : Word) : front (Uniform.header n ++ u)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [header,unary_succ,front] at *; exact ih

theorem front_le (s : Word) : front s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih => cases b <;> simp [front] at *; exact ih

theorem Calc.front (p : Calc E u) : Num E (fun x => Uniform.front (u x)) := by
  let S := fun x j => Uniform.front ((u x).drop ((u x).length-j))
  have e : ∀ x, S x (u x).length = Uniform.front (u x) := by simp [S]
  apply Num.eq (f:=fun x => S x (u x).length) _ e
  apply Num.loop (v:=S) p.length ((Num.const 0).eq (by simp [S,Uniform.front]))
    p.size (by intro x j _; exact Nat.le_trans (front_le _) (by simp))
  intro Y G r j l h k b
  have a := p.lift l
  have i := a.length.sub k.succ
  apply ((a.get i false).choose b.succ (.const 0)).eq
  intro y
  have z := h y
  let w := u (r y)
  let t := w.length-(j y+1)
  have v : t < w.length := by unfold t w;omega
  change (if w[t]?.getD false then Uniform.front (w.drop (w.length-j y))+1 else 0)
    = Uniform.front (w.drop t)
  have q := List.drop_eq_getElem_cons v
  rw [show w.length-j y=t+1 by unfold t w;omega,q,List.getElem?_eq_getElem v]
  cases w[t] <;> simp [Uniform.front]

theorem Num.recover (n : Num E f) (p : Binary E g) (b : ∀ x, g x≤f x) : Num E g := by
  apply Num.eq (f:=fun x => Min.min (f x) (g x)) _ (fun x => Nat.min_eq_right (b x))
  apply Num.loop (v:=fun x j => Min.min j (g x)) n ((Num.const 0).eq (by simp)) n.size
    (fun x j h => Nat.le_trans (Nat.min_le_left ..) h)
  intro Y G r j l _ k a
  apply ((k.binary.lt (p.lift l)).choose a.succ a).eq
  intro y; simp;split <;> omega

def fields (n : Nat) (s : Nat → Word) := (List.range n).flatMap s
@[simp] theorem fields_zero (s : Nat → Word) : fields 0 s=[] := rfl
theorem fields_succ (n : Nat) (s : Nat → Word) : fields (n+1) s = fields n s++s n := by
  simp [fields,List.range_succ]

theorem fields_length {q : Nat → Word} (b : ∀ i, i<n → (q i).length = k) :
    (fields n q).length = n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fields_succ,List.length_append,ih (fun i l => b i (by omega)),b n (by omega),Nat.succ_mul]

def field (s : Word) (i k : Nat) := (s.drop (i*k)).take k

theorem field_read {q : Nat → Word} (b : ∀ i, i<n → (q i).length=k) (h : i<n) :
    field (fields n q) i k = q i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l : ∀ i, i<n → (q i).length=k := fun i h => b i (by omega)
    have e := fields_length l
    rw [fields_succ,field,List.drop_append]
    by_cases eq : i=n
    · subst i; rw [← e,List.drop_length,Nat.sub_self,List.drop_zero,List.nil_append,← b n (Nat.lt_succ_self _),List.take_length]
    have a := Nat.mul_le_mul_right k (show i+1≤n by omega)
    rw [Nat.succ_mul] at a
    rw [List.take_append_of_le_length (by rw [List.length_drop,e]; omega)]
    exact ih l (by omega)

theorem Calc.field (p : Calc E u) (i : Num E f) (k : Num E g) :
    Calc E (fun x => Uniform.field (u x) (f x) (g x)) := (p.drop (i.mul k)).take k

theorem Num.fields {q : X → Nat → Word} (p : Num E f) (k : Num E g)
    (b : ∀ x j, j<f x → (q x j).length=g x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j → Calc G (fun y => q (r y) (j y))) :
    Calc E (fun x => Uniform.fields (f x) (q x)) := by
  apply Calc.loop (state:=fun x j => Uniform.fields j (q x)) p (Calc.nil _) (p.size.mul k.size)
  · intro x j h
    rw [fields_length (k:=g x) (fun i a => b x i (by omega))]
    exact Nat.mul_le_mul_right _ h
  intro Y G r j l h t v
  exact (v.append (body l h t)).eq (by intro y;rw [fields_succ])

end Uniform

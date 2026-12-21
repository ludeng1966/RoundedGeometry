import TapeProgram

/-! Boolean prefix games. Bits are chosen from the outside in.
True means universal and false means existential. Prefixes store
the outermost choice first, as do the words consumed by the matrix. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}

def join (q a b : Bool) := if q then a && b else a || b

def play : Word → (Word → Bool) → Bool
  | [], V => V []
  | q::qs,V => join q (play qs (fun y => V (false::y))) (play qs (fun y => V (true::y)))

theorem play_ext {f g : Word → Bool} (e : ∀ x, x.length=u.length → f x=g x) :
    play u f = play u g := by
  induction u generalizing f g with
  | nil => exact e [] rfl
  | cons q u h =>
    rw [play,play]
    congr 1
    · exact h (fun x l => e _ (by simp [l]))
    exact h (fun x l => e _ (by simp [l]))

theorem play_const (u : Word) (b : Bool) : play u (fun _ => b) = b := by
  induction u with
  | nil => rfl
  | cons q u h => simp [play,h,join]

theorem append (u v : Word) (f : Word → Bool) :
    play (u++v) f = play u (fun x => play v (fun y => f (x++y))) := by
  induction u generalizing f with
  | nil => rfl
  | cons q u ih => simp only [List.cons_append,play,ih]

theorem first_part (u v : Word) (f : Word → Bool) :
    play (u++v) (fun x => f (x.take u.length)) = play u f := by
  rw [append]
  apply play_ext
  intro x l
  simp only [← l,List.take_left,play_const]

theorem dual (u : Word) (f : Word → Bool) :
    play (u.map (!·)) (fun x => !f x) = !play u f := by
  induction u generalizing f with
  | nil => rfl
  | cons q u ih =>
    rw [List.map_cons,play,play,ih (fun y => f (false::y)),ih (fun y => f (true::y))]
    cases q <;> simp [join] <;> grind

theorem distribute (q : Bool) (u : Word) (f : Word → Bool) (a : Bool) :
    play u (fun w => join q a (f w)) = join q a (play u f) := by
  cases q <;> cases a <;> simp [join,play_const]

theorem combine (q : Bool) (u v : Word) (f g : Word → Bool) :
    play (u++v) (fun x => join q (f (x.take u.length)) (g (x.drop u.length))) =
      join q (play u f) (play v g) := by
  rw [append]
  have e (a b : Bool) : join q a b=join q b a := by cases a <;> cases b <;> cases q <;> rfl
  rw [e (play u f),← distribute]
  apply play_ext
  intro x l
  simp only [← l,List.take_left,List.drop_left,distribute]
  exact e _ _

theorem all_iff (n : Nat) (f : Word → Bool) :
    play (List.replicate n true) f = true ↔ ∀ x, x.length=n → f x=true := by
  induction n generalizing f with
  | zero => simp [play]
  | succ n ih =>
    rw [List.replicate_succ,play,join,ite_eq_left rfl,Bool.and_eq_true,ih,ih]
    constructor
    · rintro ⟨u,v⟩ x l
      cases x with
      | nil => simp at l
      | cons b x => cases b <;> first | exact u x (by simp_all) | exact v x (by simp_all)
    intro t
    exact ⟨fun x l => t _ (by simp [l]), fun x l => t _ (by simp [l])⟩

theorem any_iff (n : Nat) (f : Word → Bool) :
    play (List.replicate n false) f = true ↔ ∃ x, x.length=n ∧ f x=true := by
  induction n generalizing f with
  | zero => simp [play]
  | succ n ih =>
    simp only [List.replicate_succ,play,join,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨x,l,a⟩|⟨x,l,a⟩)
      · exact ⟨false::x,by simp [l],a⟩
      exact ⟨true::x,by simp [l],a⟩
    rintro ⟨x,l,t⟩
    cases x with
    | nil => simp at l
    | cons b x =>
      cases b
      · exact .inl ⟨x, by simpa using l,t⟩
      exact .inr ⟨x, by simpa using l,t⟩

end Uniform.Game

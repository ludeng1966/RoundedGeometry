import TuringTranslate

/-! Encode each tape half with a presence bit and a data bit for
every visited position, including blanks between payload cells. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {act : Action} {r₀ : Store} {β : Bool} {prog : Machine}
variable {l₁ l₂ : X → List Sym} {τ τ' τ₀ : X → Tape} {z : X → Sym} {c : X → State}

def symbols : List Sym → Word
  | [] => []
  | a::as => a.isSome :: a.getD false :: symbols as

@[simp] theorem symbol_count (s : List Sym) : (symbols s).length = 2*s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [symbols,ih];omega

def Known (E : Env X) (s : X → List Sym) := Calc E (fun x => symbols (s x))
structure Letter (E : Env X) (z : X → Sym) : Prop where
  present : Bit E (fun x => (z x).isSome)
  data : Bit E (fun x => (z x).getD false)

structure Shown (E : Env X) (a : X → Tape) : Prop where
  left : Known E (fun x => (a x).left)
  right : Known E (fun x => (a x).right)

theorem Known.tail (h : Known E l₁) : Known E (fun x => (l₁ x).tail) :=
  (Calc.tail h).tail.eq (by intro x;dsimp only;cases l₁ x <;> rfl)

theorem Known.head (h : Known E l₁) : Letter E (fun x => (l₁ x).headD none) := by
  constructor
  · apply (Calc.head h false).eq
    intro x;cases l₁ x <;> rfl
  apply ((Calc.tail h).head false).eq
  intro x;cases l₁ x <;> rfl

theorem Letter.cons (h : Letter E z) (t : Known E l₁) : Known E (fun x => z x::l₁ x) :=
  h.present.cons (h.data.cons t)

theorem Letter.const (a : Sym) : Letter E (fun _ => a) := ⟨.const _,.const _⟩

theorem Letter.map (h : Letter E z) (d : Sym → Nat) : Num E (fun x => d (z x)) := by
  apply (h.present.choose (h.data.choose (.const (d (some true))) (.const (d (some false))))
    (.const (d none))).eq
  intro x;cases z x with
  | none => rfl
  | some b => cases b <;> rfl

theorem Shown.ite (p : Bit E a) (u : Shown E τ) (v : Shown E τ') :
    Shown E (fun x => if a x then τ x else τ' x) := by
  constructor
  · exact (p.ite u.left v.left).eq (by intro x;cases h : a x <;> simp [h])
  exact (p.ite u.right v.right).eq (by intro x;cases h : a x <;> simp [h])

theorem Shown.apply (t : Shown E τ) (a : Action) :
    Shown E (fun x => (τ x).apply a) := by
  cases h : a.dir
  · simp only [Tape.apply,h]
    exact ⟨t.left,(Letter.const _).cons t.right.tail⟩
  · simp only [Tape.apply,h]
    exact ⟨t.left.tail,t.left.head.cons ((Letter.const _).cons t.right.tail)⟩
  simp only [Tape.apply,h]
  exact ⟨(Letter.const _).cons t.left,t.right.tail⟩

theorem Shown.delta (p : Shown E τ) (d : Sym → Action) :
    Shown E (fun x => (τ x).apply (d (τ x).read)) := by
  have t := p.right.head
  have v := Shown.ite t.present
    (Shown.ite t.data (p.apply (d (some true))) (p.apply (d (some false)))) (p.apply (d none))
  refine Eq.mp (congrArg (Shown E) (funext ?_)) v
  intro x
  dsimp only [Tape.read]
  cases (τ x).right.headD none with
  | none => rfl
  | some b => cases b <;> rfl

theorem start_known (p : Calc E w) : Shown E (fun x => Tape.start (w x)) := by
  refine ⟨Calc.nil E,?_⟩
  have t : ∀ s : Word, symbols (s.map some) =
      fields s.length (fun i => [true,s[i]?.getD false]) := by
    intro s
    have e : fields s.length (fun i => [true,s[i]?.getD false]) =
        s.flatMap (fun b => [true,b]) := by
      have r : (List.range s.length).map (fun i => s[i]?.getD false) = s := by
        apply List.ext_getElem
        · simp
        intro i a b; simp [List.getElem?_eq_getElem b]
      conv => rhs; rw [← r]
      rw [List.flatMap_map]
      rfl
    rw [e]
    clear e
    induction s with
    | nil => rfl
    | cons b s ih => simp [symbols,ih]
  apply (p.length.fields (q:=fun x i => [true,(w x)[i]?.getD false]) (.const 2)
    (fun _ _ _ => rfl) (fun e _ j => ((p.lift e).get j false : Calc _ _).push true)).eq
  exact fun x => (t _).symm

end TM
end Uniform

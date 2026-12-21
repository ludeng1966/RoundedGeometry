import TuringPillars

/-! Total string oracles and the transducer characterization of Fast.
An arbitrary legal-generator counter can be queried on legal inputs.
The model-counting oracle also extends to a total machine path count. -/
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
open Lean.Grind Std RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool} {counter : Chain → Nat}

def readHalf (s : List Sym) : Word := (s.takeWhile Option.isSome).map (fun b => b.getD false)

theorem half_length (s : List Sym) : (readHalf s).length ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih => cases b <;> simp [readHalf] at * <;> omega

theorem decode_data (s : List Sym) (j : Nat) :
    (symbols s).drop (j*2) = symbols (s.drop j) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    cases s with
    | nil => simp [symbols]
    | cons a s =>
      rw [Nat.succ_mul,symbols]
      exact ih s

theorem Known.read (p : Known E l₁) : Calc E (fun x => readHalf (l₁ x)) := by
  have n : Num E (fun x => (l₁ x).length) :=
    ((Calc.length p).div (.const 2) (by intro; decide)).eq (by intro x; simp)
  let f := fun x j => readHalf ((l₁ x).drop ((l₁ x).length-j))
  apply Calc.eq (u:=fun x => f x (l₁ x).length) _ (by simp [f])
  apply Calc.loop (state:=f) n ((Calc.nil _).eq (by simp [f,readHalf]))
    n.size (fun x j _ => Nat.le_trans (half_length _) (by simp))
  intro Y G r j e h q old
  have i := (n.lift e).sub q.succ
  have t : Known G (fun y => (l₁ (r y)).drop ((l₁ (r y)).length-(j y+1))) :=
    ((Calc.lift p e).drop (i.mul (.const 2))).eq (fun _ => decode_data ..)
  apply (t.head.present.ite (t.head.data.cons old) (.nil _)).eq
  intro y
  dsimp only [f]
  have u := h y
  let k := (l₁ (r y)).length-(j y+1)
  have d : k < (l₁ (r y)).length := by unfold k;omega
  rw [show (l₁ (r y)).length-j y=k+1 by unfold k;omega,List.drop_eq_getElem_cons d]
  cases (l₁ (r y))[k] <;> rfl

theorem computes_iff {out : A → Word} : Computes enc out ↔ Fast enc out := by
  constructor
  · rintro ⟨p,t,b,d⟩ Y G x h
    have q := view_after p h (Calc.nil _) (h.length.poly b)
    exact (q.state 2 (by unfold tapes;omega)).right.read.eq (fun y => d (x y))
  exact fun h => computes_of (Fast.machine h)

theorem Sharp.total (s : Sharp enc r₁) :
    ∃ f : Word → Nat, Sharp id f ∧ ∀ x, f (enc x) = r₁ x := by
  obtain ⟨p,q,t,h,b,k⟩ := s
  exact ⟨paths p q t,⟨p,q,t,h,b,fun _ => rfl⟩,k⟩

theorem Metric.totalOracle {c : B → Nat} (h : Metric enc src c r₁) (q : Sharp src c) :
    ∃ f : Word → Nat, Sharp id f ∧ (∀ b, f (src b)=c b) ∧ Metric enc id f r₁ := by
  obtain ⟨f,j,v⟩ := q.total
  obtain ⟨g,d,p,t,l,e⟩ := h
  refine ⟨f,j,v,fun x => src (g x),d,p,t,?_,?_⟩
  · simpa only [v] using l
  intro x
  rw [v,e]

theorem single_sharp_query (complete : CompleteD K) (g : CorrectChain K σ counter) :
    ∃ f : Word → Nat, Sharp id f ∧ (∀ a, f (formulaCode a) = a.K) ∧
      Metric chainCode id f counter :=
  (one_query complete g).1.totalOracle formula_complete.1

end TM
end Uniform

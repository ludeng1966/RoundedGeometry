import ReturnTable

/-! Pair two programs on the same input, using disjoint tags for their
current queries and continuations. The two times add and the first
output is retained exactly once. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}
variable {α : X → Action} {R : Word → Word → Action → Prop} {c : Code} {t : Nat → Nat}
variable {R₁ R₂ : Rule} {V : Type} {inp enc : V → Word} {act : V → Action}
namespace Duo
variable {d l y t₀ tag : Word} {B₀ B₁ N : Nat}

def forward (tag : Word) (a : Action) :=
  if a.call then invoke (tag++a.target) (tag++a.frame) else done a.target

def tagged (tag : Word) (R : Rule) :=
  family (V:=Request R) Request.data Request.query (fun x => forward tag x.action)

theorem tagged_fast (p : Quick R) (tag : Word) : Quick (tagged tag R) := by
  apply family_quick
  intro X E x a b
  have z : Written E (fun y => (x y).action) := p (fun y => (x y).allowed) a b
  exact Written.choose z.call (Written.invoke ((Calc.const tag).append z.target)
    ((Calc.const tag).append z.frame)) (Written.done z.target)

theorem promote {S : Rule} (e : Eval R d B₀ l y n)
    (p : ∀ q a, R d q a → S d (tag++q) (forward tag a)) (b : tag.length+B₀≤N) :
    Eval S d N (tag++l) y n := by
  induction e with
  | leaf h r => exact .leaf (by rw [List.length_append];omega) (p _ _ r)
  | call h r _ _ j k =>
    rw [← List.append_assoc] at k
    exact .call (by rw [List.length_append];omega) (p _ _ r) j k
  | more _ h ih => exact .more ih h

def next (u : Word) := invoke (header 1) (header 3 ++ TM.wrap u [])
def left := family (V:=Word) id (fun _ => []) (fun _ => invoke (header 0) (header 2))
def right := family (V:=Word × Word) Prod.fst Prod.snd (fun p => next p.2)
def endRule := family (V:=Word × Word) Prod.fst Prod.snd (fun p => done p.2)
def together (R₁ R₂ : Rule) := start left (table [
  tagged (header 0) R₁,tagged (header 1) R₂,right,endRule])

theorem together_quick (p : Quick R₁) (q : Quick R₂) : Quick (together R₁ R₂) := by
  have a : Quick left := by
    apply family_quick
    intro X E x _ _
    exact Written.invoke (.const _) (.const _)
  have b : Quick right := by
    apply family_quick
    intro X E x _ v
    exact Written.invoke (.const _) ((Calc.const _).append (TM.wrap_fast v (Calc.nil _)))
  have c : Quick endRule := by
    apply family_quick
    intro X E x _ v;exact Written.done v
  apply Quick.start a
  exact Quick.pair (tagged_fast p (header 0))
    (Quick.pair (tagged_fast q (header 1)) (Quick.pair b (Quick.pair c impossible_quick)))

theorem paired (l : Eval R₁ d B₀ [] y n) (r : Eval R₂ d B₁ [] t₀ m)
    (h : 5+B₀+B₁+2*y.length+t₀.length ≤ N) :
    Eval (together R₁ R₂) d N [] (TM.wrap y t₀) (n+m+3) := by
  have a : together R₁ R₂ d [] (invoke (header 0) (header 2)) := ⟨d,rfl,rfl,rfl⟩
  have u := promote (S:=together R₁ R₂) (tag:=header 0) l
    (fun q a b => ⟨⟨d,q,a,b⟩,rfl,rfl,rfl⟩) (N:=N) (by rw [header_length];omega)
  have v := promote (S:=together R₁ R₂) (tag:=header 1) r
    (fun q a b => ⟨⟨d,q,a,b⟩,rfl,rfl,rfl⟩) (N:=N) (by rw [header_length];omega)
  rw [List.append_nil] at u v
  have b : together R₁ R₂ d (header 2++y) (next y) := ⟨(d,y),rfl,rfl,rfl⟩
  have c : together R₁ R₂ d (header 3++TM.wrap y []++t₀) (done (TM.wrap y t₀)) := by
    rw [List.append_assoc,show TM.wrap y [] ++ t₀=TM.wrap y t₀ by simp [TM.wrap]]
    exact ⟨(d,TM.wrap y t₀),rfl,rfl,rfl⟩
  have w := Eval.leaf (B:=N) (by simp [TM.wrap];omega) c
  have z := Eval.call (B:=N) (by simp;omega) b v w
  exact (Eval.call (Nat.zero_le _) a u z).more (by omega)

end Duo
end Return
end Uniform

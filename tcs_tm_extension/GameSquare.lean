import GameMachine

/-! Repeated squaring by polynomially many quantified bits.
In each round guess an m-bit midpoint, then universally select
one of the two halves. Only the selected final edge is tested. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}


def rounds (m : Nat) : Nat → Word
  | 0 => []
  | d+1 => List.replicate m false ++ true::rounds m d

@[simp] theorem rounds_length (m d : Nat) : (rounds m d).length=(m+1)*d := by
  induction d with
  | zero => simp [rounds]
  | succ d ih => simp [rounds,ih,Nat.mul_succ];omega

def chooseEnd (m : Nat) (dir : Bool) (u w : Word) : Word :=
  if w[m]?.getD false = dir then u else w.take m

def pick (m : Nat) (dir : Bool) : Nat → Word → Word → Word
  | 0,u,_ => u
  | d+1,u,w => pick m dir d (chooseEnd m dir u w) (w.drop (m+1))

theorem pick_last (m : Nat) (b : Bool) (d : Nat) (u w : Word) :
    pick m b (d+1) u w = chooseEnd m b (pick m b d u w) (w.drop ((m+1)*d)) := by
  induction d generalizing u w with
  | zero => simp [pick]
  | succ d ih =>
    rw [pick,ih,pick,List.drop_drop,Nat.mul_succ,Nat.add_comm (m+1)]

theorem pick_length (m : Nat) (b : Bool) (d : Nat) (u w : Word) :
    (pick m b d u w).length ≤ u.length + m := by
  cases d with
  | zero => simp [pick]
  | succ d =>
    induction d with
    | zero => simp [pick,chooseEnd];split <;> simp <;> omega
    | succ d ih =>
      rw [pick_last m b (d+1)]
      unfold chooseEnd;split
      · exact ih
      simp;omega

theorem pick_first (m d : Nat) (b a : Bool) (u v w : Word) (e : v.length=m) :
    pick m b (d+1) u (v++a::w) = pick m b d (if a=b then u else v) w := by
  subst m
  rw [pick]
  simp [chooseEnd]

def reach (m d : Nat) (edge : Word → Word → Bool) (u v : Word) :=
  play (rounds m d) fun w => edge (pick m false d u w) (pick m true d v w)

theorem reach_zero (m : Nat) (edge : Word → Word → Bool) (u v : Word) :
    reach m 0 edge u v = edge u v := rfl

theorem reach_succ (m d : Nat) (edge : Word → Word → Bool) (u v : Word) :
    reach m (d+1) edge u v=true ↔ ∃ w, w.length=m ∧
      reach m d edge u w=true ∧ reach m d edge w v=true := by
  unfold reach
  rw [rounds,append,any_iff]
  apply exists_congr;intro w;apply and_congr_right;intro h
  rw [play,join,ite_eq_left rfl,Bool.and_eq_true]
  simp only [pick_first m d _ _ _ w _ h,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]

theorem rounds_fast {f g : X → Nat} (u : Num G f) (d : Num G g) :
    Calc G (fun x => rounds (f x) (g x)) := by
  apply Calc.loop (state:=fun x j => rounds (f x) j) d (Calc.nil _)
    (u.succ.size.mul d.size) (by intro x j h; rw [rounds_length]; exact Nat.mul_le_mul_left _ h)
  intro Y E r i e _ _ h
  exact ((u.lift e).replicate false).append (h.push true)

theorem pick_fast {x y : X → Word} {f g : X → Nat} (u : Num G f) (d : Num G g)
    (a : Calc G x) (v : Calc G y) (b : Bool) :
    Calc G (fun z => pick (f z) b (g z) (x z) (y z)) := by
  apply Calc.loop (state:=fun z j => pick (f z) b j (x z) (y z)) d a
    (a.size.add u.size) (by intro;intro;intro;exact pick_length ..)
  intro Y E r i e _ j old
  have l := u.lift e
  have tail := (v.lift e).drop (l.succ.mul j)
  apply (((tail.get l false).beq (.const b)).ite old (tail.take l)).eq
  intro z;rw [pick_last];simp [chooseEnd]

theorem Q.reach {u v : A → Word} {edge : A → Word → Word → Bool}
    (m : Unary s f) (d : Unary s g) (a : Fast s u) (b : Fast s v)
    (body : ∀ {B : Type} {t : B → Word} {r : B → A} {x y : B → Word},
      Fast t (fun z => s (r z)) → Fast t x → Fast t y →
      Q t (fun z => edge (r z) (x z) (y z))) :
    Q s (fun z => Game.reach (f z) (g z) (edge z) (u z) (v z)) := by
  let q := fun a => rounds (f a) (g a)
  let R := fun z w => edge z (pick (f z) false (g z) (u z) w)
    (pick (f z) true (g z) (v z) w)
  apply Q.bind (q:=q) (R:=R)
  · intro X G r l;exact rounds_fast (m.bind (a:=r) l) (d.bind (a:=r) l)
  apply body (r:=fun y : Choice q => y.1)
    (x:=fun y => pick (f y.1) false (g y.1) (u y.1) y.2.val)
    (y:=fun y => pick (f y.1) true (g y.1) (v y.1) y.2.val)
  · intro X G r l;exact (read_choice (s:=s) (q:=q) (e:=r) l).1
  · intro X G r l
    obtain ⟨h,k⟩ := read_choice (s:=s) (q:=q) (e:=r) l
    let e := fun y => (r y).1
    exact pick_fast (m.bind (a:=e) h) (d.bind (a:=e) h) (a (x:=e) h) k false
  intro X G r l
  obtain ⟨h,k⟩ := read_choice (s:=s) (q:=q) (e:=r) l
  let e := fun y => (r y).1
  exact pick_fast (m.bind (a:=e) h) (d.bind (a:=e) h) (b (x:=e) h) k true

theorem Q.witness {R : A → Word → Bool} (n : Unary s f)
    (h : ∀ a, p a=true ↔ ∃ w, w.length=f a ∧ R a w=true)
    (body : ∀ {B : Type} {t : B → Word} {r : B → A} {x : B → Word},
      Fast t (fun z => s (r z)) → Fast t x → (∀ z, (x z).length=f (r z)) →
      Q t (fun z => R (r z) (x z))) : Q s p := by
  let q := fun a => List.replicate (f a) false
  apply Q.exists_word (R:=R) n _ h
  apply body (r:=fun y : Choice q => y.1) (x:=fun y => y.2.val)
  · intro X G r l;exact (read_choice (s:=s) (q:=q) (e:=r) l).1
  · intro X G r l;exact (read_choice (s:=s) (q:=q) (e:=r) l).2
  intro z;simpa [q] using z.2.property

end Uniform.Game

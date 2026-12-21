import GameClass

/-! Compose a prefix with a game whose shape may depend on the
previously chosen word. The normalized suffix has constant length
for a given outer input, independent of those choices. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

abbrev Choice (q : A → Word) := (x : A) × {w : Word // w.length = (q x).length}

def extended (s q : A → Word) (y : Choice q) := TM.wrap (s y.1) y.2.val

def extLen (s q : A → Word) (x : A) := (s x).length+1+((s x).length+(q x).length)

theorem extSize (y : Choice q) : (extended s q y).length=extLen s q y.1 := by
  simp [extended,TM.wrap,extLen,y.2.property]

theorem read_choice {e : X → Choice q} (h : Calc G (fun x => extended s q (e x))) :
    Calc G (fun x => s (e x).1) ∧ Calc G (fun x => (e x).2.val) := TM.split_wrap h

def terminal (q : A → Word) (f : Choice q → Word → Bool) (a : A) (w : Word) :=
  if h : (q a).length≤w.length then
    f ⟨a,w.take (q a).length,List.length_take_of_le h⟩ (w.drop (q a).length)
  else false

theorem terminal_ok {f : Choice q → Word → Bool} {a : A} (e : w.length=(q a).length)
    (v : Word) : terminal q f a (w++v) = f ⟨a,w,e⟩ v := by
  have z : (q a).length ≤ (w++v).length := by simp [e]
  rw [terminal,dite_eq_left z]
  have t : (⟨a,(w++v).take (q a).length,List.length_take_of_le z⟩ : Choice q) = ⟨a,w,e⟩ := by
    apply congrArg (fun t : {x : Word // x.length=(q a).length} => (⟨a,t⟩ : Choice q))
    apply Subtype.ext
    dsimp only
    rw [← e,List.take_left]
  rw [t,show (w++v).drop (q a).length=v by rw [← e,List.drop_left]]

theorem Q.bind {R : A → Word → Bool} (d : Fast s q)
    (body : Q (extended s q) (fun z => R z.1 z.2.val)) :
    Q s (fun a => play (q a) (R a)) := by
  obtain ⟨n,f,h,k,e⟩ := body.normalize
  refine ⟨fun x => q x ++ alt (n (extLen s q x)),terminal q f,?_,?_,?_⟩
  · intro X E x p
    have g := d (x:=x) p
    exact g.append (calc_alt ((p.length.succ.add (p.length.add g.length)).poly h))
  · intro X E x w l r m
    have g := d (x:=x) l
    have a : ∀ y, (q (x y)).length≤(w y).length := by intro y;simp [m]
    let t : X → Choice q := fun y => ⟨x y,(w y).take (q (x y)).length,List.length_take_of_le (a y)⟩
    have c : Calc E (fun y => extended s q (t y)) := TM.wrap_fast l (r.take g.length)
    apply (k (a:=t) c (r.drop g.length) ?_).eq
    · intro y;rw [terminal,dite_eq_left (a y)]
    intro y; simp [extSize,t,m]
  intro a
  rw [append]
  apply play_ext
  intro w l
  have u := e ⟨a,w,l⟩
  rw [extSize] at u
  apply Eq.trans _ u
  exact play_ext (fun v _ => terminal_ok l v)

theorem Q.exists_word {R : A → Word → Bool} (n : Unary s f)
    (body : Q (extended s (fun a => List.replicate (f a) false)) (fun z => R z.1 z.2.val))
    (h : ∀ a, p a=true ↔ ∃ w, w.length=f a ∧ R a w=true) : Q s p := by
  have d : Fast s (fun a => List.replicate (f a) false) := by
    intro X E x l;exact (n.bind (a:=x) l).replicate false
  apply (Q.bind (q:=fun a => List.replicate (f a) false) (R:=R) @d body).eq
  intro a;exact Bool.eq_iff_iff.mpr ((any_iff ..).trans (h a).symm)

theorem Q.forall_word {R : A → Word → Bool} (n : Unary s f)
    (body : Q (extended s (fun a => List.replicate (f a) true)) (fun z => R z.1 z.2.val))
    (h : ∀ a, p a=true ↔ ∀ w, w.length=f a → R a w=true) : Q s p := by
  have d : Fast s (fun a => List.replicate (f a) true) := by
    intro X E x l;exact (n.bind (a:=x) l).replicate true
  apply (Q.bind (q:=fun a => List.replicate (f a) true) (R:=R) @d body).eq
  intro a;exact Bool.eq_iff_iff.mpr ((all_iff ..).trans (h a).symm)

end Uniform.Game

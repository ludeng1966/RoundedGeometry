import GameWires

/-! The auxiliary true wire also covers an empty primary witness.
All later variables are existentially quantified after the game moves. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

open Wiring.Rows

theorem pack_take (w : Word) (h : n≤w.length) : pack n (expand w)=w.take n := by
  apply List.ext_getElem
  · simp [List.length_take_of_le h]
  intro i a b
  have l : i<w.length := by simp at a;omega
  simp [pack,expand,List.getElem?_eq_getElem l]

theorem pack_congr {v₁ v₂ : Bits} (h : ∀ j, j<n → v₁ j=v₂ j) : pack n v₁=pack n v₂ :=
  List.map_congr_left (fun j e => h j (List.mem_range.mp e))

theorem sat_congr (A : CNF) {v₁ v₂ : Bits} (h : ∀ j, j<A.r → v₁ j=v₂ j) :
    A.sat v₁=A.sat v₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.sat,CNF.clause,List.all_eq_true,List.any_eq_true,List.mem_range]
  apply forall_congr';intro c;apply imp_congr_right;intro hc
  apply exists_congr;intro i;apply and_congr_right;intro h'
  rw [CNF.holds,CNF.holds,h _ (A.bound c hc i h')]

def doneCNF (A : CNF) (w : Word) :=
  play (List.replicate (A.r-w.length) false) (fun u => A.sat (expand (w++u)))

theorem completion_iff (A : CNF) (w : Word) (l : w.length ≤ A.r) :
    doneCNF A w=true ↔ ∃ v, pack w.length v=w ∧ A.sat v=true := by
  rw [doneCNF,any_iff]
  constructor
  · rintro ⟨u,_,s⟩;exact ⟨_,by rw [pack_take _ (by simp),List.take_left],s⟩
  rintro ⟨v,e,h⟩
  have t : (pack A.r v).take w.length=w := by
    rw [← pack_take _ (by simpa)]
    refine Eq.trans (pack_congr (v₂:=v) ?_) e
    intro j g;simp [expand,pack_entry (Nat.lt_of_lt_of_le g l)]
  refine ⟨(pack A.r v).drop w.length,by simp,?_⟩
  have c := List.take_append_drop w.length (pack A.r v)
  rw [t] at c
  rw [c,sat_congr A (v₂:=v) (by intro j k;simp [expand,pack_entry k]),h]

open Tableau

theorem verifier_cnf (M : Ver) :
    ∃ R : Word → CNF, Fast id (fun x => formulaCode (R x)) ∧
      ∀ x, M.guess x.length ≤ (R x).r ∧ ∀ w, w.length=M.guess x.length →
        doneCNF (R x) w=accept M.code (M.time x.length) x w := by
  obtain ⟨R,f,z⟩ := uniform_match M.sheet M.build
  refine ⟨R,@f,fun x => ?_⟩
  obtain ⟨l,g⟩ := z x
  change M.guess x.length+1≤(R x).r at l
  refine ⟨by omega,fun w e => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [completion_iff _ _ (by omega)]
  constructor
  · rintro ⟨v,k,a⟩
    have t := (g v).1 a
    rw [M.output,Bool.and_eq_true,← e,k] at t
    exact t.2
  intro h
  let v := put w.length true (expand w)
  have c : pack w.length v = w := by
    rw [show v=put w.length true (expand w) from rfl,Ver.pack_short,pack_take _ (Nat.le_refl _),
      List.take_length]
  have y : M.sheet.val x (M.sheet.cells x-1) v=true := by
    rw [M.output,← e,c,h];simp [v,put]
  obtain ⟨u,a,b⟩ := (g v).2 y
  exact ⟨u,(pack_congr (v₂:=v) (fun j r => b j (show j<M.guess x.length+1 by omega))).trans c,a⟩

theorem Q.toCNF (d : Q s p) :
    ∃ (q : A → Word) (R : A → CNF), Fast s q ∧ Fast s (fun x => formulaCode (R x)) ∧
      ∀ a, (q a).length ≤ (R a).r ∧ play (q a) (doneCNF (R a)) = p a := by
  obtain ⟨n,T,b,h,e⟩ := d.normalize
  let m := fun i => 2*n i
  let Z := {z : A × Word // z.2.length=m (s z.1).length}
  let x : Z → A := fun z => z.val.1
  let y : Z → Word := fun z => z.val.2
  have b' : Poly m := (Poly.const 2).mul b
  have v := read_other (fun z => s (x z)) y ⟨m,b',fun z => Nat.le_of_eq z.property⟩
  have a := h (a:=x) (read_input _ _) v (fun z => by rw [alt_len];exact z.property)
  obtain ⟨P,t,g,r⟩ := Calc.compile a
  let M : Ver := ⟨P,m,t,b',g⟩
  obtain ⟨R,k,l⟩ := verifier_cnf M
  refine ⟨fun a => alt (n (s a).length),fun a => R (s a),?_,?_,fun a => ?_⟩
  · intro X E z w;exact calc_alt (w.length.poly b)
  · intro X E z w;exact k (x:=fun y => s (z y)) w
  refine ⟨by rw [alt_len];exact (l _).1,Eq.trans (play_ext ?_) (e a)⟩
  intro w c
  rw [alt_len] at c
  rw [(l _).2 w c]
  have j := r ⟨(a,w),c⟩
  change readOut P (t (s a).length) (s a) w=[T a w] at j
  exact congrArg (fun z => z.headD false) j

end Uniform.Game

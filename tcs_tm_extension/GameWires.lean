import GameCharacterization

/-! Pointwise extension of each primary assignment through the NAND
table. Equality of total model counts alone would not suffice under
an alternating prefix. -/
namespace Uniform.Game
open Wiring.Rows Wiring.Rows.Circuit
variable {r n : Nat}

theorem wires (N : Net r n) : r ≤ n := by
  induction N <;> omega

theorem prior (N : Net r n) (v : Bits) (i : Nat) (h : i<r) : eval N v i=v i := by
  induction N with
  | inputs => rfl
  | @nand n p x y ih =>
    have := wires p
    simp [eval,put,show i≠n by omega,ih]

theorem check_eval (N : Net r n) (v : Bits) : checks (table N) (eval N v)=true := by
  induction N with
  | inputs => rfl
  | nand p x y ih => simp [table,eval,extend_ok,ih]

theorem check_fixed (N : Net r n) (v : Bits) (h : checks (table N) v=true) : eval N v = v := by
  induction N with
  | inputs => rfl
  | @nand n p x y ih =>
    have e : put n (v n) v=v := by funext i;simp [put];grind
    have g := extend_ok (table p) x y v (v n)
    rw [e] at g
    rw [table,g,Bool.and_eq_true,beq_iff_eq] at h
    simp only [eval,ih h.1,← h.2,e]

theorem formula_iff (N : Net r n) (o : Fin n) (v : Bits) :
    (formula N o).sat v=true ↔ checks (table N) v=true ∧ v o=true := by
  simp only [CNF.sat,formula,CNF.clause,checks,row,List.all_eq_true,List.mem_range]
  constructor
  · intro g
    refine ⟨fun c h => ?_,?_⟩
    · simpa only [ite_eq_left h] using g c (by omega)
    have a := g (table N).m (by omega)
    simpa [CNF.holds,show ∃ i : Nat, i < 3 from ⟨0,by decide⟩] using a
  rintro ⟨g,b⟩ c a
  by_cases h : c < (table N).m
  · rw [ite_eq_left h]; exact g c h
  simp [h,CNF.holds,b]; exact ⟨0,by decide⟩

theorem extension (N : Net r n) (o : Fin n) (v : Bits) :
    ((formula N o).sat v=true → eval N v o=true) ∧
    (eval N v o=true → ∃ u, (formula N o).sat u=true ∧ ∀ j, j<r → u j=v j) := by
  constructor
  · intro a
    obtain ⟨l,t⟩ := (formula_iff N o v).mp a
    rw [check_fixed _ _ l,t]
  intro a
  exact ⟨_,(formula_iff ..).mpr ⟨check_eval N v,a⟩,prior N v⟩

def Matches (A : CNF) (r : Nat) (T : Bits → Bool) :=
  r ≤ A.r ∧ ∀ v, (A.sat v=true → T v=true) ∧
    (T v=true → ∃ u, A.sat u=true ∧ ∀ j, j<r → u j=v j)

open Layout

theorem uniform_match (S : Sheet) (w : Built (S:=S) (fun p v => S.val p.word p.pos v)) :
    ∃ R : Word → CNF, Fast id (fun x => formulaCode (R x)) ∧
    ∀ x, Matches (R x) (S.vars x) (S.val x (S.cells x-1)) := by
  obtain ⟨d,h,b⟩ := w
  obtain ⟨P,H⟩ := b d h 0
  let R := fun x => expandGates P x d
  let k := fun x => S.cells x*d
  have l : ∀ x, 0 < S.vars x+k x := fun x => Nat.lt_of_lt_of_le (S.live x) (Nat.le_add_right ..)
  refine ⟨fun x => snapshot (R x) _ (k x) (legal_gates H h x) (l x),?_,?_⟩
  · intro Y G x t
    have a : Num G (fun y => S.vars (x y)) := S.args (x:=x) t
    have u : Num G (fun y => S.cells (x y)) := S.size (x:=x) t
    exact (snapshot_fast a (u.mul (.const d))
      (regular_gates H h (show Calc G x from t)) (fun y => legal_gates H h (x y))
      (fun y => l (x y))).write
  intro x
  refine ⟨Nat.le_add_right ..,fun v => ?_⟩
  have a := S.count x
  have e := values H h x v (S.cells x-1) (by omega)
  rw [show S.cells x-1+1=S.cells x by omega] at e
  let N := asNet (R x) (S.vars x) (k x) (legal_gates H h x)
  let o : Fin (S.vars x+k x) := ⟨S.vars x+k x-1,by have := l x;omega⟩
  have z : eval N v o=S.val x (S.cells x-1) v := by
    unfold N;rw [net_eval];exact e
  rw [← z]
  exact extension N o v

end Uniform.Game

import NandFlags

/-! Replace each cell by its fixed-size gate list. The shared prefix
is never copied when evaluating or serializing later cells. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
open Wiring.Rows.Circuit
variable {d e l o : Nat} {R S : Nat → Nat × Nat} {ξ : Bits}
namespace Layout
variable {S : Sheet} {z : X → Site S} {c c₁ c₂ c₃ : Signal S}
variable {P Q : Site S → Gates} {s₀ : Site S → Nat}

def expandGates (P : Site S → Gates) (x : Word) (d i : Nat) :=
  if h : i/d < S.cells x then P ⟨x,i/d,h⟩ (i%d) else (0,0)

theorem index_div (_h : 0<d) (b : j<d) (n : Nat) :
    (n*d+j)/d=n ∧ (n*d+j)%d=j := by
  have a := Nat.div_eq_of_lt_le (show n*d≤n*d+j by omega)
    (show n*d+j<(n+1)*d by rw [Nat.succ_mul]; omega)
  exact ⟨a,by rw [Nat.mod_eq_sub_div_mul,a];omega⟩

theorem at_gate (P : Site S → Gates) (p : Site S) (h : 0<d) (b : j<d) :
    expandGates P p.word d (p.pos*d+j) = P p j := by
  obtain ⟨a,c⟩ := index_div h b p.pos
  simp [expandGates,a,c,p.bound]

theorem legal_gates (H : Block S d c d 0 P) (h : 0<d) (x : Word) :
    Earlier (expandGates P x d) (S.vars x) (S.cells x*d) := by
  intro i l
  have a := (Nat.div_lt_iff_lt_mul h).mpr l
  let p : Site S := ⟨x,i/d,a⟩
  have v := H.legal p (i%d) (Nat.mod_lt _ h)
  simp only [base,p,Nat.add_zero,Nat.add_assoc,
    show i/d*d+i%d=i by rw [Nat.mul_comm,Nat.div_add_mod]] at v
  simpa only [expandGates,dite_eq_left a] using v

theorem regular_gates (H : Block S d c d 0 P) (h : 0<d) (p : Calc E u) :
    Regular E (fun y => S.cells (u y)*d) (fun y => expandGates P (u y) d) := by
  refine ⟨?_⟩
  intro Y G r i e n l
  let a := fun y => (Nat.div_lt_iff_lt_mul h).mpr (l y)
  let z : Y → Site S := fun y => ⟨u (r y),i y/d,a y⟩
  have atZ : At G z := ⟨p.lift e,n.div (.const d) (fun _ => h)⟩
  have b := (H.uniform atZ).get (Ext.refl G) (n.mod (.const d) (fun _ => h))
    (fun _ => Nat.mod_lt _ h)
  simpa only [expandGates,dite_eq_left (a _),z,id] using b

def bankAt (P : Site S → Gates) (x : Word) (v : Bits) (d j : Nat) :=
  run (expandGates P x d) (S.vars x) v (j*d)

theorem step_cell (P : Site S → Gates) (p : Site S) (v : Bits) (h : 0<d) :
    bankAt P p.word v d (p.pos+1) =
      run (P p) (base d p) (bankAt P p.word v d p.pos) d := by
  rw [bankAt,Nat.succ_mul,run_split]
  exact run_eq _ _ (fun _ l => at_gate P p h l)

theorem preserve_cell (P : Site S → Gates) (x : Word) (v : Bits) (_h : 0<d)
    (j k : Nat) (l : j≤k) :
    bankAt P x v d k (S.vars x+j*d-1) = bankAt P x v d j (S.vars x+j*d-1) :=
  run_stable _ _ _ (by have := S.live x;omega) (Nat.mul_le_mul_right _ l)

theorem values (H : Block S d (fun p v => S.val p.word p.pos v) d 0 P) (h : 0<d)
    (x : Word) (v : Bits) (k : Nat) (l : k<S.cells x) :
    bankAt P x v d (k+1) (S.vars x+(k+1)*d-1) = S.val x k v := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let p : Site S := ⟨x,k,l⟩
    have same : matchAt p d v (bankAt P x v d k) := by
      intro j b
      change j<S.vars x+k at b
      unfold link source
      dsimp only [p]
      by_cases g : j<S.vars x
      · rw [ite_eq_left g,ite_eq_left g]; exact run_before _ _ _ _ g
      rw [ite_eq_right g,ite_eq_right g,preserve_cell P x v h _ k (by omega)]
      exact ih _ (by omega) (by omega)
    have a := H.result p v (bankAt P x v d k) same
    rw [Nat.add_zero,← step_cell P p v h] at a
    simp only [base,p] at a
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact a

def Sheet.models (S : Sheet) (x : Word) :=
  Wiring.Rows.count (S.vars x) (S.val x (S.cells x-1))

theorem sheet_cnf (S : Sheet) (w : Built (S:=S) (fun p v => S.val p.word p.pos v)) :
    ∃ R : Word → CNF, Fast id (fun x => formulaCode (R x)) ∧ ∀ x, (R x).K=S.models x := by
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
  rw [snapshot_count,Sheet.models]
  apply congrArg (count (S.vars x))
  funext v
  have a := S.count x
  have e := values H h x v (S.cells x-1) (by omega)
  rw [show S.cells x-1+1=S.cells x by omega] at e
  exact e

end Layout
end Uniform

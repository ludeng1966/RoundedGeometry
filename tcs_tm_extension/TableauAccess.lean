import TableauRows

/-! Uniform multiplexers for primary inputs and the previous row. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace Tableau
open Layout
namespace Ver
variable {M : Ver} {z : X → Site M.sheet}

theorem coord (q : At E z) :
    Num E (fun x => M.timeIdx (z x)) ∧ Num E (fun x => M.colIdx (z x)) :=
  ⟨q.pos.div (M.width_fast q.word) (fun _ => M.width_pos _),
   q.pos.mod (M.width_fast q.word) (fun _ => M.width_pos _)⟩

theorem coordinates (q : At E z) :
    Num E (fun x => M.stack (z x).word (M.colIdx (z x))) ∧
    Num E (fun x => M.index (z x).word (M.colIdx (z x))) ∧
    Bit E (fun x => M.data (z x).word (M.colIdx (z x))) := by
  have a := (coord q).2.sub (.const M.code.length)
  have k := M.height_fast q.word
  have g := a.div k (fun _ => M.height_pos _)
  exact ⟨g.div (.const 2) (by intro;decide),a.mod k (fun _ => M.height_pos _),
    (g.mod (.const 2) (by intro;decide)).same (.const 1)⟩

def previousWire (M : Ver) (p : Pt M) (i : Nat) :=
  if M.timeIdx p=0 then 0 else M.vars p.word+M.prevIndex p i

theorem watch {i : Pt M → Nat} (p : Name i) (b : ∀ x, i x<M.width x.word) :
    Built (S:=M.sheet) (fun x v => M.row x.word (M.previous x v) (i x)) := by
  let a := fun x => M.previousWire x (i x)
  have d : Name a := by
    intro X E z h
    have t := (coord h).1
    have n := (t.pred.mul (M.width_fast h.word)).add (p h)
    exact (t.zeroTest.choose (.const 0) (h.vars.add n)).eq (by intro x;simp [a,previousWire,sheet,prevIndex])
  have l : ∀ x, a x < M.sheet.vars x.word + x.pos := by
    intro x
    change a x < M.vars x.word+x.pos
    unfold a previousWire
    split
    · unfold vars;omega
    rename_i u
    exact Nat.add_lt_add_left (index_ok x u (b x)).1 _
  have c : Built (S:=M.sheet) (fun x _ => decide (M.timeIdx x=0)) :=
    .flag (fun h => (coord h).1.zeroTest)
  apply (c.ite (.const false) (wire (j:=a) @d l)).eq
  intro x v
  by_cases e : M.timeIdx x=0
  · simp [e,prev_zero x v e]
  have j : ¬ M.vars x.word+M.prevIndex x (i x)<M.vars x.word := by omega
  simp only [e,decide_false,Bool.false_eq_true,↓reduceIte,source,a,previousWire,sheet,
    ite_eq_right j,Nat.add_sub_cancel_left]
  exact prev_entry x v e (b x)

theorem primary {i : Pt M → Nat} (p : Name i) (b : ∀ x, i x < M.vars x.word) :
    Built (S:=M.sheet) (fun x v => v (i x)) := by
  have l : ∀ x, i x < M.sheet.vars x.word + x.pos :=
    fun x => Nat.lt_of_lt_of_le (b x) (Nat.le_add_right ..)
  apply (wire (j:=i) @p l).eq
  intro x v
  exact ite_eq_left (b x)

theorem active (i : Nat) (h : i<M.code.length) :
    Built (S:=M.sheet) (fun x v => decide ((M.previous x v).1=i)) := by
  apply (watch (M:=M) (i:=fun _ => i) (fun _ => .const i)
    (fun x => Nat.lt_of_lt_of_le h (Nat.le_add_right ..))).eq
  intro x v; simp [row,h]

theorem inspect {a j : Pt M → Nat} {b : Pt M → Bool}
    (u : Name a) (q : Name j) (f : Flag b) (h : ∀ x, a x<tapes M.code) :
    Built (S:=M.sheet) (fun x v => see (M.previous x v).2 (a x) (j x) (b x)) := by
  let ix := fun x => min (j x) (M.height x.word-1)
  have t : ∀ x, ix x<M.height x.word := by
    intro x;unfold ix;have := M.height_pos x.word;omega
  let addr := fun x => M.address x.word (a x) (ix x) (b x)
  have r : Name addr := by
    intro X E z p
    have g := M.height_fast p.word
    exact ((Num.const M.code.length).add ((((u p).mul (.const 2)).add (f p).toNat).mul g)).add
      ((q p).min g.pred)
  have wide : Built (S:=M.sheet) (fun x _ => decide (j x<M.height x.word)) :=
    .flag (fun z => (q z).lt (M.height_fast z.word))
  apply (wide.ite (watch (M:=M) (i:=addr) @r
    (fun x => (M.address_ok _ _ _ (b x) (h x) (t x)).1)) (.const false)).eq
  intro x v
  obtain ⟨_,l,d,e,g⟩ := M.address_ok _ _ _ (b x) (h x) (t x)
  unfold addr row
  by_cases z : j x<M.height x.word
  · simp only [z,decide_true,↓reduceIte,ite_eq_right (Nat.not_lt.mpr l),d,e,g]
    rw [show ix x=j x by unfold ix;omega]
  have o := prev_size x v (a x)
  simp [z,see,symbol,List.getElem?_eq_none (by omega :
    ((M.previous x v).2 (a x)).length ≤ j x)]

end Ver
end Tableau
end Uniform

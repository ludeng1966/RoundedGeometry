import ReturnTime
import BitChunks

/-! Lists with variable-width entries. The element type, including
finite row indices, may vary with the input. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {A B : X → Type} {L M : (x : X) → List (A x)} {C : (x : X) → A x → Word}
variable {D : (x : X) → B x → Word} {p : (x : X) → A x → Bool} {z : (x : X) → A x}

def block {A : Type} (c : A → Word) (L : List A) :=
  L.flatMap fun a => TM.wrap (c a) []

namespace Block
variable {U V : Type} {c : U → Word} {l t : List U}

@[simp] theorem nil (c : U → Word) : block c [] = [] := rfl

@[simp] theorem cons (c : U → Word) (a : U) (l : List U) :
    block c (a::l) = TM.wrap (c a) (block c l) := by
  simp [block,TM.wrap]

@[simp] theorem append (c : U → Word) (l t : List U) :
    block c (l++t) = block c l ++ block c t := by simp [block]

theorem empty (c : U → Word) (l : List U) : (block c l).isEmpty=l.isEmpty := by
  cases l with
  | nil => rfl
  | cons a l => simp [TM.wrap,header]

theorem lower (c : U → Word) (l : List U) : l.length ≤ (block c l).length := by
  induction l <;> simp [TM.wrap] <;> omega

theorem sub (c : U → Word) (h : l.Sublist t) : (block c l).length ≤ (block c t).length := by
  induction h <;> simp [TM.wrap] <;> omega

theorem bound (c : U → Word) (l : List U) (h : ∀ a ∈ l, (c a).length ≤ n) :
    (block c l).length ≤ l.length*(2*n+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun b t => h b (by simp [t]))
    simp only [Block.cons,TM.wrap,List.length_cons,List.length_append,header_length]
    rw [Nat.succ_mul]
    omega

theorem indexed (l : List U) (f : U → Word) :
    ((List.range l.length).flatMap (fun i => if h : i<l.length then f l[i] else [])) =
      l.flatMap f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [show List.range (a::l).length=0::(List.range l.length).map Nat.succ from List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [List.length_cons,Nat.zero_lt_succ,↓reduceDIte,List.getElem_cons_zero,
      List.flatMap_cons]
    apply congrArg (f a ++ ·)
    rw [← ih]
    apply congrArg (fun f : Nat → Word => (List.range l.length).flatMap f)
    funext i
    by_cases e : i < l.length <;> simp [e]

end Block

def Roster (E : Env X) (C : (x : X) → A x → Word) (L : (x : X) → List (A x)) :=
  Calc E (fun x => block (C x) (L x))

theorem Roster.data (d : Roster E C L) : Calc E (fun x => block (C x) (L x)) := d
theorem Roster.lift (d : Roster E C L) (l : Ext E G r) :
    Roster G (fun y => C (r y)) (fun y => L (r y)) := d.data.lift l

theorem Roster.empty (d : Roster E C L) : Bit E (fun x => (L x).isEmpty) :=
  d.data.empty.eq (fun _ => Block.empty ..)

theorem Roster.drop (d : Roster E C L) (a : Num E f) :
    Roster E C (fun x => (L x).drop (f x)) := by
  apply Calc.loop (state:=fun x i => block (C x) ((L x).drop i)) a
    (d.data.eq (by simp)) d.data.size (fun x i _ => Block.sub _ (List.drop_sublist ..))
  intro Y G r j _ _ _ v
  apply (v.drop (v.front.succ.add v.front)).eq
  intro y
  rw [← List.tail_drop]
  cases (L (r y)).drop (j y) with
  | nil => rfl
  | cons a l =>
    simp only [Block.cons,TM.wrap,front_read,List.tail_cons]
    rw [← List.append_assoc,← show (header (C (r y) a).length ++ C (r y) a).length =
      (C (r y) a).length + 1 + (C (r y) a).length by simp,List.drop_left]

theorem Roster.length (d : Roster E C L) : Num E (fun x => (L x).length) := by
  let v := fun x j => min j (L x).length
  apply Num.eq (f:=fun x => v x (block (C x) (L x)).length) _
    (fun x => Nat.min_eq_right (Block.lower ..))
  apply Num.loop (v:=v) d.data.length ((Num.const 0).eq (by simp [v]))
    d.data.size (fun x j h => Nat.le_trans (Nat.min_le_left ..) h)
  intro Y G r j t _ k h
  apply (((d.lift t).drop k).empty.choose h h.succ).eq
  intro y
  simp [v]
  split <;> omega

theorem Roster.get (d : Roster E C L) (a : Num E f) (b : ∀ x, f x<(L x).length) :
    Calc E (fun x => C x ((L x).get ⟨f x,b x⟩)) := by
  apply (TM.split_wrap (v:=fun x => block (C x) ((L x).drop (f x+1))) _).1
  exact (d.drop a).data.eq (fun x => by rw [List.drop_eq_getElem_cons (b x),Block.cons];rfl)

end Uniform

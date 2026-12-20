import TrueWalk

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

structure State where
  env : Assignment
  first : Bool
  last : Bool

def silent : State := ⟨fun _ => False,false,false⟩
def rootState : State := ⟨fun _ => False,false,true⟩

/-- In a universal gate a successful inner arm pins the middle colour to
the entry. Otherwise we use the exit colour. Equal endpoints stay equal. -/
noncomputable def middle (f : Formula) (j : Nat) (s : State) : Bool :=
  open Classical in
  if Eval f j (assign s.env j true) then s.first else s.last

noncomputable def subState (f : Formula) (j : Nat) (s : State) (v : Bool) : State :=
  ⟨assign s.env j v,
    if f.universal j && !v then middle f j s else s.first,
    if f.universal j && v then middle f j s else s.last⟩

def Sound (f : Formula) (j : Nat) (a : Int) (s : State) :=
  s.first ≠ s.last → Active f j a s.env ∧ ¬ Eval f j s.env

theorem subState_sound (s : State) (odd : b%2 = 1)
    (h : Sound f (j+1) (parentIndex b) s) :
    Sound f j b (subState f j s (inner b)) := by
  intro diff
  have ne : s.first ≠ s.last := by
    intro e
    apply diff
    simp only [subState,middle,e]
    split <;> split <;> grind
  obtain ⟨v,bad⟩ := h ne
  refine ⟨v.descend odd,?_⟩
  rw [Eval] at bad
  change ¬ Eval f j (assign s.env j (inner b))
  cases e : f.universal j <;> cases t : inner b <;>
    simp only [subState,e,t,middle,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true] at diff bad ⊢ <;> grind

/-- Propagate labels to every block, including blocks outside the selected
tree. No branch through an even child is silently discarded. -/
noncomputable def descend (f : Formula) : Nat → Int → State
  | 0, a => if a = 1 then rootState else silent
  | d+1, a => if a%2 = 1 then
      subState f (f.n-(d+1)) (descend f d (parentIndex a)) (inner a)
    else silent

noncomputable def stateAt (f : Formula) (j : Nat) (a : Int) := descend f (f.n-j) a

theorem state_sound (h : ¬ Truth f) (valid : j ≤ f.n) (a : Int) :
    Sound f j a (stateAt f j a) := by
  have aux (d : Nat) (u : d ≤ f.n) (b : Int) :
      Sound f (f.n-d) b (descend f d b) := by
    induction d generalizing b with
    | zero =>
      rw [descend,Nat.sub_zero]
      split
      · subst b; exact fun _ => ⟨root_active f,h⟩
      exact fun bad => False.elim (bad rfl)
    | succ d ih =>
      rw [descend]
      split
      · rename_i odd
        apply subState_sound _ odd
        rw [show f.n-(d+1)+1 = f.n-d by omega]
        exact ih (by omega) _
      exact fun bad => False.elim (bad rfl)
  have := aux (f.n-j) (by omega) a
  rwa [show f.n-(f.n-j) = j by omega] at this

theorem child_state (n : j < f.n) (odd : b%2 = 1) :
    stateAt f j b = subState f j (stateAt f (j+1) (parentIndex b)) (inner b) := by
  unfold stateAt
  rw [show f.n-j = f.n-(j+1)+1 by omega,descend,ite_eq_left odd,
    show f.n-(f.n-(j+1)+1) = j by omega]

noncomputable def stationInk (f : Formula) (j : Nat) (a : Int) : Port → Bool
  | .low => (stateAt f j a).first
  | .mid => middle f (j-1) (stateAt f j a)
  | .high => (stateAt f j a).last

noncomputable def cutInk (f : Formula) : Ink := fun k j => stationInk f j (idx j k)

theorem gate_match (j : Nat) (f : Formula) (b : Int) (g : Gate)
    (valid : ValidBridge f (.wire j g)) (odd : b%2 = 1)
    (test : f.universal j = true → (inner b = true ↔ g.inner = true)) :
    stationInk f (j+1) (parentIndex b) g.parent = stationInk f j b g.child := by
  have rule := valid.2
  have n := valid.1
  cases g <;> cases v : f.universal j <;> cases h : inner b <;>
    simp [stationInk,Gate.parent,Gate.child,Gate.inner,child_state n odd,subState,h,v] at test rule ⊢

theorem Decoder.legal (d : Decoder G) (no : ¬ Truth f) : Legal G (cutInk f) := by
  constructor
  · intro k l j _ _ _ eq
    unfold cutInk
    rw [eq]
  intro k a l
  constructor
  · intro j g valid pass
    obtain ⟨selected,read⟩ := (d.wire a l valid).mp pass
    have odd := (selected_iff l j).mp selected
    have b := l.support j
    have parent := idx_unique (from_parent odd b)
    unfold cutInk
    rw [parent]
    exact gate_match j f (idx j k) g valid odd
      (fun u => (branch_value odd b).symm.trans (read u))
  intro all
  apply Classical.byContradiction
  intro diff
  obtain ⟨act,fail⟩ := state_sound no (j:=0) (by omega) (idx 0 k) diff
  obtain ⟨sel,m⟩ := act.at_leaf l (l.support 0)
  exact fail (m.mp ((d.matrix a l sel).mp all))

end Wiring

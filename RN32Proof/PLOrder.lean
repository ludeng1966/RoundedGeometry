import RN32Proof.PLCodes

open Lean.Grind Std
namespace RN.PL
variable {K I : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {L : List I} {f g h : I → K} {x y : K}

def step : Key I K → K
  | .lone t | .left _ t | .right _ t | .gap _ _ t => t
  | .hit _ => 0

def SameSlot (L : List I) (f : I → K) (k m : Key I K) :=
  ∀ b ∈ L, (atKey f k ≤ f b ↔ atKey f m ≤ f b) ∧
    (f b ≤ atKey f k ↔ f b ≤ atKey f m)

theorem Agree.slot (a : Agree L f g) {k m : Key I K} (v : Valid L f k) (w : Valid L f m)
    (same : SameSlot L f k m) : SameSlot L g k m := by
  intro b hb
  have c := a.compare v b hb
  have d := a.compare w b hb
  have e := same b hb
  exact ⟨c.1.symm.trans (e.1.trans d.1),c.2.symm.trans (e.2.trans d.2)⟩

private theorem slot_order {k m : Key I K} (v : Valid L f k) (w : Valid L f m)
    (same : SameSlot L f k m) :
    atKey f k ≤ atKey f m ↔ step k ≤ step m := by
  have diff (a b t u : K) (ab : a < b) :
      a+t*(b-a) ≤ a+u*(b-a) ↔ t ≤ u := by
    have := Field.IsOrdered.mul_le_mul_iff_of_pos_right (a:=t) (b:=u) (show 0 < b-a by grind)
    grind
  cases k <;> cases m <;> simp only [Valid, SameSlot, step, atKey] at *
  all_goals
    try have hv := scaled_gap v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
    try have hw := scaled_gap w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
    grind

theorem Agree.order (a : Agree L f g) {k m : Key I K} (v : Valid L f k) (w : Valid L f m) :
    atKey f k ≤ atKey f m ↔ atKey g k ≤ atKey g m := by
  by_cases c : SameSlot L f k m
  · exact (slot_order v w c).trans (slot_order (a.carry v) (a.carry w) (a.slot v w c)).symm
  have bad : ∃ i ∈ L, ¬ ((atKey f k ≤ f i ↔ atKey f m ≤ f i) ∧
      (f i ≤ atKey f k ↔ f i ≤ atKey f m)) := by
    apply Classical.byContradiction
    intro no
    exact c fun i hi => Classical.byContradiction fun e => no ⟨i,hi,e⟩
  obtain ⟨b,hb,n⟩ := bad
  have := a.compare v b hb
  have := a.compare w b hb
  grind

theorem Agree.unique (a : Agree L f g) {k m : Key I K} (v : Valid L f k) (w : Valid L f m)
    (eq : atKey f k = atKey f m) : atKey g k = atKey g m := by
  have := a.order v w
  have := a.order w v
  grind

end RN.PL

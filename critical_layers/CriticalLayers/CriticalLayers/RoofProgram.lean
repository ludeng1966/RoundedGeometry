import CriticalLayers.CommonField

/-! A second independent endpoint. Clip the upper vertical face at
y=9 (a tie included by the higher rank). Only room words change there.
The original floor construction and its box remain available unchanged. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
namespace Roof
variable {V : Type} {n : Nat} [DecidableEq V]
variable {L : Layout V (Fin 1) n 1} {G H : Net V (Fin 1)} {i j k : V}
variable {x y z : VecD K (n+1+1)} {r t u : K} {b b' : V → Bool}

attribute [local instance] Semiring.natCast Ring.intCast

def upper (L : Layout V (Fin 1) n 1) :=
  L.pack (3:Rat) (fun _ => 24) (fun _ => 9)

def band (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (b : V → Bool)
    (a : Code V) (k : Fin (n+1+1)) :=
  if a.1.1 = a.1.2 ∧ b a.1.1 = false ∧ k = L.Y 0 then openRoof else bands L G a k

def row (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (b : V → Bool) (a : Code V) :=
  (List.finRange (n+1)).map fun k => mkGate k.succ (band L G b a k.succ)

def program (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (b : V → Bool) :
    Program (n+1+1) :=
  ⟨fun _ => binary32,absolute L G (lowerBox L false),absolute L G (upper L),
    (codes L G).map (row L G b)⟩

theorem star (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (b : V → Bool) :
    Star (program L G b) ∧
    (program L G b).words.length = (makeProgram L G).words.length := by
  refine ⟨⟨fun _ => rfl,?_⟩,by simp [program,makeProgram]⟩
  intro w h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  refine ⟨by simp [row],by simp [row,mkGate],?_⟩
  intro g m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  refine ⟨rfl,Fin.succ_ne_zero _,rfl,?_⟩
  change (band L G b a k.succ).Good
  unfold band
  split
  · exact roof_rank.1
  exact good_band L G a _

theorem cast9 : ratLineD (K:=K) 9 = 9 := by
  have h := lift_int (K:=K) 9
  simp only [Rat.intCast_ofNat] at h
  grind

theorem clip (floor : G.inside = false) :
    (∀ k, ratLineD (absolute L G (lowerBox L false) k) ≤ absolute L G x k ∧
      absolute L G x k ≤ ratLineD (absolute L G (upper L) k)) ↔
      InBox L G.inside 0 x ∧ x (L.Y 0) ≤ 9 := by
  have eq (k) : ratLineD (absolute L G (lowerBox L false) k) ≤ absolute L G x k ∧
      absolute L G x k ≤ ratLineD (absolute L G (upper L) k) ↔
      ratLineD (lowerBox L false k) ≤ x k ∧ x k ≤ ratLineD (upper L k) := by
    change embedPointD _ k ≤ _ ∧ _ ≤ embedPointD _ k ↔ _
    rw [lift_abs,lift_abs]
    unfold absolute embedPointD; grind
  simp only [eq,floor]
  constructor
  · intro m
    have v := m (L.Y 0)
    simp [lowerBox,upper,rationalLineD.zero,cast9,baseLo] at v
    refine ⟨⟨?_,?_,?_⟩,v.2⟩
    · have := m 0; simp [lowerBox,upper,castN3,cast3] at this; grind
    · intro i
      have := m (L.X i)
      simp [lowerBox,upper,castN8,cast24] at this; grind
    intro e
    rw [show e = 0 by omega]
    simp [baseLo,baseHi]
    grind
  rintro ⟨⟨a,h,v⟩,m⟩
  refine L.coords ?_ ?_ ?_
  · simp [lowerBox,upper,castN3,cast3]; grind
  · intro i; simp [lowerBox,upper,castN8,cast24]; have := h i; grind
  intro e
  rw [show e = 0 by omega]
  have := v 0
  simp [lowerBox,upper,baseLo,rationalLineD.zero,cast9] at *
  grind

variable {v o : VecD Int (n+1+1)} {a : Code V}

theorem read_upper (floor : G.inside = false) (box : InBox L G.inside 0 x)
    (h : Readout L G x v o) : openRoof.Has (o (L.Y 0)) ↔ x (L.Y 0) < 9 := by
  have y := box.2.2 0
  simp [floor,baseLo,baseHi] at y
  obtain ⟨i,j,u,w,_,p⟩ := vertical_full (by grind : 0 ≤ x (L.Y 0)) (by grind)
  have inp := h.inputs (L.Y 0)
  simp [absolute,origin,originY,floor] at inp
  have e := round_unique u inp
  subst i
  rwa [round_unique (h.ys 0).1 w]

theorem row_iff (floor : G.inside = false) (box : InBox L G.inside 0 x)
    (h : Readout L G x v o) :
    (∀ g ∈ row L G b a, g.Pass (centres K v)) ↔
      (∀ g ∈ word L G a, g.Pass (centres K v)) ∧
      (a.1.1 = a.1.2 → x (L.Y 0) < 9 ∨ b a.1.1 = true) := by
  have cond := read_upper floor box h
  have newpass : (mkGate (L.Y 0) openRoof).Pass (centres K v) ↔ x (L.Y 0) < 9 :=
    (pass_iff h.anchor (h.ys 0).1 _).trans cond
  have oldpass (eq : a.1.1 = a.1.2) :
      (mkGate (L.Y 0) (bands L G a (L.Y 0))).Pass (centres K v) := by
    apply (pass_iff h.anchor (h.ys 0).1 _).mpr
    simp only [bands,Layout.at_y,yBand,eq,true_or,ite_true]
    exact (h.ys 0).2.1
  simp only [row,word,List.forall_mem_map,List.mem_finRange,forall_const]
  constructor
  · intro f
    constructor
    · intro k
      have ok := f k
      unfold band at ok
      split at ok
      · next m => rw [m.2.2]; exact oldpass m.1
      exact ok
    intro e
    cases u : b a.1.1 with
    | true => exact .inr rfl
    | false =>
      have mem (k : Fin (n+1+1)) (ne : k ≠ 0) :
          (mkGate k (band L G b a k)).Pass (centres K v) := by
        cases k using Fin.cases with
        | zero => contradiction
        | succ j => exact f j
      have ok := mem (L.Y 0) (Fin.succ_ne_zero _)
      rw [band,ite_eq_left (show a.1.1 = a.1.2 ∧ b a.1.1 = false ∧ L.Y 0 = L.Y 0
        from ⟨e,u,rfl⟩)] at ok
      exact .inl (newpass.mp ok)
  rintro ⟨f,more⟩ k
  unfold band
  split
  · next m =>
    rw [m.2.2]
    exact newpass.mpr ((more m.1).resolve_right (by rw [m.2.1]; decide))
  exact f k

end Roof
end Station
end CriticalLayers

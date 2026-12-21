import GuardStream
import SliceAtlas

/-! Interleave real centres with their midpoint walls. RN.Seg uses odd
wall addresses and even centre addresses. The width test below works
also when the domain clip terminates exactly at an owned tie. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
variable {i j : Int} {t : Fin 3} {s : Seg} {x : K}

def mesh (K : Type) [Field K] (F : Rank.Format) (n : Int) :=
  if n%2=0 then centre (unitOf K F) F (n/2) else wall (unitOf K F) F (n/2)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mesh_left (F : Rank.Format) (i : Int) :
    mesh K F (2*i-1) = wall (unitOf K F) F (i-1) := by
  simp [mesh,show (2*i-1)/2=i-1 by omega]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mesh_right (F : Rank.Format) (i : Int) :
    mesh K F (2*i+1) = wall (unitOf K F) F i := by
  simp [mesh,show (2*i+1)/2=i by omega]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mesh_center (F : Rank.Format) (i : Int) :
    mesh K F (2*i) = centre (unitOf K F) F i := by
  simp [mesh]

theorem mesh_step (F : Rank.Format) (n : Int) : mesh K F n < mesh K F (n+1) := by
  have d := Unified.unit_pos (K:=K) F
  by_cases h : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    rw [mesh_center,mesh_right]; have := gap d F m; grind
  obtain ⟨m,rfl⟩ : ∃ m, n=2*m-1 := ⟨n/2+1,by omega⟩
  rw [mesh_left,show 2*m-1+1=2*m by omega,mesh_center]
  have := around d F m; grind

theorem mesh_strict (F : Rank.Format) (h : i < j) : mesh K F i < mesh K F j := by
  generalize e : (j-i-1).toNat = n
  induction n generalizing j with
  | zero => rw [show j=i+1 by omega]; exact mesh_step _ _
  | succ n ih =>
    have a := ih (j:=j-1) (by omega) (by omega)
    have b := mesh_step (K:=K) F (j-1)
    rw [Int.sub_add_cancel] at b
    grind

theorem in_mesh (F : Rank.Format) (s : Seg) (x : K) :
    InAxis (mesh K F) s x ↔
      ∃ i, s.a ≤ i ∧ i ≤ s.b ∧ Cell (unitOf K F) F i x := by
  have d := Unified.unit_pos (K:=K) F
  rw [InAxis,mesh_left,mesh_right]
  constructor
  · rintro ⟨l,r,left,right⟩
    have ord : s.a ≤ s.b := by
      by_cases h : s.a ≤ s.b
      · exact h
      by_cases e : s.a-1=s.b
      · rw [e] at l left
        have p := left (by grind); have q := right (by grind); omega
      have := skips d F (show s.b < s.a-1 by omega)
      grind
    have u := skips d F (show s.a-1 < s.b by omega)
    by_cases e : x = wall (unitOf K F) F (s.a-1)
    · exact ⟨s.a,by omega,ord,.inr ⟨e.symm,(Rank.parity _ _).mpr (left e)⟩,
        .inl (by have := skips d F (show s.a-1 < s.a by omega); grind)⟩
    by_cases v : x = wall (unitOf K F) F s.b
    · exact ⟨s.b,ord,by omega,.inl (by have := skips d F (show s.b-1<s.b by omega); grind),
        .inr ⟨v,(Rank.parity _ _).mpr (right v)⟩⟩
    exact Clip.interior_rank d ord (by grind) (by grind)
  rintro ⟨i,a,b,c⟩
  simp only [Cell,Rank.parity] at c
  have := monotone d F (show s.a-1 ≤ i-1 by omega)
  have := monotone d F b
  refine ⟨by grind,by grind,?_,?_⟩
  · intro e
    by_cases h : i=s.a
    · subst i; grind
    have := skips d F (show s.a-1 < i-1 by omega)
    grind
  intro e
  by_cases h : i=s.b
  · subst i; grind
  have := skips d F (show i < s.b by omega)
  grind

def bandOK (I : Instance) (t : Fin 3) (σ : Bool) (s : Seg) : Bool :=
  decide (s.a ≤ s.b) && (!σ ||
    (decide (I.body.lo t < I.body.hi t) &&
     (!(s.a == (box I t).b) || decide (Unified.cut (fmt I) ((box I t).b-1) < I.body.hi t)) &&
     (!(s.b == (box I t).a) || decide (I.body.lo t < Unified.cut (fmt I) (box I t).a))))

def window (I : Instance) (t : Fin 3) (σ : Bool) (x : K) : Prop :=
  if σ then ratLineD (I.body.lo t) < x ∧ x < ratLineD (I.body.hi t)
  else ratLineD (I.body.lo t) ≤ x ∧ x ≤ ratLineD (I.body.hi t)

def coreAxis (F : Rank.Format) (σ : Bool) (s : Seg) (x : K) :=
  if σ then mesh K F (2*s.a-1) < x ∧ x < mesh K F (2*s.b+1)
  else InAxis (mesh K F) s x

def boundedAxis (I : Instance) (t : Fin 3) (s : Seg) :=
  (box I t).a ≤ s.a ∧ s.b ≤ (box I t).b

theorem band_order (v : bandOK I t σ s) : s.live := by
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1

theorem band_read (ok : I.Legal) (a : boundedAxis I t s) (σ : Bool) :
    bandOK I t σ s ↔ Clip.live σ (Clip.strip (unitOf K (fmt I)) (fmt I)
      (ratLineD (I.body.lo t)) (ratLineD (I.body.hi t)) s.a s.b) := by
  cases σ
  · rw [Clip.nonempty (clipped ok t) a.1 a.2]; simp [bandOK]
  rw [Clip.positive_width (clipped ok t) a.1 a.2]
  simp only [bandOK,← lift_cut,rat_ltD,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
  grind

theorem band_point (ok : I.Legal) (a : boundedAxis I t s) (v : bandOK I t σ s) :
    ∃ x : K, window I t σ x ∧ coreAxis (fmt I) σ s x := by
  have h := (band_read (K:=K) ok a σ).mp v
  cases σ
  · obtain ⟨x,l,u,c⟩ := h
    exact ⟨x,⟨l,u⟩,(in_mesh _ _ _).mpr c⟩
  obtain ⟨x,y,⟨l,_,u⟩,⟨_,r,z⟩,xy⟩ := h
  obtain ⟨xl,_⟩ := (in_mesh _ s x).mpr u
  have yr := ((in_mesh _ s y).mpr z).2.1
  exact ⟨(x+y)/2,by simp only [window,coreAxis,↓reduceIte]; grind⟩

theorem band_present (v : window I t σ x) (m : InAxis (mesh K (fmt I)) s x) :
    bandOK I t σ s := by
  obtain ⟨i,lo,hi,_⟩ := (in_mesh _ s x).mp m
  cases σ
  · simp [bandOK,show s.a ≤ s.b by omega]
  rw [InAxis,mesh_left,mesh_right,← lift_cut,← lift_cut] at m
  simp only [window,↓reduceIte] at v
  have l : I.body.lo t < I.body.hi t := (rat_ltD (K:=K) ..).mp (by grind)
  have r : Unified.cut (fmt I) (s.a-1) < I.body.hi t := (rat_ltD (K:=K) ..).mp (by grind)
  have u : I.body.lo t < Unified.cut (fmt I) s.b := (rat_ltD (K:=K) ..).mp (by grind)
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne]
  grind

theorem window_weak (v : window I t σ x) :
    ratLineD (I.body.lo t) ≤ x ∧ x ≤ ratLineD (I.body.hi t) := by
  unfold window at v; split at v <;> grind

end Wiring.Phase.Guards.Front

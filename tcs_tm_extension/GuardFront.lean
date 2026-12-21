import GuardCertificate
import Unified.PromiseLanguages

/-! Read the existing finite-rank star codec. This stage uses the actual
input format, rational box and probe coordinates. No precomputed ranks,
probe flags, active spacings or symbolic phase certificates are inputs. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {i j : Int} {x y δ : K}

theorem cell_order (d : 0 < δ) (v : RealAxis.Cell δ F i x)
    (w : RealAxis.Cell δ F j y) (l : x ≤ y) : i ≤ j := by
  by_cases eq : x=y
  · subst y; exact Int.le_of_eq (RealAxis.unique d v w)
  by_cases h : i ≤ j
  · exact h
  have := RealAxis.monotone d F (show j ≤ i-1 by omega)
  unfold RealAxis.Cell at v w
  grind

def fmt (I : Instance) := I.body.input 0
def start (I : Instance) (t : Fin 3) := quickIndex (fmt I) (I.body.lo t)
def stop (I : Instance) (t : Fin 3) := quickIndex (fmt I) (I.body.hi t)
def box (I : Instance) (t : Fin 3) : Axis :=
  ⟨start I t,max (start I t) (stop I t),by omega⟩
def H (I : Instance) := ((box I 0).b-(box I 0).a).toNat

def flanks (I : Instance) (x : Rat) :=
  let i := quickIndex (fmt I) x
  let j := if x = Unified.cut (fmt I) (i-1) then i-1
           else if x = Unified.cut (fmt I) i then i+1 else i
  [(i-start I 0).toNat,(j-start I 0).toNat]

def rows (I : Instance) : List (Unified.Gate 3) → List Rule
  | [u,v] => [lo (box I 1) u.lo,hi (box I 1) u.hi,lo (box I 2) v.lo,hi (box I 2) v.hi]
  | _ => []

def extract (I : Instance) : Input :=
  ⟨fmt I,start I 0,I.body.words.flatMap (rows I),
    0::H I::flanks I (I.source 0) ++ flanks I (I.target 0)⟩

theorem legal_parts (ok : I.Legal) :
    (∀ t, I.body.input t = fmt I) ∧
    (∀ row ∈ I.body.words, ∃ u v, row=[u,v] ∧ GuardAt (fmt I) 1 u ∧ GuardAt (fmt I) 2 v) ∧
    ∀ t, Unified.Inside (fmt I) (I.body.lo t) ∧ Unified.Inside (fmt I) (I.body.hi t) ∧
      I.body.lo t ≤ I.body.hi t := by
  obtain ⟨f,a,b,w⟩ := ok
  have e : fmt I = f := a 0
  rw [e]
  exact ⟨a,b,fun t => ⟨(w t).1,(w t).2.1,by have := w t; grind⟩⟩

theorem endpoints (ok : I.Legal) (t : Fin 3) :
    let f := fmt I
    let B := box I t
    Frame.Rounds (unitOf K f) f (ratLineD (I.body.lo t)) B.a ∧
    Frame.Rounds (unitOf K f) f (ratLineD (I.body.hi t)) B.b := by
  obtain ⟨l,h,v⟩ := (legal_parts ok).2.2 t
  have a := (inside_iff _ _).mp l
  have b := (inside_iff _ _).mp h
  have u := (extended_iff (K:=K) a).mp rfl
  have w := (extended_iff (K:=K) b).mp rfl
  have t := cell_order (Unified.unit_pos _) u w ((rationalLineD.order ..).mpr v)
  simp only [box,start,stop,quick_eq,Int.max_eq_right t]
  exact ⟨⟨a,u⟩,b,w⟩

theorem in_box (ok : I.Legal) (t : Fin 3)
    (l : ratLineD (I.body.lo t) ≤ x) (h : x ≤ ratLineD (I.body.hi t))
    (r : Frame.Rounds (unitOf K (I.body.input t)) (I.body.input t) x i) :
    (box I t).a ≤ i ∧ i ≤ (box I t).b := by
  rw [(legal_parts ok).1 t] at r
  obtain ⟨a,b⟩ := endpoints (K:=K) ok t
  exact ⟨cell_order (Unified.unit_pos _) a.2 r.2 l,cell_order (Unified.unit_pos _) r.2 b.2 h⟩

theorem flanking (I : Instance) (p : Rat) (v : Unified.Inside (fmt I) p)
    (l : Unified.cut (fmt I) (i-1) ≤ p) (h : p ≤ Unified.cut (fmt I) i) :
    (i-start I 0).toNat ∈ flanks I p := by
  let f := fmt I
  let j := extended f p
  have c := (extended_iff (K:=Rat) ((inside_iff _ _).mp v)).mp rfl
  rw [real_cell,left_iff,left_iff] at c
  have a : Unified.cut f (j-1) ≤ p ∧ p ≤ Unified.cut f j := by
    unfold j f; grind
  change Unified.cut f (i-1) ≤ p at l
  change p ≤ Unified.cut f i at h
  have u : j-1 ≤ i := by
    apply Classical.byContradiction
    intro z
    have := cut_strict f (show i < j-1 by omega); grind
  have w : i ≤ j+1 := by
    apply Classical.byContradiction
    intro z
    have := cut_strict f (show j < i-1 by omega); grind
  unfold flanks
  rw [quick_eq]
  change _ ∈ [(j-start I 0).toNat, ((if p = Unified.cut f (j-1) then j-1
    else if p = Unified.cut f j then j+1 else j)-start I 0).toNat]
  rcases (show i=j ∨ i=j-1 ∨ i=j+1 by omega) with e|e|e
  · simp [e]
  · rw [e] at h ⊢
    simp [show p = Unified.cut f (j-1) by grind]
  rw [e,show j+1-1=j by omega] at l
  have := cut_strict f (show j-1<j by omega)
  simp [e,show Unified.cut f j ≠ Unified.cut f (j-1) by grind,show p = Unified.cut f j by grind]

def between (I : Instance) (t : Fin 3) (u : Unified.Gate 3) (v : VecD Int 3) :=
  let y := tick (fmt I) (v 0)
  rankAt (fmt I) (lo (box I t) u.lo) y ≤ v t ∧ v t ≤ rankAt (fmt I) (hi (box I t) u.hi) y

theorem gate_iff (ok : I.Legal) {t : Fin 3} {u : Unified.Gate 3} (g : GuardAt (fmt I) t u)
    (v : VecD Int 3) (r : (box I t).a ≤ v t ∧ v t ≤ (box I t).b) :
    between I t u v ↔ u.Pass (Gate.centres K I.body.input v) := by
  obtain ⟨a,b,e,w,ord,z⟩ := g
  simp only [between]
  have h := real_guard_iff (Unified.unit_pos (K:=K) (fmt I)) (fmt I) (box I t) _ _ (v 0) ord r.1 r.2
  simp only [Gate.Pass,Gate.centres,a,b,e,(legal_parts ok).1]
  rw [h]
  constructor
  · rintro ⟨k,l,h,c⟩
    exact ⟨k,⟨by unfold Frame.FiniteRank at *; omega,c⟩,l,h⟩
  rintro ⟨k,h,l,r⟩
  exact ⟨k,l,r,h.2⟩

def cutRegion (I : Instance) (x : VecD K 3) :=
  (∀ t, ratLineD (I.body.lo t) ≤ x t ∧ x t ≤ ratLineD (I.body.hi t)) ∧
    ∃ v : VecD Int 3,
      (∀ t, Frame.Rounds (unitOf K (I.body.input t)) (I.body.input t) (x t) (v t)) ∧
      ∃ u w, [u,w] ∈ I.body.words ∧ between I 1 u v ∧ between I 2 w v

theorem region_eq (ok : I.Legal) : cutRegion (K:=K) I = I.body.Region := by
  funext x
  apply propext
  unfold cutRegion Program.Region
  refine and_congr_right fun b => exists_congr fun v => and_congr_right fun r => ?_
  have bounds (t : Fin 3) := in_box ok t (b t).1 (b t).2 (r t)
  constructor
  · rintro ⟨u,w,h,l,t⟩
    obtain ⟨u',w',eq,m,n⟩ := (legal_parts ok).2.1 _ h
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,rfl,_⟩ := eq
    refine ⟨[u,w],h,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact (gate_iff ok m v (bounds _)).mp l
    exact (gate_iff ok n v (bounds _)).mp t
  rintro ⟨row,h,m⟩
  obtain ⟨u,w,rfl,e,f⟩ := (legal_parts ok).2.1 _ h
  exact ⟨u,w,h,(gate_iff ok e v (bounds _)).mpr (m u (by simp)),
    (gate_iff ok f v (bounds _)).mpr (m w (by simp))⟩

end Wiring.Phase.Guards.Front

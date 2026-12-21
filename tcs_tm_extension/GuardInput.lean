import GuardClips

open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint DAG
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Bits.Stream} {i : Int} {p : Rat}

theorem clipped (ok : I.Legal) (t : Fin 3) :
    Clip.Box (unitOf K (fmt I)) (fmt I) (ratLineD (I.body.lo t)) (ratLineD (I.body.hi t)) (box I t) :=
  ⟨Unified.unit_pos _, (rationalLineD.order ..).mpr ((legal_parts ok).2.2 t).2.2,
    (endpoints ok t).1.2,(endpoints ok t).2.2⟩

theorem read_width (ok : I.Legal) {u v : (extract I).Key} {t : Fin 3}
    (a : u.1.val.axis = box I t) (b : v.1.val.axis = box I t)
    (l : u.1.val.bump = true) (r : v.1.val.bump = false) (j : Nat) (σ : Bool) :
    let g := extract I
    let L := ratLineD (K:=K) (I.body.lo t)
    let U := ratLineD (K:=K) (I.body.hi t)
    let w := RealAxis.wall (unitOf K g.fmt) g.fmt
    Clip.recorded (g.seam j) u v σ (L<U) (w ((box I t).b-1)<U) (L<w (box I t).a) ↔
      Clip.live σ (Clip.strip (unitOf K g.fmt) g.fmt L U (g.read j u) (g.read j v)) := by
  let g := extract I
  have low := (locate_ok g.fmt u.1.val (g.Y (j+u.2.toNat))).2.1
  have high := (locate_ok g.fmt v.1.val (g.Y (j+v.2.toNat))).2.2.1
  rw [a] at low
  rw [b] at high
  apply Clip.read_live (g:=g) (clipped ok t) a b
  · change _ ≤ rankAt g.fmt _ _
    rw [rankAt,l,Bool.toNat_true]; omega
  change rankAt g.fmt _ _ ≤ _
  rw [rankAt,r,Bool.toNat_false]; omega

theorem pin_marks (ok : I.Legal) (probe : p = I.source 0 ∨ p = I.target 0)
    (l : Unified.cut (fmt I) (i-1) ≤ p) (h : p ≤ Unified.cut (fmt I) i) :
    (i-start I 0).toNat ∈ (extract I).marks := by
  have v : Unified.Inside (fmt I) p := by
    obtain ⟨f,s,_,t⟩ := ok
    rw [show fmt I = f from s 0]
    have := t 0
    unfold Unified.Inside at *
    grind
  have m := flanking I p v l h
  simp only [extract,List.mem_cons,List.mem_append]
  rcases probe with rfl|rfl <;> simp [m]

/-- All four cuts are present for every row, even with duplicate gates. -/
theorem row_keys {u v : Unified.Gate 3} (m : [u,v] ∈ I.body.words) :
    lo (box I 1) u.lo ∈ (extract I).rules ∧ hi (box I 1) u.hi ∈ (extract I).rules ∧
    lo (box I 2) v.lo ∈ (extract I).rules ∧ hi (box I 2) v.hi ∈ (extract I).rules := by
  simp only [extract,List.mem_flatMap]
  exact ⟨⟨_,m,by simp [rows]⟩,⟨_,m,by simp [rows]⟩,
    ⟨_,m,by simp [rows]⟩,⟨_,m,by simp [rows]⟩⟩

def bands (I : Instance) (t : Fin 3) :=
  (band (fmt I) (box I t).b - band (fmt I) (box I t).a).toNat + 1

def cap (I : Instance) :=
  bands I 0 + I.body.words.length * (14*(bands I 1+bands I 2+2)) + 12

theorem size (ok : I.Legal) :
    (extract I).rules.length = 4*I.body.words.length ∧ (extract I).runBound (H I) = cap I := by
  have cost (t : Fin 3) : allowance (fmt I) (box I t) = 7*(bands I t+1) := by
    have := band_mono (fmt I) (box I t).valid
    unfold bands allowance; omega
  have rows_ok (L : List (List (Unified.Gate 3))) (m : ∀ w ∈ L, w ∈ I.body.words) :
      (L.flatMap (rows I)).length = 4*L.length ∧
      Input.sum (L.flatMap (rows I)) (fun c => allowance (fmt I) c.axis) =
        L.length * (14*(bands I 1+bands I 2+2)) := by
    induction L with
    | nil => simp [Input.sum]
    | cons w ws ih =>
      obtain ⟨u,v,rfl,_⟩ := (legal_parts ok).2.1 w (m w (by simp))
      obtain ⟨eq,h⟩ := ih (fun x p => m x (by simp [p]))
      unfold Input.sum at h ⊢
      simp only [List.flatMap_cons,rows,List.cons_append,List.nil_append,List.length_cons,
        List.map_cons,List.sum_cons,lo,hi,cost,Nat.succ_mul ws.length]
      omega
  obtain ⟨r,t⟩ := rows_ok I.body.words (fun _ m => m)
  have last : (extract I).anchor (H I) = (box I 0).b := by
    have := (box I 0).valid
    change (box I 0).a + ((H I):Int) = _
    unfold H; omega
  have first : (extract I).anchor 0 = (box I 0).a := by simp [Input.anchor,extract,box]
  have marks : (extract I).marks.length = 6 := rfl
  refine ⟨r,?_⟩
  unfold Input.runBound Input.block cap
  rw [last,first,marks]
  change (band (fmt I) (box I 0).b-band (fmt I) (box I 0).a).toNat +
    Input.sum (I.body.words.flatMap (rows I)) (fun c => allowance (fmt I) c.axis) + _ + _ = _
  rw [t]
  unfold bands; omega

def prepare (s : Bits.Stream) : Option (List Input.Run) := do
  let I ← readBits3 s
  if Classify.legal I then some ((extract I).runs (H I)) else none

/-- A source-level statement for the paper's codec, both probes and
arbitrary rational clips. H counts seams. In the one-slice case the
trace is empty and the extra singleton summary must be evaluated directly. -/
theorem guard_certificate (decoded : readBits3 s = some I) (ok : I.Legal) :
    let g := extract I
    let n := H I
    prepare s = some (g.runs n) ∧ (g.runs n).length ≤ cap I ∧
    stitch (g.split n) = g.word 0 n ∧ SplitAt (Levels (steps n) (g.D n)) (g.split n) ∧
    Fits (g.word 0 n)
      (min (2*n) ((g.runs n).length * (2*(2*steps n+281)*70^(g.D n)+4))) := by
  obtain ⟨b,h,c⟩ := (extract I).certificate (H I)
  rw [(size ok).2,Input.split,Input.blocks,List.length_map] at b
  exact ⟨by simp [prepare,decoded,Classify.legal_iff,ok],b,h,c,(extract I).compress_input _⟩

end Wiring.Phase.Guards.Front

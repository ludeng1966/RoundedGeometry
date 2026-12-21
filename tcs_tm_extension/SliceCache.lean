import Theorem32
import SliceOffsets

/-! Cache the three clips, the two probe flags and per-row rank
endpoints. Each table of row records is materialized once for a leaf.
Unmarked seams skip all attachment checks. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
variable {s : Letter I} {u v : Strand I} {j : Nat}
open DAG

structure Faces where
  interval : Axis
  wide : Bool
  lower : Bool
  upper : Bool

def faces (I : Instance) (t : Fin 3) : Faces :=
  let a := box I t
  ⟨a,decide (I.body.lo t < I.body.hi t),decide (Unified.cut (fmt I) (a.b-1) < I.body.hi t),
    decide (I.body.lo t < Unified.cut (fmt I) a.a)⟩

def bandFlag (f : Faces) (σ : Bool) (s : Seg) :=
  decide (s.a ≤ s.b) && (!σ || (f.wide && (!(s.a == f.interval.b) || f.lower) &&
      (!(s.b == f.interval.a) || f.upper)))

def fastSeg (F : Rank.Format) (y : Int) (a : Axis) (u : Unified.Gate 3) : Seg :=
  ⟨rankAt F (lo a u.lo) y,rankAt F (hi a u.hi) y⟩

def localBox (I : Instance) (f : Fin 3 → Faces) (a : Tag I) : RN.Box 3 :=
  let k := (f 0).interval.a + (a.1:Int)
  let y := tick (fmt I) k
  let pair := gates I a.2
  Frame.triple ⟨k,k⟩ (fastSeg (fmt I) y (f 1).interval pair.1)
    (fastSeg (fmt I) y (f 2).interval pair.2)

structure Record where
  ranges : RN.Box 3
  on : Bool
  source : Bool
  target : Bool

def Record.pin (r : Record) (b : Bool) := if b then r.target else r.source

def recordAt (I : Instance) (σ : Bool) (f : Fin 3 → Faces) (n : Nat)
    (j : Nat) (marked : Bool) (u : Strand I) : Record :=
  let a := shift j u
  let B := localBox I f a
  let enabled := decide (a.1 ≤ n) && (List.finRange 3).all fun t => bandFlag (f t) σ (B t)
  ⟨B,enabled,marked && belongs I σ false a,marked && belongs I σ true a⟩

def probeFlag (I : Instance) (σ : Bool) := (pinOK I σ false,pinOK I σ true)

def cacheLive (pins : Bool × Bool) (r : Strand I → Record) : Boundary I → Bool
  | .inl b => if b then pins.2 else pins.1
  | .inr a => (r a).on

def cacheEdge (σ : Bool) (r : Strand I → Record) : Boundary I → Boundary I → Bool
  | .inl b, .inl c => b == c
  | .inl b, .inr a => (r a).pin b
  | .inr a, .inl b => (r a).pin b
  | .inr a, .inr t => touch σ (r a).ranges (r t).ranges

@[noinline] def withRows {X : Type} (I : Instance) (r : Strand I → Record)
    (k : (Strand I → Record) → X) :=
  withMemo (fun i => r (false,i)) fun l =>
    withMemo (fun i => r (true,i)) fun h =>
      k (fun u => if u.1 then h u.2 else l u.2)

theorem withRows_eq {X : Type} (I : Instance) (r : Strand I → Record)
    (k : (Strand I → Record) → X) : withRows I r k = k r := by
  simp only [withRows,withMemo_eq]
  apply congrArg k; funext u
  rcases u with ⟨b,i⟩; cases b <;> rfl

def fastLeaf (I : Instance) (σ : Bool) (f : Fin 3 → Faces) (n : Nat)
    (pins : Bool × Bool) (marks : List Nat) (j : Nat) : Slices.State (Row I) :=
  let tagged := decide (j ∈ marks ∨ j+1 ∈ marks)
  withRows I (recordAt I σ f n j tagged) fun r =>
    Slices.base (rowList I) fun p q =>
      cacheLive pins r p && (cacheLive pins r q && cacheEdge σ r p q)

abbrev recAt (I : Instance) (σ : Bool) (j : Nat) :=
  recordAt I σ (faces I) (H I) j (decide (j ∈ (extract I).marks ∨ j+1 ∈ (extract I).marks))

theorem cache_live (σ : Bool) (j : Nat) (p : Boundary I) :
    cacheLive (probeFlag I σ) (recAt I σ j) p ↔ present I σ (place j (j+1) p) := by
  rcases p with b|a
  · cases b <;> exact Iff.rfl
  rw [place_row,present]
  exact (show (decide ((shift j a).1 ≤ H I) && up I σ (shift j a)) = true ↔ _
    by simp)

theorem cache_pin (ok : I.Legal) (σ b : Bool) (j : Nat) (u : Strand I) :
    (recAt I σ j u).pin b ↔ belongs I σ b (shift j u) := by
  have valid : belongs I σ b (shift j u) → j ∈ (extract I).marks ∨ j+1 ∈ (extract I).marks := by
    intro h
    have m := attached_mark ok h
    rcases u with ⟨t,r⟩
    cases t
    · exact .inl m
    exact .inr m
  cases b <;> simp only [Record.pin,recAt,recordAt,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true,decide_eq_true_eq] <;> exact and_iff_right_of_imp valid

theorem cache_link (ok : I.Legal) (σ : Bool) (j : Nat) (p q : Boundary I) :
    cacheEdge σ (recAt I σ j) p q ↔ connects I σ (place j (j+1) p) (place j (j+1) q) := by
  rcases p with b|u <;> rcases q with c|v
  · exact Iff.rfl
  · rw [place_row]; exact cache_pin ok σ b j v
  · rw [place_row]; exact cache_pin ok σ c j u
  rw [place_row,place_row]; exact Iff.rfl

theorem fastLeaf_eq (ok : I.Legal) (σ : Bool) (j : Nat) (h : j < lengthY I) :
    fastLeaf I σ (faces I) (H I) (probeFlag I σ) (extract I).marks j =
      leaf ok σ ((extract I).seam j) := by
  rw [fastLeaf,withRows_eq,leaf]
  apply congrArg (Slices.base (rowList I))
  funext p q
  apply Bool.eq_iff_iff.mpr
  simp only [test,Bool.and_eq_true,liveRead_iff ok h,linkRead_iff ok h]
  exact and_congr (cache_live _ _ _) (and_congr (cache_live _ _ _) (cache_link ok _ _ _ _))

def cachedState (I : Instance) (σ : Bool) :=
  withMemo (faces I) fun f =>
    let single := fastLeaf I σ f (H I) (probeFlag I σ) (extract I).marks
    (byOffset (rowList I) single 0 (plan I)).2.getD ⟨[],0⟩

def cached (I : Instance) (σ : Bool) : Output :=
  let st := cachedState I σ
  (finalCount (rowList I) st,finalReach st)

def cachedBits (σ : Bool) (s : Bits.Stream) : Option Output := do
  let I ← readBits3 s
  if Classify.legal I then some (cached I σ) else none

theorem cachedState_eq (ok : I.Legal) (σ : Bool) : cachedState I σ = answerState ok σ := by
  have e := offset_correct (g:=extract I) (rowList I) (leaf ok σ) _
    (fastLeaf_eq ok σ) (plan I) (by omega) (plan_spec I).1
  simp only [cachedState,withMemo_eq,e]
  rfl

theorem cached_eq (ok : I.Legal) (σ : Bool) : cached I σ = solve ok σ := by
  simp only [cached,solve,cachedState_eq ok]

theorem cachedBits_eq (σ : Bool) (s : Bits.Stream) : cachedBits σ s = solveBits σ s := by
  cases e : readBits3 s with
  | none => simp [cachedBits,solveBits,e]
  | some I =>
    by_cases h : Classify.legal I
    · simp [cachedBits,solveBits,e,h,cached_eq ((Classify.legal_iff I).mp h)]
    simp [cachedBits,solveBits,e,h]

end Wiring.Phase.Guards.Front

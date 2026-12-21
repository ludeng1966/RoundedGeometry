import PhaseProbes

/-! The leaf materializes one list of records for each side of the
seam. Contact tests read these lists without invoking a threshold
search or a rational comparison. No pin data for dead records is used. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Meter
variable {w j : Nat} {b : Bool} {a : Tag I} {u : Strand I}

structure Palette where
  faces : Fin 3 → Faces
  points : Bool → Fin 3 → List Int
  active : Bool × Bool
  limit : Nat

def palette (I : Instance) (σ : Bool) : Palette :=
  ⟨faces I,pins I σ,probeFlag I σ,H I⟩

def capture (p : Palette) (σ : Bool) (j : Nat) (B : RN.Box 3) : Record :=
  let on := decide (j ≤ p.limit) && (List.finRange 3).all fun t => bandFlag (p.faces t) σ (B t)
  ⟨B,on,hits (p.points false) B,hits (p.points true) B⟩

def entry (w : Nat) (ok : I.Legal) (σ : Bool) (p : Palette) (a : Tag I) : Record × Nat :=
  let z := timedBox w ok a
  (capture p σ a.1 z.1,z.2)

def sideData (w : Nat) (ok : I.Legal) (σ : Bool) (p : Palette) (j : Nat) :=
  scan (fun i => entry w ok σ p (j,i)) (rowList I)

def blank : Record := ⟨fun _ => ⟨1,0⟩,false,false,false⟩

def get (l r : List Record) (a : Strand I) :=
  (if a.1 then r else l)[a.2.val]?.getD blank

def store (w : Nat) (ok : I.Legal) (σ : Bool) (p : Palette) (j : Nat) :=
  let a := sideData w ok σ p j
  let b := sideData w ok σ p (j+1)
  (get (I:=I) a.1 b.1,a.2+b.2)

theorem side_data (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (σ : Bool) (p : Palette) (u : j ≤ lengthY I) :
    let a := sideData w ok σ p j
    a.1.length = I.body.words.length ∧
    (∀ r : Row I, a.1[r.val]? = some (capture p σ j (brick I (j,r)))) ∧
    a.2 ≤ s.length*boxMax s.length w := by
  simp only [sideData,scan_spec,entry]
  refine ⟨by simp [rowList],?_,row_bound h ok l u⟩
  intro i
  have g : (rowList I)[i.val]? = some i := by
    unfold rowList
    rw [List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]
    rfl
  rw [List.getElem?_map,g,Option.map_some]
  rw [(timed_box h ok l (a:=(j,i)) u).1]

theorem store_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (σ : Bool) (p : Palette) (u : j < lengthY I) :
    (∀ a, (store w ok σ p j).1 a =
      capture p σ (shift j a).1 (brick I (shift j a))) ∧
      (store w ok σ p j).2 ≤ 2*(s.length*boxMax s.length w) := by
  have x := (side_data h ok l σ p (Nat.le_of_lt u)).2
  have y := (side_data h ok l σ p (j:=j+1) u).2
  refine ⟨?_,by dsimp only [store]; omega⟩
  rintro ⟨b,r⟩
  cases b <;> simp [store,get,shift,x.1,y.1]

def book (I : Instance) (σ : Bool) (j : Nat) (a : Strand I) :=
  capture (palette I σ) σ (shift j a).1 (brick I (shift j a))

theorem book_on (I : Instance) (σ : Bool) (j : Nat) (u : Strand I) :
    (book I σ j u).on ↔ present I σ (.inr (shift j u)) := by
  change (decide ((shift j u).1 ≤ H I) && up I σ (shift j u)) = true ↔ _
  simp [present]

theorem book_pin (ok : I.Legal) (m : (book I σ j u).on) (b : Bool) :
    (book I σ j u).pin b = belongs I σ b (shift j u) := by
  have v := ((book_on ..).mp m).2
  cases b <;> exact hits_ok ok v _

def ask (σ : Bool) (p : Palette) (r : Strand I → Record) (x y : Boundary I) :=
  cacheLive p.active r x && (cacheLive p.active r y && cacheEdge σ r x y)

theorem book_live (I : Instance) (σ : Bool) (j : Nat) (x : Boundary I) :
    cacheLive (palette I σ).active (book I σ j) x ↔ present I σ (place j (j+1) x) := by
  cases x with
  | inl b => cases b <;> exact Iff.rfl
  | inr a => rw [place_row]; exact book_on ..

theorem book_edge (ok : I.Legal) (σ : Bool) (j : Nat) (x y : Boundary I)
    (a : cacheLive (palette I σ).active (book I σ j) x)
    (b : cacheLive (palette I σ).active (book I σ j) y) :
    cacheEdge σ (book I σ j) x y =
      connects I σ (place j (j+1) x) (place j (j+1) y) := by
  rcases x with i|u <;> rcases y with k|v
  · rfl
  · rw [place_row]; exact book_pin (j:=j) (u:=v) (σ:=σ) ok b i
  · rw [place_row]; exact book_pin (j:=j) (u:=u) (σ:=σ) ok a k
  rw [place_row,place_row]; rfl

theorem ask_ok (ok : I.Legal) (σ : Bool) (u : j < lengthY I) :
    ask σ (palette I σ) (book I σ j) = test ok σ ((extract I).seam j) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [ask,test,Bool.and_eq_true,liveRead_iff ok u,linkRead_iff ok u,← book_live]
  exact and_congr_right fun h => and_congr_right fun g => by rw [book_edge ok _ _ _ _ h g]

end Wiring.Phase.Guards.Front.Cost

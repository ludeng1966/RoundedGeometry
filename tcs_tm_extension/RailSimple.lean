import RailCode

/-! Dispatchers for copying, direct scans, and an assembly list.
A pending list and its child prefix are kept in one saved frame. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}

def relay := family (V:=Word × Word) Prod.fst Prod.snd (fun e => done e.2)

theorem relay_quick : Quick relay := by
  apply family_quick
  intro X E t _ q;exact Written.done q

def scanStep (w : Word) (a n : Nat) :=
  if n=0 then done (empty w)
  else invoke (callOn scan (a+1) (n-1)) (merge a true (empty w))

def scanning := family (V:=Word × Nat × Nat) Prod.fst (fun t => coord t.2.1 t.2.2)
  (fun t => scanStep t.1 t.2.1 t.2.2)

theorem scanning_quick : Quick scanning := by
  apply family_quick
  intro X E t b q
  obtain ⟨a,h⟩ := (coordinates (f:=fun x => (t x).2.1) (g:=fun x => (t x).2.2)).mp q
  have y := emptyCalc b
  exact (Written.choose (h.same (.const 0)) (.done y) (.invoke
    (callOnFast (.const scan) (a.add (.const 1)) (h.sub (.const 1)))
    (mergeFast a (.const true) y))).eq (by intro x;simp [scanStep])

def firstRun (L : List Run) := L.headD ⟨0,0,false⟩

theorem firstRun_fast (a : Roster E (fun _ => runWord) U₁) (h : ∀ x,(U₁ x).isEmpty=false) :
    ReadRun E (fun x => firstRun (U₁ x)) := by
  apply readRun.mp
  have b (x) : 0<(U₁ x).length := by simpa using List.length_pos_iff.mpr (by simpa using h x : U₁ x ≠ [])
  apply (a.get (.const 0) b).eq
  intro x
  have t (l : List Run) (g : 0<l.length) : l.get ⟨0,g⟩=firstRun l := by
    cases l
    · contradiction
    rfl
  rw [t]

def batchStep (w pre : Word) (L : List Run) :=
  let z := firstRun L
  if L.isEmpty then done (empty w)
  else invoke (callOn pre z.start z.seams) (afterFirst z (group pre L.tail))

def batching := family (V:=Word × Word × List Run) Prod.fst
  (fun t => TM.wrap t.2.1 (block runWord t.2.2)) (fun t => batchStep t.1 t.2.1 t.2.2)

theorem batching_quick : Quick batching := by
  apply family_quick
  intro X E t b q
  let L := fun x => (t x).2.2
  obtain ⟨c,d⟩ := TM.split_wrap (u:=fun x => (t x).2.1) (v:=fun x => block runWord (L x)) q
  have a : Roster E (fun _ => runWord) L := d
  apply Written.branch a.empty
  · let e := E.restrict (fun x => (L x).isEmpty=true)
    apply (Written.done (emptyCalc (b.lift e))).eq
    intro x;have h : (t x).2.2.isEmpty=true := x.property;simp [batchStep,h]
  let e := E.restrict (fun x => (L x).isEmpty=false)
  have z := firstRun_fast (a.lift e) (fun x => x.property)
  have tail : Roster E (fun _ => runWord) (fun x => (L x).tail) :=
    (a.drop (.const 1)).eq (by simp)
  apply (Written.invoke (callOnFast (c.lift e) z.first z.count)
    (nextFast z (groupFast (c.lift e) (tail.lift e)))).eq
  intro x;have h : (t x).2.2.isEmpty=false := x.property;simp [batchStep,h,L]

def junction (z : Run) := if z.next then z.start+z.seams else 0
def later (z : Run) (tail y : Word) := invoke tail (merge (junction z) z.next y)

def pending := family (V:=Word × Run × Word × Word) Prod.fst
  (fun t => TM.wrap (runWord t.2.1) (TM.wrap t.2.2.1 t.2.2.2))
  (fun t => later t.2.1 t.2.2.1 t.2.2.2)

theorem pending_quick : Quick pending := by
  apply family_quick
  intro X E t _ q
  obtain ⟨a,b⟩ := TM.split_wrap (u:=fun x => runWord (t x).2.1)
    (v:=fun x => TM.wrap (t x).2.2.1 (t x).2.2.2) q
  obtain ⟨v,w⟩ := TM.split_wrap (u:=fun x => (t x).2.2.1) (v:=fun x => (t x).2.2.2) b
  have p := (readRun (l:=fun x => (t x).2.1)).mp a
  exact Written.invoke v (mergeFast (p.next.bin (p.first.add p.count) (.const 0)) p.next w)

end Engine
end Rail
end Uniform

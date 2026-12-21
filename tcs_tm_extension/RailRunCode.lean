import RailSeek

/-! Coding and local update of the partition cursor. -/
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

def runWord (l : Run) := l.next::TM.wrap (binary l.start) (binary l.seams)
def packet (t : Run × List Run) := TM.wrap (runWord t.1) (block runWord t.2)

structure ReadRun (E : Env X) (l : X → Run) : Prop where
  next : Bit E (fun x => (l x).next)
  first : Binary E (fun x => (l x).start)
  count : Binary E (fun x => (l x).seams)

theorem readRun : Calc E (fun x => runWord (l x)) ↔ ReadRun E l := by
  constructor
  · intro s
    obtain ⟨a,b⟩ := TM.split_wrap (u:=fun x => binary (l x).start)
      (v:=fun x => binary (l x).seams) s.tail
    exact ⟨s.head false,number a,number b⟩
  intro p
  exact p.next.cons (TM.wrap_fast p.first.write p.count.write)

theorem ReadRun.lift (p : ReadRun E l) (e : Ext E G r) :
    ReadRun G (fun y => l (r y)) :=
  ⟨p.next.lift e,p.first.lift e,p.count.lift e⟩

theorem packetView :
    Calc E (fun x => packet (τ x)) ↔ ReadRun E (fun x => (τ x).1) ∧
      Roster E (fun _ => runWord) (fun x => (τ x).2) := by
  constructor
  · intro c
    obtain ⟨a,b⟩ := TM.split_wrap (u:=fun x => runWord (τ x).1)
      (v:=fun x => block runWord (τ x).2) c
    exact ⟨readRun.mp a,b⟩
  exact fun h => TM.wrap_fast (readRun.mpr h.1) h.2.data

theorem move_fast (s : Calc E (fun x => packet (τ x))) (t : Binary E f) :
    Calc E (fun x => packet (move (τ x) (f x))) := by
  obtain ⟨a,b⟩ := (packetView (τ:=τ)).mp s
  have j := t.lt a.count
  let last := fun x => Run.mk (τ x).1.start (f x) (decide (f x<(τ x).1.seams))
  have i : ReadRun E last := ⟨j,a.first,t⟩
  have w := b.append ((Roster.nil E (fun _ => runWord)).cons (z:=last) (readRun.mpr i))
  let n := fun x => Run.mk ((τ x).1.start+f x+(last x).next.toNat)
    ((τ x).1.seams-f x-(last x).next.toNat) (last x).next
  have r : ReadRun E n := ⟨j,(a.first.add t).add j.int,(a.count.sub t).sub j.int⟩
  apply (a.next.ite (TM.wrap_fast (readRun.mpr r) w.data) s).eq
  intro x
  unfold move;dsimp only
  split <;> rfl

def runSpace (k : Nat) := 3*(k+1)+2
def listSpace (k d : Nat) := d*(2*runSpace k+1)
def packetSpace (k d : Nat) := 2*runSpace k+1+listSpace k d

theorem run_width {t : Run} (h : t.start+t.seams < 2^k) :
    (runWord t).length ≤ runSpace k := by
  have := binary_bound (show t.start<2^k by omega)
  have := binary_bound (show t.seams<2^k by omega)
  simp only [runSpace,runWord,List.length_cons,TM.wrap,List.length_append,header_length]
  omega

theorem list_width {T : List Run} (b : Within n T) (a : n<2^k) (h : T.length≤m) :
    (block runWord T).length ≤ listSpace k m :=
  Nat.le_trans (Block.bound runWord T (n:=runSpace k) (fun r t =>
    run_width (by have z := b r t;unfold Inside at z;omega))) (Nat.mul_le_mul_right _ h)

theorem walk_width {p : Nat → Nat} (h : Rising p) {a n : Nat} (v : a+n<2^k) (t : j≤m) :
    (packet (walk p (cursor a n) j)).length ≤ packetSpace k m := by
  obtain ⟨b,r,w⟩ := walk_bound h a n j
  have := list_width w v (Nat.le_trans r t)
  have := run_width (Nat.lt_of_le_of_lt b v)
  simp only [packet,TM.wrap,List.length_append,header_length,packetSpace];omega

theorem runSmall (a : Small μ f) : Small μ (fun x => runSpace (f x)) :=
  ((Small.const 3).mul (a.add (.const 1))).add (.const 2)

theorem listSmall (a : Small μ f) (b : Small μ g) :
    Small μ (fun x => listSpace (f x) (g x)) :=
  b.mul (((Small.const 2).mul (runSmall a)).add (.const 1))

theorem packetSmall (a : Small μ f) (b : Small μ g) :
    Small μ (fun x => packetSpace (f x) (g x)) :=
  (((Small.const 2).mul (runSmall a)).add (.const 1)).add (listSmall a b)

end Rail
end Uniform

import PhaseBisect

/-! The separate rank lookup used for rational clip endpoints and the
two probes is the baseline half-open binary search. Its recursive
evaluation is also bounded, including overflow sentinels. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {x : Rat} {k : Nat}

def lookup (p : Int → Bool) : Nat → Int → Int → Int × List Int
  | 0,l,_ => (l,[])
  | k+1,l,u =>
    if l<u then
      let m := (l+u)/2
      let z := if p m then lookup p k l m else lookup p k (m+1) u
      (z.1,m::z.2)
    else (l,[])

theorem lookup_ok (p : Int → Bool) {l u : Int} (ord : l≤u) (sz : (u-l).toNat < 2^k) :
    (lookup p k l u).1 = RN.lower p l u ∧ (lookup p k l u).2.length ≤ k ∧
      ∀ r ∈ (lookup p k l u).2, l ≤ r ∧ r < u := by
  induction k generalizing l u with
  | zero =>
    rw [Nat.pow_zero] at sz
    rw [lookup,RN.lower,ite_eq_right (by omega)]
    simp
  | succ k ih =>
    rw [Nat.pow_succ] at sz
    rw [lookup,RN.lower]
    by_cases a : l<u
    · have b := ih (l:=l) (u:=(l+u)/2) (by omega) (by omega)
      have d := ih (l:=(l+u)/2+1) (u:=u) (by omega) (by omega)
      cases e : p ((l+u)/2) <;>
        simp only [a,e,↓reduceIte,Bool.false_eq_true,List.length_cons,List.mem_cons]
      · refine ⟨d.1,by omega,?_⟩
        rintro r (rfl|m)
        · omega
        have := d.2.2 _ m; omega
      refine ⟨b.1,by omega,?_⟩
      rintro r (rfl|m)
      · omega
      have := b.2.2 _ m; omega
    simp [a]

def quickTrace (n : Nat) (F : Rank.Format) (x : Rat) :=
  let d := unitOf Rat F
  let p := fastLeft F (2*x.num*(d.den:Int)) ((x.den:Int)*d.num)
  lookup p (n+2) (-Unified.limit F-1) (Unified.limit F+1)

theorem quick_ok (p : formatCharge F ≤ n) (x : Rat) :
    (quickTrace n F x).1 = quickIndex F x ∧ (quickTrace n F x).2.length ≤ n+2 ∧
    ∀ r ∈ (quickTrace n F x).2, -Unified.limit F-1 ≤ r ∧ r ≤ Unified.limit F := by
  have a := rank_limit p
  have b := lookup_ok (fastLeft F (2*x.num*((unitOf Rat F).den:Int))
    ((x.den:Int)*(unitOf Rat F).num)) (k:=n+2) (l:=-Unified.limit F-1) (u:=Unified.limit F+1)
    (by unfold Unified.limit; omega)
    (by rw [Nat.pow_succ,Nat.pow_succ]; unfold Unified.limit; omega)
  exact ⟨b.1,b.2.1,fun r m => ⟨(b.2.2 r m).1,Int.le_of_lt_add_one (b.2.2 r m).2⟩⟩

def coordinates4 (I : Instance) :=
  (List.finRange 3).flatMap fun t => [I.body.lo t,I.body.hi t,I.source t,I.target t]

def finders (n : Nat) (I : Instance) :=
  Input.sum (coordinates4 I) fun x => (quickTrace n (fmt I) x).2.length

theorem finder_bound (h : readBits3 s = some I) :
    finders s.length I ≤ 12*(s.length+2) ∧
    ∀ x ∈ coordinates4 I, Small s.length x ∧
      ∀ r ∈ (quickTrace s.length (fmt I) x).2,
        let d := unitOf Rat (fmt I)
        (2*x.num*(d.den:Int)).natAbs ≤ 2^(2*s.length+1) ∧
        ((x.den:Int)*d.num).natAbs ≤ 2^(2*s.length) ∧
        ((code (fmt I) r+code (fmt I) (r+1))*((x.den:Int)*d.num)).natAbs ≤ 2^(3*s.length+2) := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have l : (coordinates4 I).length = 12 := by
    unfold coordinates4
    rw [flat_size _ _ 4 (by intro; rfl),List.length_finRange]
  refine ⟨?_,?_⟩
  · rw [← l]
    exact Input.sum_le (fun x _ => (quick_ok p x).2.1)
  intro x m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp m
  have g := input_bound h i
  have u : Small s.length x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact g.1
    · exact g.2.1
    · exact g.2.2.1
    exact g.2.2.2
  refine ⟨u,?_⟩
  intro r v
  have b := (quick_ok p x).2.2 r v
  exact quick_width p u b.1 b.2

end Wiring.Phase.Guards.Front.Cost

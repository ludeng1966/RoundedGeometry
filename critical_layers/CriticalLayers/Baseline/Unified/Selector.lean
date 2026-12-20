import Unified.Quick

/-!
An exact, locally checked refinement of signed-rank search. The estimated
bin requires only integer magnitude, log2 and a quotient. Two neighboring
wall predicates certify the proposed rank. The proof of the selector is
independent of the estimator; an out-of-range or otherwise wrong proposal
falls back to the original monotone search, including at overflow.
-/
namespace Unified
open RN

def nearestQuotient (n d : Nat) : Nat :=
  let q := n / d
  let r := 2*(n%d)
  if r < d ∨ (r = d ∧ q%2 = 0) then q else q+1

def proposed (F : Rank.Format) (n d : Int) : Int :=
  let a := n.natAbs
  let b := 4*d.natAbs
  let shift := (a/b).log2 + 1 - F.p
  let k := Rank.B F * shift + nearestQuotient a (b <<< shift)
  let m : Int := min (Rank.K F+1) k
  if n < 0 then -m else m

def brackets (p : Int → Bool) (l h k : Int) : Bool :=
  decide (l ≤ k ∧ k ≤ h) && (k == l || !p (k-1)) && (k == h || p k)

theorem bracket_iff {p : Int → Bool} {l h k : Int}
    (m : ∀ i j, i ≤ j → p i → p j) (le : l ≤ h) :
    brackets p l h k = true ↔ lower p l h = k := by
  obtain ⟨a,b,v⟩ := lower_spec p m l h le
  simp only [brackets,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨x,y⟩,u⟩,w⟩
    have lo : k ≤ lower p l h := by
      by_cases z : k = l
      · omega
      have bad := u.resolve_left z
      have eq := v (k-1) (by omega) (by omega)
      rw [bad] at eq
      have no : ¬ lower p l h ≤ k-1 := fun t => Bool.false_ne_true (eq.mpr t)
      omega
    rcases w with rfl|u
    · omega
    by_cases z : k = h
    · omega
    have := (v k x (by omega)).mp u
    omega
  intro z
  refine ⟨⟨⟨by omega,by omega⟩,?_⟩,?_⟩
  · by_cases e : k = l
    · exact .inl e
    right
    have eq := v (k-1) (by omega) (by omega)
    apply Bool.eq_false_iff.mpr
    intro g
    have := eq.mp g
    omega
  by_cases e : k = h
  · exact .inl e
  exact .inr ((v k (by omega) (by omega)).mpr (by omega))

def select (p : Int → Bool) (l h k : Int) : Int :=
  if brackets p l h k then k else lower p l h

theorem select_eq {p : Int → Bool} {l h : Int}
    (m : ∀ i j, i ≤ j → p i → p j) (le : l ≤ h) (k : Int) :
    select p l h k = lower p l h := by
  unfold select
  split
  · next ok => exact ((bracket_iff m le).mp ok).symm
  rfl

def index (F : Rank.Format) (x : Rat) : Int :=
  let u := unitOf Rat F
  let n := 2*x.num*(u.den:Int)
  let d := (x.den:Int)*u.num
  select (fastLeft F n d) (-limit F-1) (limit F+1) (proposed F n d)

def exactRound (F : Rank.Format) (x : Rat) : Option Int :=
  let k := index F x
  if finite F k then some k else none

theorem index_eq (F : Rank.Format) (x : Rat) : index F x = extended F x := by
  simp only [index,fastLeft_eq,extended]
  exact select_eq (left_mono F x) (by have := limit_pos F; omega) _

theorem exact_round (F : Rank.Format) (x : Rat) : exactRound F x = round F x := by
  simp only [exactRound,round,index_eq]

end Unified

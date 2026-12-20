import BooleanReading
namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}

def parentIndex (a : Int) := (a+4)/8
def offset (a : Int) := a-8*parentIndex a
def inner (a : Int) : Bool := decide (offset a = -1 ∨ offset a = 1)

theorem odd_offset (odd : a%2 = 1) : offset a ∈ [-3,-1,1,3] := by
  simp [offset,parentIndex]
  omega

theorem from_parent (odd : a%2 = 1) (h : inBlock j a k) :
    inBlock (j+1) (parentIndex a) k := by
  apply nested j (parentIndex a) (offset a) k (odd_offset odd)
  rwa [show 8*parentIndex a + offset a = a by unfold offset; omega]

theorem branch_value (odd : a%2 = 1) (h : inBlock j a k) :
    bits k j ↔ inner a = true := by
  have u : inBlock j (8*parentIndex a+offset a) k := by
    rwa [show 8*parentIndex a + offset a = a by unfold offset; omega]
  unfold bits inner
  rw [decide_eq_true_eq]
  exact branch_bit_const_on_odd_child j (parentIndex a) _ (odd_offset odd) k u

/-- The portion of the assignment already fixed by ancestors. This property
is proved for all selected descendants, not postulated at the leaves. -/
structure Active (f : Formula) (j : Nat) (a : Int) (e : Assignment) : Prop where
  valid : j ≤ f.n
  inside : ∀ k, inBlock j a k → Anchor f k
  prefixBits : ∀ k, Live k → inBlock j a k →
    ∀ i, j ≤ i → i < f.n → Selected i k ∧ (bits k i ↔ e i)

variable {e : Assignment}

theorem root_active (f : Formula) : Active f f.n 1 (fun _ => False) := by
  refine ⟨by omega,?_,?_⟩
  · intro k h
    have := (root_block f k).mp h
    unfold Anchor; omega
  intros; omega

theorem Active.descend (u : Active f (j+1) (parentIndex b) e) (odd : b%2 = 1) :
    Active f j b (assign e j (inner b)) := by
  have := u.valid
  refine ⟨by omega,fun _ h => u.inside _ (from_parent odd h),?_⟩
  intro k lk h i lo hi
  by_cases eq : i = j
  · subst i
    have sel := (selected_iff lk j).mpr (by rw [idx_unique h]; exact odd)
    exact ⟨sel,by simpa only [assign,ite_true] using (branch_value odd h)⟩
  have v := u.prefixBits k lk (from_parent odd h) i (by omega) hi
  simpa only [assign,ite_eq_right eq] using v

theorem Active.child (u : Active f (j+1) a e) (v : Bool) :
    ∃ b, Active f j b (assign e j v) ∧ ∃ k,
      Live k ∧ inBlock j b k ∧ inBlock (j+1) a k ∧ Selected j k ∧ (bits k j ↔ v = true) := by
  let m : Int := if v then 8*a+1 else 8*a+3
  have eq : parentIndex m = a := by unfold parentIndex m; split <;> omega
  have odd : m%2 = 1 := by unfold m; split <;> omega
  have bit : inner m = v := by
    cases h : v <;> simp [inner,offset,m,h] <;> unfold parentIndex <;> omega
  have act := Active.descend (b:=m) (j:=j) (e:=e) (f:=f) (by rwa [eq]) odd
  obtain ⟨l,k⟩ := center_live j m
  have r := from_parent odd k
  rw [eq] at r
  rw [bit] at act
  exact ⟨m,act,center j m,l,k,r,(selected_iff l j).mpr (by rw [idx_unique k]; exact odd),
    by rw [← bit]; exact branch_value odd k⟩

theorem Active.at_leaf (u : Active f 0 a e) (l : Live k) (h : inBlock 0 a k) :
    Selected (f.n-1) k ∧ (Matrix f (bits k) ↔ Matrix f e) := by
  have := f.depth
  have assignEq (c i : Nat) (hc : c < f.m) (hi : i < 3) :
      literal f (bits k) c i ↔ literal f e c i :=
    iff_congr (u.prefixBits k l h _ (by omega) (f.scope c hc i hi)).2 Iff.rfl
  refine ⟨(u.prefixBits k l h _ (by omega) (by omega)).1,?_,?_⟩
  · intro m c hc
    obtain ⟨i,hi,p⟩ := m c hc
    exact ⟨i,hi,(assignEq c i hc hi).mp p⟩
  intro m c hc
  obtain ⟨i,hi,p⟩ := m c hc
  exact ⟨i,hi,(assignEq c i hc hi).mpr p⟩

end Wiring

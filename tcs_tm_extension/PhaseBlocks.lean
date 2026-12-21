import PhaseSize

/-! The closed block count used by the codec equals the number of
different signed binade quotients actually met. Negative and positive
subnormal blocks are adjacent because the precision is at least two. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {i j z : Int}

theorem div_one (n b : Nat) (p : 0 < b) : (n+1)/b ≤ n/b+1 := by
  have h := Nat.div_le_div_right (c:=b) (show n+1 ≤ n+b by omega)
  rw [Nat.add_div_right _ p] at h
  exact h

theorem unit_step (F : Rank.Format) (i : Int) : band F (i+1) ≤ band F i+1 := by
  have b : 1 < Rank.B F :=
    Nat.pow_lt_pow_right (a:=2) (m:=0) (by decide) (by have := F.prec; omega)
  have l := div_one i.natAbs _ (show 0 < Rank.B F by omega)
  have u := div_one (i+1).natAbs _ (show 0 < Rank.B F by omega)
  unfold band
  by_cases h : i < 0
  · by_cases e : i+1 < 0
    · rw [ite_eq_left e,ite_eq_left h]
      rw [show (i+1).natAbs+1=i.natAbs by omega] at u
      omega
    have f : i=-1 := by omega
    subst i
    rw [ite_eq_right (by decide),ite_eq_left (by decide),Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)]
    omega
  rw [ite_eq_right (by omega),ite_eq_right h,show (i+1).natAbs=i.natAbs+1 by omega]
  omega

theorem no_holes (ord : i≤j) (a : band F i ≤ z) (b : z ≤ band F j) :
    ∃ r, i≤r ∧ r≤j ∧ band F r=z := by
  generalize e : (j-i).toNat=n
  induction n generalizing j with
  | zero =>
    have : j=i := by omega
    subst j
    exact ⟨i,by omega,by omega,by omega⟩
  | succ n ih =>
    by_cases h : z ≤ band F (j-1)
    · obtain ⟨r,l,h,u⟩ := ih (j:=j-1) (by omega) h (by omega)
      exact ⟨r,l,by omega,u⟩
    have v := unit_step F (j-1)
    rw [show j-1+1=j by omega] at v
    exact ⟨j,ord,Int.le_refl _,by omega⟩

def blockList (I : Instance) (t : Fin 3) :=
  (List.range (bands I t)).map fun (i : Nat) => band (fmt I) (box I t).a+(i:Int)

theorem blocks_read (I : Instance) (t : Fin 3) :
    (blockList I t).length = bands I t ∧ (blockList I t).Nodup ∧
    ∀ z, z ∈ blockList I t ↔ ∃ i, (box I t).a ≤ i ∧ i ≤ (box I t).b ∧ band (fmt I) i=z := by
  refine ⟨by simp [blockList],?_,?_⟩
  · rw [blockList,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {_ _} p e => p (by omega)) List.nodup_range
  intro z
  have a := (box I t).valid
  have e := band_mono (fmt I) a
  rw [blockList,List.mem_map]
  constructor
  · rintro ⟨k,h,rfl⟩
    rw [List.mem_range,bands] at h
    exact no_holes a (by omega) (by omega)
  rintro ⟨i,l,u,rfl⟩
  have := band_mono (fmt I) l
  have := band_mono (fmt I) u
  refine ⟨(band (fmt I) i-band (fmt I) (box I t).a).toNat,?_,by omega⟩
  rw [List.mem_range,bands];omega

theorem span_blocks (h : readBits3 s = some I) (ok : I.Legal) :
    spans I ≤ 28*(1+bands I 0+I.body.words.length*(bands I 1+bands I 2)) := by
  apply Nat.le_trans (guard_certificate h ok).2.1
  have u : 2 ≤ bands I 1+bands I 2 := by unfold bands; omega
  have v := Nat.mul_le_mul_left I.body.words.length
    (show 14*(bands I 1+bands I 2+2) ≤ 28*(bands I 1+bands I 2) by omega)
  rw [Nat.mul_left_comm _ 28] at v
  unfold cap
  omega

end Wiring.Phase.Guards.Front.Cost

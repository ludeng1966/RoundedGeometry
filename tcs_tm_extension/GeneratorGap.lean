import GeneratorArithmetic

/-! The converse to the signed barrier uses the same characteristic
function in the opposite direction. All terms are finite-control
path counts, with the characteristic obtained from NP ⊆ SPP. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y Z : Type} {E : Env X} {G : Env Y} {u v : X → Word}
variable {i j n : Nat} {a b : CNF} {x : Chain}
variable {A B : Type} {enc : A → Word} {src : B → Word}
variable {f : Word → Nat} {ok : Word → Bool} {r : A → Nat} {z : B → Nat}
open Lean.Grind Std RN Generator
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool} {counter : Chain → Nat}

namespace Generator

theorem sat_characteristic (inc : ∀ L, TM.NP L → TM.SPP L) :
    Gap formulaCode (fun a => (decide (0<a.K)).toNat) := by
  let L := fun w => 0 < models w
  have h : TM.NP L := ⟨models,models_sharp,fun _ => Iff.rfl⟩
  obtain ⟨v,b,a⟩ := inc L h
  have g := (TM.gap_iff.mp b).pre (g:=formulaCode) (src:=formulaCode)
    (by intro X E x u;exact u)
  have e : (fun x => v (formulaCode x)) = (fun x => ((decide (0<x.K)).toNat:Int)) := by
    funext x
    have u := a (formulaCode x)
    simp only [L,models_code] at u
    by_cases h : 0<x.K
    · simp [h,u.1 h]
    simp [h,u.2 h]
  rw [e] at g
  exact g

theorem signed_count (inc : ∀ L, TM.NP L → TM.SPP L) :
    Gap formulaCode (fun a => (chainCount (tight a):Int)) := by
  obtain ⟨p,q,u,v,e⟩ := sat_characteristic inc
  refine ⟨_,_,offset_models.add v,slice_power.add u,fun a => ?_⟩
  have t := Generator.identity (tight a)
  change chainCount (tight a) + 2^a.r + (decide (0<a.K)).toNat = 2+a.offset+a.K at t
  have y := e a
  dsimp only at y ⊢
  omega

theorem chain_gap (inc : ∀ L, TM.NP L → TM.SPP L) :
    TM.Gap chainCode (fun a => (chainCount a:Int)) := by
  apply TM.gap_iff.mpr
  have z : Fast chainCode (fun x => formulaCode x.a) := by
    intro X E x u;exact (read_chain (z:=x) u).2.write
  exact (signed_count inc).pre (g:=Chain.a) @z

theorem derive_characteristic (h : TM.Gap chainCode (fun a => (chainCount a:Int))) :
    Gap formulaCode (fun a => (decide (0<a.K)).toNat) := by
  obtain ⟨u,v,p,q,e⟩ := (TM.gap_iff.mp h).pre (g:=tight) @to_chain
  refine ⟨_,_,offset_models.add q,slice_power.add p,fun a => ?_⟩
  have y := e a
  have t := Generator.identity (tight a)
  change chainCount (tight a) + 2^a.r + (decide (0<a.K)).toNat = 2+a.offset+a.K at t
  dsimp only at y ⊢
  omega

theorem characteristic_spp (h : Gap formulaCode (fun a => (decide (0<a.K)).toNat)) :
    ∀ L, TM.NP L → TM.SPP L := by
  intro L p
  obtain ⟨f,g,e⟩ := p
  obtain ⟨R,t,d⟩ := TM.parsimonious g
  have b := h.pre (g:=R) (src:=id) (TM.computes_iff.mp t)
  refine ⟨_,TM.gap_iff.mpr b,fun x => ?_⟩
  simp [e,d]
  intro z
  simp [z]

theorem chain_iff :
    TM.Gap chainCode (fun a => (chainCount a:Int)) ↔ ∀ L, TM.NP L → TM.SPP L :=
  ⟨fun h => characteristic_spp (derive_characteristic h),chain_gap⟩

theorem gap_total :
    TM.Gap id (fun w => (total w:Int)) ↔ TM.Gap chainCode (fun a => (chainCount a:Int)) := by
  constructor
  · intro h
    have f := (TM.gap_iff.mp h).pre (g:=chainCode) (src:=chainCode)
      (by intro X E x u;exact u)
    simp only [total_code] at f
    exact TM.gap_iff.mpr f
  intro h
  have a := (TM.gap_iff.mp h).pre (g:=chain) (src:=id) chain_project
  have b := (TM.gap_iff.mpr a).mask (ok:=isChain) isChain_fast
  simpa only [total,apply_ite,Int.ofNat_zero] using b

theorem sharp_total : TM.Sharp id total ↔ TM.Sharp chainCode chainCount := by
  constructor
  · intro h
    have f := (TM.sharp_iff.mp h).pre (g:=chainCode) (src:=chainCode)
      (by intro X E x u;exact u)
    simp only [total_code] at f
    exact TM.sharp_iff.mpr f
  intro h
  exact (TM.sharp_of ((TM.sharp_iff.mp h).pre (g:=chain) (src:=id) chain_project)).mask
    (ok:=isChain) isChain_fast

end Generator
namespace TM

theorem signed_iff (complete : CompleteD K) (g : CorrectChain K σ counter) :
    Gap chainCode (fun a => (counter a:Int)) ↔ ∀ L, NP L → SPP L := by
  rw [counter_eq complete g]
  exact chain_iff

theorem full_signed_iff :
    Gap id (fun w => (Generator.total w:Int)) ↔ ∀ L, NP L → SPP L :=
  gap_total.trans chain_iff

end TM
end Uniform

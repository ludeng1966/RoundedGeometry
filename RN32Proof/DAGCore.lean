import RN32Proof.Stream
open Lean.Grind Std
namespace RN

def LegalHex (c : Char) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)
def digitVal (c : Char) : Nat :=
  if c.toNat ≤ 57 then c.toNat-48 else c.toNat-87
def positional : List Char → Nat
  | [] => 0
  | c::cs => digitVal c * 16^cs.length + positional cs

theorem hex_semantics (cs : List Char) (a u : Nat) :
    hexDigits cs a = some u ↔ (∀ c ∈ cs, LegalHex c) ∧
      u = a * 16^cs.length + positional cs := by
  induction cs generalizing a with
  | nil => simp [hexDigits,positional,eq_comm]
  | cons c cs ih =>
    rw [hexDigits]
    dsimp only
    by_cases h : LegalHex c
    · have e := h
      unfold LegalHex at e
      rw [ite_eq_left e,ih,List.length_cons,positional,Nat.pow_succ]
      simp only [List.forall_mem_cons,h,true_and,digitVal]
      rw [Nat.add_mul,Nat.add_assoc]
      simp only [Nat.mul_comm,Nat.mul_assoc]
    · have e := h
      unfold LegalHex at e
      rw [ite_eq_right e]
      simp [h]

theorem hex_boundD (cs : List Char) (h : ∀ c ∈ cs, LegalHex c) :
    positional cs < 16^cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    have e : digitVal c < 16 := by unfold digitVal; unfold LegalHex at h;split <;> omega
    have q := Nat.mul_le_mul_right (16^cs.length) e
    rw [positional,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 16]
    rw [Nat.succ_mul] at q
    have := ih h.2
    omega

theorem consumed_hexD (len u : Nat) (s : String) (xs ys : List String)
    (h : (hexBits len).run (s::xs) = .ok (u,ys)) :
    xs = ys ∧ s.length = len ∧ (∀ c ∈ s.toList, LegalHex c) ∧ u = positional s.toList := by
  by_cases w : s.length = len
  · cases e : hexDigits s.toList 0 with
    | none =>
      have t : (hexBits len).run (s::xs) = .error "hex" := by
        simp [hexBits,token,requireP,StateT.run_bind,StateT.run_get,StateT.run_set,w,e]; rfl
      rw [t] at h;contradiction
    | some v =>
      have t : (hexBits len).run (s::xs) = .ok (v,xs) := by
        simp [hexBits,token,requireP,StateT.run_bind,StateT.run_get,StateT.run_set,w,e]; rfl
      rw [t] at h;cases h
      have k := (hex_semantics _ _ _).mp e
      exact ⟨rfl,w,k.1,by simpa using k.2⟩
  · have t : (hexBits len).run (s::xs) = .error "width" := by
      simp [hexBits,token,requireP,StateT.run_bind,StateT.run_get,StateT.run_set,w]; rfl
    rw [t] at h;contradiction

def EncodedD (len u : Nat) :=
  ∃ s : String, s.length = len ∧ (∀ c ∈ s.toList, LegalHex c) ∧
    u = positional s.toList ∧ u < 16^len

theorem parsed_hexD {len u} (h : Occurs (hexBits len) u) : EncodedD len u := by
  unfold hexBits at h
  obtain ⟨s,_,v⟩ := bind_occurs h
  obtain ⟨_,a,v⟩ := bind_occurs v
  obtain ⟨_,b,c⟩ := bind_occurs v
  have size := eq_of_beq (req_occurs a)
  have someU := req_occurs b
  rw [pure_occurs c]
  cases e : hexDigits s.toList 0 with
  | none => rw [e] at someU; contradiction
  | some n =>
    obtain ⟨t,r⟩ := (hex_semantics _ _ _).mp e
    simp only [Nat.zero_mul,Nat.zero_add] at r
    refine ⟨s,size,t,r,?_⟩
    change n < _
    rw [r,← size]
    rw [← String.length_toList]
    exact hex_boundD _ t

def ieee64Units (u : Nat) : Int :=
  let e := u / 2^52 % 2048
  let m := u % 2^52
  let a := Int.ofNat (if e = 0 then m else (2^52+m)*2^(e-1))
  if u ≥ 2^63 then -a else a

theorem parsed_ieee64D {x} (h : Occurs f64 x) :
    ∃ u, EncodedD 16 u ∧ x = ieee64Units u ∧ -wall top < x ∧ x < wall top := by
  have z := parsed64 h
  unfold f64 at h
  obtain ⟨u,a,v⟩ := bind_occurs h
  obtain ⟨_,_,b⟩ := bind_occurs v
  refine ⟨u,parsed_hexD a,?_,z⟩
  rw [pure_occurs b]
  simp [ieee64Units,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]

theorem parsed_ieee32D {x} (h : Occurs f32 x) :
    ∃ u, EncodedD 8 u ∧ (u % 2^31 : Nat) ≤ top ∧
      x = (if u ≥ 2^31 then -Int.ofNat (u % 2^31) else Int.ofNat (u % 2^31)) := by
  unfold f32 at h
  obtain ⟨u,a,v⟩ := bind_occurs h
  obtain ⟨_,t,b⟩ := bind_occurs v
  exact ⟨u,parsed_hexD a,of_decide_eq_true (req_occurs t),pure_occurs b⟩

theorem sentinelD (x : Int) :
    (plus x = 2139095040 ↔ wall2 top ≤ 2*x) ∧
    (plus x = -2139095040 ↔ 2*x ≤ wall2 (-top-1)) := by
  obtain ⟨l,h,t⟩ := plus_spec x
  have a := t top (by decide) (by decide)
  have b := t (-top-1) (by decide) (by decide)
  unfold top at *
  omega

theorem plus_finiteD (x : Int) (a : wall2 (-top-1) < 2*x) (b : 2*x < wall2 top) :
    plus x = round x 1 := by
  obtain ⟨l,h,t⟩ := plus_spec x
  have z := sentinelD x
  obtain ⟨⟨u,v⟩,r⟩ := round_spec x 1 (by decide)
  have p : Valid (plus x) := by unfold Valid;unfold top at *;omega
  by_cases e : plus x < round x 1
  · have := r _ p.1 (by omega)
    have := t _ (by have := p.1;omega) p.2
    simp only [Int.mul_one] at *;omega
  by_cases f : round x 1 < plus x
  · have := r _ u (by have := p.2;omega)
    have := t _ (by omega) v
    simp only [Int.mul_one] at *;omega
  omega

theorem exact_cutsD (s : Stmt) (o : Bool) (d w : Nat) (j i : Int)
    (r : Seg) (e : r = s.axes[d]!.span o) (hr : r.live)
    (lo : r.a ≤ i) (hi : i ≤ r.b)
    (a : Valid s.words[w]![d-1]!.a) (b : Valid s.words[w]![d-1]!.b) :
    (cut s o d w j).has i ↔ s.words[w]![d-1]!.has (plus (q i + q j)) := by
  subst r
  simp [cut,Seg.has]
  have t := cut_iff _ _ hr a b i j lo hi
  exact ⟨fun h => t.mp ⟨of_decide_eq_true h.1,of_decide_eq_true h.2⟩,
    fun h => ⟨decide_eq_true (t.mpr h).1,decide_eq_true (t.mpr h).2⟩⟩

theorem binary32_valueD (i : Int) :
    q i = (if i < 0 then -1 else 1) *
      (if i.natAbs / 8388608 = 0 then (i.natAbs : Int) * 2 else
        (8388608 + (i.natAbs % 8388608 : Nat) : Int) * 2^(i.natAbs / 8388608)) := by
  unfold q mag coeff stride expn
  by_cases h : i.natAbs / 8388608 = 0
  · simp [h];split <;> simp
  · rw [show max 1 (i.natAbs / 8388608) = i.natAbs / 8388608 by omega]
    simp [h];split <;> simp

theorem seam_regressionsD :
    q (-1) + q 1 = 0 ∧ q 8388607 = 16777214 ∧ q 8388608 = 16777216 ∧
    round (wall2 8388607) 2 = 8388608 ∧
    round (wall2 1065353215) 2 = 1065353216 ∧
    round (wall2 (-1)) 2 = 0 ∧ round (wall2 0) 2 = 0 := by
  rw [tie _ (by decide) (by decide),tie _ (by decide) (by decide),
      tie _ (by decide) (by decide),tie _ (by decide) (by decide)]
  decide

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable [DecidableLE K] [DecidableEq K] [DecidableLT K]
theorem dag_core_soundness (complete : CompleteD K) {stmt dag : String} {r : Result}
    (ok : checkDAGPure stmt dag = .ok r) :
    ∃ s, parseAll statement stmt = .ok s ∧
      ComponentsD (PhysicalD s (dyadicD (K:=K))) r.totalComponents ∧
      ComponentsD (InteriorD (PhysicalD s (dyadicD (K:=K)))) r.openComponents ∧
      (r.sameTotal = true ↔ ReachableD s (dyadicD (K:=K)) false) ∧
      (r.sameOpen = true ↔ ReachableD s (dyadicD (K:=K)) true) ∧
      ∀ (xs : List (TransitD K (Dim s))) (a ρ : K),
        verifyTubeD s dyadicD a xs = some ρ →
        0 < ρ ∧ PolyD (InteriorD (PhysicalD s (dyadicD (K:=K)))) (PinD s dyadicD 0) (PinD s dyadicD 1) ∧
        ∀ z, TraceD (PinD s dyadicD 0) xs z → ∀ y, BallD z ρ y →
          PhysicalD s (dyadicD (K:=K)) y ∧ InteriorD (PhysicalD s (dyadicD (K:=K))) y := by
  obtain ⟨_,s,h,c,d,p,q⟩ := ieee_euclidean_soundness complete ok
  refine ⟨s,h,c,d,p,q,?_⟩
  intro xs a ρ e
  have g := statement_goodD (parse_successD _ _ _ h)
  have u := stream_clearanceD dyadic_orderD g e
  exact ⟨u.1,stream_pathD dyadic_orderD g e,u.2⟩
end RN

import Theorem32

/-! Uniform bounds from the existing unary and binary reader. The
guard count is derived from the row reader fuel, including streams
with nonminimal signed or binary encodings. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}

theorem decoded_rows {α : Type} (D : Bits.Codec α) (m : Nat)
    {t u : Bits.Stream} {L : List α} (h : Bits.rowsGet D m t = some (L,u)) :
    L.length < m := by
  induction m generalizing t u L with
  | zero => contradiction
  | succ m ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      cases b
      · change some ([],t) = some (L,u) at h
        cases Option.some.inj h
        exact Nat.succ_pos _
      rw [Bits.rowsGet] at h
      obtain ⟨⟨x,t'⟩,_,k⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨l,v⟩,r,a⟩ := Option.bind_eq_some_iff.mp k
      have g := ih r
      change some (x::l,v) = some (L,u) at a
      cases Option.some.inj a
      exact Nat.succ_lt_succ g

theorem rows_le (h : readBits3 s = some I) : I.body.words.length < s.length := by
  obtain ⟨⟨⟨u,v,ws⟩,t⟩,m,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,base,rest⟩ := pair_split m
  obtain ⟨q,body,tail⟩ := pair_split rest
  have top : r.length ≤ s.length :=
    (Bounds.pair (unary_bound s.length) (Bounds.pair (exp_bound _) (exp_bound _))
      (Nat.le_refl _) base).1
  have mid : q.length ≤ r.length :=
    (Bounds.pair (Bounds.pair (point_bound _) (point_bound _))
      (Bounds.pair (point_bound _) (point_bound _)) top body).1
  have size := decoded_rows rowCode q.length (t:=q) (L:=ws) (u:=t) tail
  cases t with
  | cons => contradiction
  | nil =>
    obtain ⟨F,_,g⟩ := Option.bind_eq_some_iff.mp e
    change some (unpack F v ws) = _ at g
    cases Option.some.inj g
    simp only [unpack,List.length_map]; omega

theorem rank_limit (h : formatCharge F ≤ n) : Rank.K F < 2^n :=
  Nat.lt_of_lt_of_le (rank_count F) (Nat.pow_le_pow_right (by decide) h)

theorem block_limit (h : formatCharge F ≤ n) {i : Int} (a : i.natAbs ≤ Rank.K F + 1) :
    i.natAbs / Rank.B F ≤ n+2 := by
  have p : 0 < Rank.B F := Nat.pow_pos (by decide)
  have z : 0 < Rank.B F*((F.hi-F.lo).toNat+2) := Nat.mul_pos p (by omega)
  have b : i.natAbs ≤ Rank.B F*((F.hi-F.lo).toNat+2) := by
    unfold Rank.K at a; omega
  have v := Nat.div_le_div_right (c:=Rank.B F) b
  rw [Nat.mul_div_cancel_left _ p] at v
  unfold formatCharge at h
  omega

theorem bounds (ok : I.Legal) (t : Fin 3) :
    -(Rank.K (fmt I) : Int) ≤ (box I t).a ∧ (box I t).b ≤ (Rank.K (fmt I) : Int) :=
  ⟨(endpoints (K:=Rat) ok t).1.1.1,(endpoints (K:=Rat) ok t).2.1.2⟩

theorem band_count (h : readBits3 s = some I) (ok : I.Legal) (t : Fin 3) :
    bands I t ≤ 2*s.length+6 := by
  have hi := (box I t).valid
  have m := bounds ok t
  have a : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have p := block_limit a (i:=(box I t).a) (by omega)
  have q := block_limit a (i:=(box I t).b) (by omega)
  unfold bands band
  generalize (box I t).a.natAbs / Rank.B (fmt I) = i at p ⊢
  generalize (box I t).b.natAbs / Rank.B (fmt I) = j at q ⊢
  repeat' first | omega | split

def runMax (n : Nat) := 2*n+6 + n * (14*(4*n+14)) + 12

theorem cap_le (h : readBits3 s = some I) (ok : I.Legal) : cap I ≤ runMax s.length := by
  have a := band_count h ok 0
  have b := band_count h ok 1
  have c := band_count h ok 2
  unfold cap runMax
  exact Nat.add_le_add_right (Nat.add_le_add a (Nat.mul_le_mul (Nat.le_of_lt (rows_le h))
    (Nat.mul_le_mul_left _ (by omega)))) _

theorem length_bound (h : readBits3 s = some I) (ok : I.Legal) (t : Fin 3) :
    (box I t).len < 2^(s.length+1) := by
  have a := rank_limit (F:=fmt I) (read_charge h 0)
  have b := bounds ok t
  unfold Axis.len
  rw [Nat.pow_succ]; omega

theorem y_bound (h : readBits3 s = some I) (ok : I.Legal) :
    H I < 2^(s.length+1) ∧ lengthY I < 2^(s.length+1) := by
  have a := length_bound h ok 0
  have b := n_plus_one (s.length+1)
  unfold lengthY H; unfold Axis.len at a; omega

theorem steps_bound {m : Nat} (a : m < 2^(n+1)) : steps m ≤ n+1 := by
  by_cases p : m=0
  · simp [steps,p]
  have v := (Nat.log2_lt (by omega)).mpr a
  unfold steps; omega

theorem passes (h : readBits3 s = some I) (ok : I.Legal) :
    steps (H I) ≤ s.length+1 ∧ passBound I ≤ s.length * (4*(s.length+1)) := by
  have a := steps_bound (length_bound h ok 1)
  have b := steps_bound (length_bound h ok 2)
  exact ⟨steps_bound (y_bound h ok).1,Nat.mul_le_mul (Nat.le_of_lt (rows_le h)) (by omega)⟩

theorem levels_le (g : Input) (a n : Nat) : (g.levelsAt a n).length ≤ g.rules.length := by
  let L := (g.rules.filter fun c => decide (g.pos c a ≠ g.pos c (a+n) ∧
    level g.fmt (g.anchor a) < g.scale c (a+n))).map fun c => g.scale c (a+n)
  have l : L.length ≤ g.rules.length := by
    unfold L; rw [List.length_map]; exact List.length_filter_le _ _
  have d := Input.distinct_ok L
  exact Nat.le_trans (d.1.length_le_of_subset fun i m => (d.2 i).mp m) l

theorem depth_le (h : readBits3 s = some I) (ok : I.Legal) :
    (extract I).D (H I) ≤ 4*s.length := by
  apply ((extract I).height_iff _ _).mpr
  intro r _
  apply Nat.le_trans (levels_le ..)
  rw [(size ok).1]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt (rows_le h))

def fixedMax (n d : Nat) :=
  1 + runMax n * (2*(2*(n+1)+281)*70^d+4)

theorem fixed_depth (h : readBits3 s = some I) (ok : I.Legal) {d : Nat}
    (a : (extract I).D (H I) ≤ d) :
    (plan I).cost ≤ fixedMax s.length d := by
  apply Nat.le_trans (plan_spec I).2
  unfold nodeLimit fixedMax
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.min_le_right ..)
  apply Nat.mul_le_mul (Nat.le_trans (guard_certificate h ok).2.1 (cap_le h ok))
  have b := (passes h ok).1
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) a)) _

end Wiring.Phase.Guards.Front.Cost

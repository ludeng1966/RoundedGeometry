import RN32Proof.OrthantsD
open Lean.Grind Std
namespace RN
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
def meshD (t : Int) := if t%2 = 0 then q (t/2)*scale else wall (t/2)
theorem mesh_evenD (i : Int) : meshD (2*i) = q i*scale := by
  unfold meshD; rw [ite_eq_left (by omega),show 2*i/2 = i by omega]
theorem mesh_wallD (i : Int) : meshD (2*i+1) = wall i := by
  unfold meshD; rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]
theorem mesh_predD (i : Int) : meshD (2*i-1) = wall (i-1) := by
  rw [show 2*i-1 = 2*(i-1)+1 by omega,mesh_wallD]
theorem scale_mulD (a : Int) : 2*wall a = wall2 a * scale := by
  unfold wall; rw [Int.mul_left_comm,show 2*(scale/2) = scale by decide]
theorem mesh_strictD (i j : Int) (h : i < j) : meshD i < meshD j := by
  have step (u : Int) : meshD u < meshD (u+1) := by
    let k := u/2
    have sg := Int.mul_lt_mul_of_pos_right (strict (show k < k+1 by omega))
      (show 0 < scale by decide)
    have t := scale_mulD k
    rw [wall2,Int.add_mul] at t
    by_cases e : u = 2*k
    · rw [e,mesh_evenD,mesh_wallD]; omega
    · have a : u = 2*k+1 := by unfold k at *;omega
      rw [a,mesh_wallD,show 2*k+1+1 = 2*(k+1) by omega,mesh_evenD];omega
  have run (n : Nat) : meshD i < meshD (i+n+1) := by
    induction n with
    | zero => simpa using step i
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc];exact Int.lt_trans ih (step _)
  simpa only [show i+((j-i-1).toNat : Int)+1 = j by omega] using run (j-i-1).toNat

theorem key_cellD (x : Int) (l : -wall top < x) (h : x < wall top) :
    InAxis meshD ⟨key x,key x⟩ x := by
  have pos : 0 < scale := by decide
  obtain ⟨a,b⟩ := round_spec x scale pos
  change Valid (key x) at a
  have t (i : Int) (lo : -top ≤ i) (hi : i < top) :
      key x ≤ i ↔ x < wall i ∨ (x = wall i ∧ i%2 = 0) := by
    have g := b i lo hi; rw [← scale_mulD] at g; unfold key;omega
  unfold InAxis; simp only [mesh_predD,mesh_wallD]
  unfold Valid at a
  have left : wall (key x-1) ≤ x ∧ (x = wall (key x-1) → key x%2 = 0) := by
    by_cases e : key x = -top
    · rw [e,show wall (-top-1) = -wall top by decide];omega
    have := t (key x-1) (by omega) (by omega);omega
  by_cases e : key x = top
  · rw [e] at left ⊢;omega
  have := t (key x) (by omega) (by omega);omega

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
def EmbedD (f : Int → K) := ∀ i j, i < j → f i < f j
theorem emb_leD {f : Int → K} (hf : EmbedD f) (i j) : f i ≤ f j ↔ i ≤ j := by
  constructor
  · intro h; by_cases a : j < i
    · have := hf j i a; grind
    · omega
  · intro h; by_cases a : i = j
    · grind
    · have := hf i j (by omega); grind
theorem emb_eqD {f : Int → K} (hf : EmbedD f) (i j) : f i = f j ↔ i = j := by
  have := emb_leD hf i j; have := emb_leD hf j i; grind
theorem emb_ltD {f : Int → K} (hf : EmbedD f) (i j) : f i < f j ↔ i < j := by
  have := emb_leD hf j i; grind

def wallAxisD (f : Int → K) := fun t => f (meshD t)
omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] in
theorem axis_orderD {f : Int → K} (hf : EmbedD f) : EmbedD (wallAxisD f) :=
  fun i j h => hf _ _ (mesh_strictD i j h)
theorem key_embedD {f : Int → K} (hf : EmbedD f) (x : Int)
    (l : -wall top < x) (h : x < wall top) :
    InAxis (wallAxisD f) ⟨key x,key x⟩ (f x) := by
  simpa only [InAxis,wallAxisD,emb_leD hf,emb_eqD hf] using key_cellD x l h

def AtRankD (w : Int → K) (i : Int) (x : K) := InAxis w ⟨i,i⟩ x
theorem rank_orderD {w : Int → K} (hw : EmbedD w) {i j : Int} {x y : K}
    (a : AtRankD w i x) (b : AtRankD w j y) (h : x ≤ y) : i ≤ j := by
  by_cases t : i ≤ j
  · exact t
  have u : w (2*i-1) ≤ w (2*j+1) := by have := a.1; have := b.2.1; grind
  have := (emb_leD hw _ _).mp u
  have e : 2*i-1 = 2*j+1 := by omega
  have l := a.1; have r := b.2.1
  rw [e] at l
  have p : i%2 = 0 := a.2.2.1 (by dsimp;rw [e];grind)
  have q : j%2 = 0 := b.2.2.2 (by grind)
  omega

theorem rank_boxD {w : Int → K} (hw : EmbedD w) {i : Int} {x : K}
    (a : AtRankD w i x) (s : Seg) : InAxis w s x ↔ s.has i := by
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,r,u,v⟩
    have z := a.1; have t := a.2.1
    have m := (emb_leD hw (2*s.a-1) (2*i+1)).mp (by grind)
    have n := (emb_leD hw (2*i-1) (2*s.b+1)).mp (by grind)
    constructor
    · by_cases e : 2*s.a-1 = 2*i+1
      · rw [e] at l
        have := u (by rw [e];grind)
        have p : i%2 = 0 := a.2.2.2 (by grind);omega
      · omega
    · by_cases e : 2*i-1 = 2*s.b+1
      · rw [e] at z
        have := v (by grind)
        have p : i%2 = 0 := a.2.2.1 (by dsimp;rw [e];grind);omega
      · omega
  · rintro ⟨l,r⟩
    have m := (emb_leD hw (2*s.a-1) (2*i-1)).mpr (by omega)
    have n := (emb_leD hw (2*i+1) (2*s.b+1)).mpr (by omega)
    have z := a.1; have t := a.2.1
    refine ⟨by grind,by grind,?_,?_⟩
    · intro e
      have := (emb_leD hw (2*i-1) (2*s.a-1)).mp (by grind)
      have eq : s.a = i := by omega
      rw [eq]; exact a.2.2.1 (by rw [← eq]; exact e)
    · intro e
      have := (emb_leD hw (2*s.b+1) (2*i+1)).mp (by grind)
      have eq : s.b = i := by omega
      rw [eq]; exact a.2.2.2 (by rw [← eq];exact e)

theorem rank_existsD {w : Int → K} (hw : EmbedD w) {l h : Int} {x y z : K}
    (a : AtRankD w l x) (b : AtRankD w h y) (lo : x ≤ z) (hi : z ≤ y) :
    ∃ i, AtRankD w i z := by
  have lh := rank_orderD hw a b (by grind)
  have run (n : Nat) (i : Int) (bound : h-i ≤ n)
      (u : w (2*i-1) ≤ z) (v : z = w (2*i-1) → i%2 = 0) : ∃ j, AtRankD w j z := by
    induction n using Nat.strongRecOn generalizing i with
    | ind n rec =>
    by_cases e : z < w (2*i+1) ∨ (z = w (2*i+1) ∧ i%2 = 0)
    · exact ⟨i,u,by grind,v,by grind⟩
    have t : i < h := by
      have r := b.2.1
      by_cases eq : i = h
      · subst i; have := b.2.2.2; dsimp at this; grind
      by_cases gt : h < i
      · have := hw (2*h+1) (2*i+1) (by omega); grind
      · omega
    match n with
    | 0 => omega
    | n+1 =>
      apply rec n (by omega) (i+1) (by omega)
      · rw [show 2*(i+1)-1 = 2*i+1 by omega];grind
      · rw [show 2*(i+1)-1 = 2*i+1 by omega]; intro eq
        have ne : i%2 ≠ 0 := fun a => e (.inr ⟨eq,a⟩);omega
  exact run (h-l).toNat l (by omega) (by have := a.1;grind)
    (fun e => a.2.2.1 (by have := a.1;grind))
end RN
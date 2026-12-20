import RowsWords
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

def before (L : List Int) (x : Int) := (L.filter (· < x)).length
theorem before_le (L : List Int) (x : Int) : before L x ≤ L.length :=
  List.length_filter_le _ _
theorem before_low {L : List Int} (h : ∀ z ∈ L, x ≤ z) : before L x = 0 := by
  unfold before; rw [List.filter_eq_nil_iff.mpr (by intro z hz; simp; exact h _ hz)]; rfl
theorem before_high {L : List Int} (h : ∀ z ∈ L, z < x) : before L x = L.length := by
  unfold before; rw [List.filter_eq_self.mpr (by intro z hz; simp; exact h _ hz)]
theorem before_mono (L : List Int) (l : x ≤ y) :
    before L x ≤ before L y ∧ (before L x = before L y → ∀ z ∈ L, x ≤ z → y ≤ z) := by
  induction L with
  | nil => simp [before]
  | cons a L ih =>
    have := ih.1
    simp only [before,List.filter_cons,List.mem_cons] at *
    split <;> split <;> simp only [List.length_cons,decide_eq_true_eq] at * <;>
      refine ⟨by omega,?_⟩ <;> intro e z hz g <;> rcases hz with h|h <;>
      first | omega | exact ih.2 (by omega) z h g

theorem before_step (L : List Int) (x : Int) (n : L.Nodup) :
    before L (x+1) = before L x + if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp [before]
  | cons y L ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp n
    have e := ih d
    simp only [before,List.filter_cons,List.mem_cons,decide_eq_true_eq] at e ⊢
    by_cases a : x=y
    · subst y; simp [h,show x < x+1 by omega] at e ⊢; omega
    simp only [a,false_or]
    by_cases t : y < x
    · simp [t,show y < x+1 by omega,e]; omega
    simp [t,show ¬ y < x+1 by omega,e]

theorem before_near {L : List Int} (h : Next x y) (u : x ∉ L) (v : y ∉ L) :
    before L x = before L y := by
  unfold before
  congr 1
  apply List.filter_congr
  intro z hz
  have : z ≠ x := by rintro rfl; contradiction
  have : z ≠ y := by rintro rfl; contradiction
  unfold Next at h; simp; omega

theorem before_exists {L : List Int} {a b : Int} (n : L.Nodup)
    (sep : L.Pairwise (fun x y => x+2 ≤ y ∨ y+2 ≤ x))
    (ab : a ≤ b) (bd : ∀ z ∈ L, a < z ∧ z < b) (h : i ≤ L.length) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ x ∉ L ∧ before L x = i := by
  have adj {x : Int} (m : x ∈ L) : x+1 ∉ L := by
    have aux (M : List Int) (p : M.Pairwise (fun x y => x+2 ≤ y ∨ y+2 ≤ x))
        (t : x ∈ M) (u : x+1 ∈ M) : False := by
      induction M with
      | nil => simp at t
      | cons y M ih =>
        obtain ⟨l,r⟩ := List.pairwise_cons.mp p
        rcases List.mem_cons.mp t with e|e <;> rcases List.mem_cons.mp u with g|g
        · omega
        · have := l _ g; omega
        · have := l _ e; omega
        exact ih r e g
    exact aux L sep m
  have find (d : Nat) (hi : a+d ≤ b) (en : i ≤ before L (a+d)) :
      ∃ x, a ≤ x ∧ x ≤ b ∧ x ∉ L ∧ before L x = i := by
    induction d with
    | zero =>
      simp only [Int.natCast_zero,Int.add_zero] at en
      have e := before_low (x:=a) (L:=L) (fun z hz => Int.le_of_lt (bd _ hz).1)
      exact ⟨a,by omega,ab,fun t => by have := bd a t; omega,by omega⟩
    | succ d ih =>
      rw [Int.natCast_succ,← Int.add_assoc,before_step _ _ n] at en
      by_cases t : i ≤ before L (a+d)
      · exact ih (by omega) t
      split at en
      · rename_i m
        exact ⟨a+d+1,by omega,by omega,adj m,by rw [before_step _ _ n,ite_eq_left m]; omega⟩
      omega
  apply find (b-a).toNat (by omega)
  rw [show a+↑(b-a).toNat = b by omega,before_high (fun z hz => (bd _ hz).2)]
  exact h

theorem holes_sep (a : j < N f) (b : c < f.m) (d : i < f.d) :
    (holes f j c i).Pairwise (fun x y => x+2 ≤ y ∨ y+2 ≤ x) := by
  apply List.pairwise_map.mpr
  have nod : ((f.cuts c i).filter (active (gray j))).Nodup :=
    (f.unique _ b _ d).sublist List.filter_sublist
  apply nod.imp_of_mem
  intro u v hu hv ne
  obtain ⟨mu,t⟩ := List.mem_filter.mp hu
  obtain ⟨mv,w⟩ := List.mem_filter.mp hv
  have m := f.scope _ b _ d _ mu
  have n := f.scope _ b _ d _ mv
  by_cases e : u.bit = v.bit
  · unfold active at t w
    rw [e] at t
    have same : u.prime = v.prime := by
      cases hu : u.prime <;> cases hv : v.prime <;> cases hg : gray j v.bit <;> simp_all
    exact False.elim (ne (by cases u; cases v; simp_all))
  by_cases l : u.bit < v.bit
  · exact .inr (apart (anch a) m n l)
  exact .inl (apart (anch a) n m (by omega))

theorem segment_exists (a : j < N f) (b : c < f.m) (d : i < f.d)
    (u : v ≤ (holes f j c i).length) :
    ∃ p, Line f j c i p ∧ before (holes f j c i) p.x = v := by
  have := core_bounds f
  have sep := holes_sep a b d
  have n : (holes f j c i).Nodup :=
    List.Pairwise.imp (fun {x y} h => by omega) sep
  obtain ⟨x,l,r,g,e⟩ := before_exists (a:=leftGap f) (b:=rightGap f) n sep
    (by omega) (fun _ => hole_bound a b d) u
  exact ⟨⟨liveK j,x,lane f c i-j⟩,⟨a,b,d,rfl,by simp,by change Full f x; unfold Full; omega,g⟩,e⟩

def broken (f : Spec) (j c : Nat) :=
  (List.range f.d).all fun i => decide (0 < (holes f j c i).length)

def loss (f : Spec) (j : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => loss f j v + (broken f j v).toNat

def failures (f : Spec) (j : Nat) := loss f j f.m
def wins (f : Spec) := (List.range (N f)).any (fun j => failures f j == 0)

theorem loss_mono (f : Spec) (j : Nat) (h : v ≤ w) : loss f j v ≤ loss f j w := by
  induction w with
  | zero => rw [show v=0 by omega]; omega
  | succ w ih =>
    by_cases e : v=w+1
    · rw [e]; omega
    have := ih (by omega)
    rw [loss]; omega

theorem loss_surj (f : Spec) (j : Nat) (h : i ≤ loss f j w) :
    ∃ v, v ≤ w ∧ loss f j v = i := by
  induction w with
  | zero => exact ⟨0,by omega,by simp [loss] at h ⊢; omega⟩
  | succ w ih =>
    by_cases e : i ≤ loss f j w
    · obtain ⟨v,b,g⟩ := ih e; exact ⟨v,by omega,g⟩
    exact ⟨_,Nat.le_refl _,by rw [loss] at h ⊢; cases t : broken f j w <;> simp [t] at h ⊢ <;> omega⟩

theorem no_break : broken f j c = false ↔ ∃ i, i < f.d ∧ holes f j c i = [] := by
  simp [broken,List.all_eq_false]

theorem wins_iff : wins f = true ↔ ∃ j, j < N f ∧ failures f j = 0 := by
  simp [wins]

end Wiring.Rows

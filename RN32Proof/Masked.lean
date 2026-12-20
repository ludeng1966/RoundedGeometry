import RN32Proof.Transport
namespace RN
def keeps (m mask i : Nat) := i < 2 ∨ mask.testBit (wordAt m i) = true
def masked (s : Stmt) (o : Bool) (l h : Int) (M : Nat) : Graph := fun i j =>
  World s o l h i j ∧ keeps s.words.size M i ∧ keeps s.words.size M j
variable {s : Stmt} {o : Bool} {l h : Int} {M N : Nat}
theorem located_mask {i : Nat} (t : incident (masked s o l h M) i) :
    (i < 2 ∨ Here s.words.size l h i) ∧ keeps s.words.size M i := by
  rcases t with ⟨j,e|e⟩
  · exact ⟨located ⟨j,.inl e.1⟩,e.2.1⟩
  · exact ⟨located ⟨j,.inr e.1⟩,e.2.2⟩

def RodD (s : Stmt) (o : Bool) (l h : Int) (w : Nat) :=
  ∀ d, d < s.axes.size → d ≠ 0 → (s.axes[d]!.span o).live ∧
    (cut s o d w l).live ∧ cut s o d w l = cut s o d w h

theorem rod_edge {w : Nat} (hw : w < s.words.size) (active : M.testBit w)
    (rod : RodD s o l h w) {j : Int} (lo : l ≤ j) (hi : j+1 ≤ h) :
    masked s o l h M (code s.words.size j w) (code s.words.size (j+1) w) := by
  have dec (a) := decode s.words.size a w (by omega)
  have pos (a) : 2 ≤ code s.words.size a w := by unfold code; omega
  have out (i : Fin (Dim s)) (u : i.val ≠ 0) (a) (b : l ≤ a) (c : a ≤ h) :
      cell s o a w i = cut s o i.val w l := by
    obtain ⟨r,_,e⟩ := rod i.val i.isLt u
    simp only [cell,ite_eq_right u,stationary_rod s o _ _ r e a b c]
  have live (a) (b : l ≤ a) (c : a ≤ h) : liveND (cell s o a w) := by
    intro i
    by_cases u : i.val = 0
    · simp [cell,u,Seg.live]
    rw [out i u a b c]; exact (rod _ i.isLt u).2.1
  have ov (i : Fin (Dim s)) (u : i.val ≠ 0) :
      overlap (cell s o j w i) (cell s o (j+1) w i) := by
    rw [out i u _ lo (by omega),out i u _ (by omega) hi]
    have a := (rod _ i.isLt u).2.1
    simp only [overlap,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨a,a⟩
  have contact' : touch o (cell s o j w) (cell s o (j+1) w) := by
    rw [touch_spec]; unfold contactP; split
    · constructor
      · intro i
        by_cases u : i.val = 0
        · simp only [cell,u,ite_true,near,Bool.and_eq_true,decide_eq_true_eq]; omega
        have a := ov i u
        simp only [overlap,near,Bool.and_eq_true,decide_eq_true_eq] at *; omega
      · intro i k a b
        have c : i.val = 0 := Classical.byContradiction (fun u => a (ov i u))
        have e : k.val = 0 := Classical.byContradiction (fun u => b (ov k u))
        exact Fin.ext (c.trans e.symm)
    · by_cases even : j%2 = 0
      · left; intro i
        by_cases u : i.val = 0
        · simp [cell,u,owns,even]
        · simp [owns,ov i u]
      · right; intro i
        by_cases u : i.val = 0
        · simp [cell,u,owns,show (j+1)%2 = 0 by omega]
        have t := ov i u
        simp only [overlap,owns,Bool.or_eq_true,Bool.and_eq_true] at t ⊢; grind
  simp only [masked,World,Here,block,keeps,fun a => (dec a).1,fun a => (dec a).2]
  exact ⟨⟨⟨pos _,hw,lo,by omega⟩,live _ lo (by omega),.inr
    ⟨⟨pos _,hw,by omega,hi⟩,live _ (by omega) hi,by omega,by omega,contact'⟩⟩,
    .inr active,.inr active⟩

theorem rod_walk {w : Nat} (hw : w < s.words.size) (active : M.testBit w)
    (rod : RodD s o l h w) {j : Int} (lo : l ≤ j) (hi : j ≤ h) :
    Walk (masked s o l h M) (code s.words.size j w) (code s.words.size l w) := by
  have step (n : Nat) (hn : l+n ≤ h) :
      Walk (masked s o l h M) (code s.words.size (l+n) w) (code s.words.size l w) := by
    induction n with
    | zero => simp; exact .refl _
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      exact (Walk.edge (rod_edge hw active rod (by omega) (by omega))).symm.trans (ih (by omega))
  simpa only [show l+((j-l).toNat : Int) = j by omega] using step (j-l).toNat (by omega)

theorem rods_anchor (rods : ∀ w, w < s.words.size → M.testBit w → N.testBit w → RodD s o l h w) :
    Anchored (masked s o l h M) (masked s o l h N) (Port s.words.size l h) := by
  intro i a b
  obtain ⟨u,v⟩ := located_mask a
  have t := (located_mask b).2
  rcases u with p|⟨hi,hw,lo,up⟩
  · exact ⟨i,.inl p,.refl _,.refl _⟩
  have x := v.resolve_left (by omega)
  have y := t.resolve_left (by omega)
  have r := rods _ hw x y
  have c := rod_walk hw x r lo up
  have e := rod_walk hw y r lo up
  rw [recode _ _ hi] at c e
  have z := decode s.words.size l (wordAt s.words.size i) (by omega)
  exact ⟨_,.inr ⟨by rw [z.2]; exact hw,.inl z.1⟩,c,e⟩

def ApartD (s : Stmt) (o : Bool) (l h : Int) (u v : Nat) :=
  ∃ d : Fin (Dim s), d.val ≠ 0 ∧ (s.axes[d.val]!.span o).live ∧
    ((cut s o d.val u h).a > (cut s o d.val u l).b ∨
     (cut s o d.val v h).a > (cut s o d.val v l).b ∨
     (cut s o d.val u l).b+2 ≤ (cut s o d.val v h).a ∨
     (cut s o d.val v l).b+2 ≤ (cut s o d.val u h).a)

theorem world_near {i j : Nat} (a : World s o l h i j) (hj : 2 ≤ j)
    (d : Fin (Dim s)) : near (block s o i d) (block s o j d) := by
  rcases a.2.2 with m|⟨_,v,_,_,t⟩
  · have := m.1; omega
  rw [touch_spec] at t
  unfold contactP at t
  split at t
  · exact t.1 d
  have hx := a.2.1 d; have hy := v d
  unfold Seg.live at hx hy
  have u := t.imp (fun a => a d) (fun a => a d)
  simp only [near,owns,overlap,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u ⊢
  omega

theorem world_apart {i j : Nat} (a : World s o l h i j) (hj : 2 ≤ j)
    (sep : ApartD s o l h (wordAt s.words.size i) (wordAt s.words.size j)) : False := by
  obtain ⟨d,hd,r,t⟩ := sep
  have u := world_near a hj d
  obtain ⟨x,y,m|⟨z,v,_⟩⟩ := a
  · have := m.1; omega
  have hy := y d; have hv := v d
  simp only [block,cell,ite_eq_right hd] at hy hv u
  exact cross_exclusion s o _ _ _ r t x.2.2.1 x.2.2.2 z.2.2.1 z.2.2.2 hy hv u

def SeparateD (s : Stmt) (o : Bool) (l h : Int) (M N : Nat) :=
  ∀ u v, u < s.words.size → v < s.words.size →
    M.testBit u → ¬ N.testBit u → N.testBit v → ¬ M.testBit v → ApartD s o l h u v

theorem masked_union (sep : SeparateD s o l h M N) :
    masked s o l h (M ||| N) = unionG (masked s o l h M) (masked s o l h N) := by
  funext i j; apply propext
  simp only [masked,keeps,unionG,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ⟨w,x,y⟩
    by_cases t : j < 2
    · grind
    have a := w.1.2.1
    have b : wordAt s.words.size j < s.words.size := by
      rcases w.2.2 with z|z
      · exact False.elim (t z.1)
      · exact z.1.2.1
    have f := fun p q r u => world_apart w (by omega) (sep _ _ a b p q r u)
    have g : N.testBit (wordAt s.words.size i) → ¬ M.testBit (wordAt s.words.size i) →
        M.testBit (wordAt s.words.size j) → ¬ N.testBit (wordAt s.words.size j) → False := by
      intro p q r u
      obtain ⟨d,hd,live,e⟩ := sep _ _ b a r u p q
      exact world_apart w (by omega) ⟨d,hd,live,by grind⟩
    grind
  · grind

theorem masked_amalg_exact {a b : Frame}
    (rods : ∀ w, w < s.words.size → M.testBit w → N.testBit w → RodD s o l h w)
    (sep : SeparateD s o l h M N)
    (x : Exact (masked s o l h M) (Port s.words.size l h) a)
    (y : Exact (masked s o l h N) (Port s.words.size l h) b) :
    Exact (masked s o l h (M ||| N)) (Port s.words.size l h) ⟨a.es ++ b.es,a.closed+b.closed⟩ := by
  rw [masked_union sep]; exact amalg_exact (rods_anchor rods) x y
end RN
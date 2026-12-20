import RN32Proof.Masked
namespace RN
abbrev EndD (r : Seg) (l p k a b : Int) :=
  let t := (a-b)/k
  0 ≤ t ∧ t%2 = 0 ∧ a-b = k*t ∧ (t ≠ 0 → r.a < b ∧ a < r.b ∧ bin (b-1) = bin (a+1) ∧
    t*(q b-q (b-1)) = p*(q (l+1)-q l))
abbrev SafeD (x z y t : Seg) :=
  z.a > x.b ∨ t.a > y.b ∨ x.a-z.a = y.b-t.b ∨ x.a ≤ t.b ∨ z.a ≥ y.b+2
abbrev AxisD (r : Seg) (l p k : Int) (m M : Nat) (a b : Nat → Seg) :=
  r.a ≤ r.b ∧ ∀ w, w < m → M.testBit w →
    EndD r l p k (a w).a (b w).a ∧ EndD r l p k (a w).b (b w).b ∧
    ∀ v, v < m → M.testBit v → SafeD (a w) (b w) (a v) (b v)
abbrev AppendOK (s : Stmt) (o : Bool) (l h p k : Int) (M : Nat) :=
  0 < p ∧ p%2 = 0 ∧ 2 ≤ k ∧ h-l = k*p ∧ bin l = bin h ∧
  (∀ i, i < s.pins.size → s.pins[i]![0]! < l ∨ h < s.pins[i]![0]!) ∧
  ∀ d, d < s.axes.size → d ≠ 0 →
    AxisD (s.axes[d]!.span o) l p k s.words.size M (fun w => cut s o d w l) (fun w => cut s o d w h)

set_option synthInstance.maxSize 8192
instance decAppend (s : Stmt) (o : Bool) (l h p k : Int) (M : Nat) :
    Decidable (AppendOK s o l h p k M) := by
  unfold AppendOK AxisD EndD SafeD; dsimp only; infer_instance

variable {s : Stmt} {o : Bool} {l h p k j t : Int} {M w v : Nat}
theorem append_bounds (cp : AppendOK s o l h p k M) :
    l+2*p ≤ h ∧ (h-l-p)%2 = 0 := by
  obtain ⟨a,b,c,e,_⟩ := cp
  have := Int.mul_le_mul_of_nonneg_right c (show 0 ≤ p by omega)
  have u : (k*p)%2 = 0 := by rw [Int.mul_emod,b]; simp
  omega

theorem append_directed (cp : AppendOK s o l h p k M)
    (hw : w < s.words.size) (aw : M.testBit w) (hv : v < s.words.size) (av : M.testBit v)
    (a : l ≤ j) (b : j ≤ l+p) (c : l ≤ t) (e : t ≤ l+p)
    (i : Fin (Dim s)) :
    let D := h-l-p
    let x := cell s o j w i
    let y := cell s o t v i
    let X := cell s o (j+D) w i
    let Y := cell s o (t+D) v i
    X.a%2 = x.a%2 ∧ Y.b%2 = y.b%2 ∧
    ((x.live ∧ y.live ∨ X.live ∧ Y.live) → Directed x y X Y) ∧
    (w = v → j = t → (X.live ↔ x.live)) := by
  have bd := append_bounds cp
  dsimp only
  by_cases z : i.val = 0
  · simp only [cell,z,ite_true,Directed,Seg.live]; omega
  simp only [cell,ite_eq_right z]
  obtain ⟨pp,_,kp,len,hb,_,ax⟩ := cp
  obtain ⟨hr,u⟩ := ax i.val i.isLt z
  obtain ⟨lo,_,safe⟩ := u w hw aw
  have hi := (u v hv av).2.1
  have sep := safe v hv av
  let r := s.axes[i.val]!.span o
  let A := cut s o i.val w l
  let B := cut s o i.val w h
  let C := cut s o i.val v l
  let F := cut s o i.val v h
  let x := cut s o i.val w j
  let y := cut s o i.val v t
  let X := cut s o i.val w (j+(h-l-p))
  let Y := cut s o i.val v (t+(h-l-p))
  let g := (A.a-B.a)/k
  let f := (C.b-F.b)/k
  have low : X.a = x.a-(k-1)*g := by
    have H := append_endpoint r hr (s.words[w]![i.val-1]!.a-1) 0 (.inl rfl)
      l h p k A.a B.a g (by rw [Int.sub_zero];rfl) (by rw [Int.sub_zero];rfl)
      kp len lo.2.2.1 pp lo.1 hb lo.2.2.2 j a b
    simp only [Int.sub_zero] at H
    exact H
  have high : Y.b = y.b-(k-1)*f :=
    append_endpoint r hr s.words[v]![i.val-1]!.b 1 (.inr rfl) l h p k C.b F.b f rfl rfl
      kp len hi.2.2.1 pp hi.1 hb hi.2.2.2 t c e
  have eg : ((k-1)*g)%2 = 0 := by rw [Int.mul_emod,show g%2 = 0 from lo.2.1]; simp
  have ef : ((k-1)*f)%2 = 0 := by rw [Int.mul_emod,show f%2 = 0 from hi.2.1]; simp
  have ai := cut_antiD s o i.val w hr l j a
  have bi := cut_antiD s o i.val w hr j (j+(h-l-p)) (by omega)
  have ci := cut_antiD s o i.val w hr (j+(h-l-p)) h (by omega)
  have at' := cut_antiD s o i.val v hr l t c
  have bt := cut_antiD s o i.val v hr t (t+(h-l-p)) (by omega)
  have ct := cut_antiD s o i.val v hr (t+(h-l-p)) h (by omega)
  have same : A.a-B.a = C.b-F.b → (k-1)*g = (k-1)*f := by
    intro eq; unfold g f; rw [eq]
  change B.a > A.b ∨ F.a > C.b ∨ A.a-B.a = C.b-F.b ∨ A.a ≤ F.b ∨ B.a ≥ C.b+2 at sep
  dsimp only [A,B,C,F,x,y,X,Y] at low high same sep
  refine ⟨by omega,by omega,?_,?_⟩
  · unfold Directed Seg.live; rcases sep with u|u|u|u|u
    · omega
    · omega
    · have := same u; omega
    · omega
    · omega
  · intro eq jt
    subst v; subst t
    unfold Seg.live
    rcases sep with u|u|u|u|u
    · omega
    · omega
    · have := same u; omega
    · omega
    · omega

theorem append_edges (cp : AppendOK s o l h p k M)
    (hw : w < s.words.size) (aw : M.testBit w) (hv : v < s.words.size) (av : M.testBit v)
    (a : l ≤ j) (b : j ≤ l+p) (c : l ≤ t) (e : t ≤ l+p) :
    let D := h-l-p
    (liveND (cell s o (j+D) w) ↔ liveND (cell s o j w)) ∧
    (liveND (cell s o j w) → liveND (cell s o t v) →
      touch o (cell s o (j+D) w) (cell s o (t+D) v) = touch o (cell s o j w) (cell s o t v)) := by
  intro D
  refine ⟨forall_congr' (fun i => (append_directed cp hw aw hw aw a b a b i).2.2.2 rfl rfl),?_⟩
  intro x y
  have f := fun i => (append_directed cp hw aw hv av a b c e i).2.2.1 (.inl ⟨x i,y i⟩)
  have g := fun i => (append_directed cp hv av hw aw c e a b i).2.2.1 (.inl ⟨y i,x i⟩)
  have u := fun i => local_votes (f i) (g i)
  apply Bool.eq_iff_iff.mpr
  simp only [D,touch_spec,contactP,fun i => (u i).1,fun i => (u i).2.1,
    fun i => (u i).2.2,fun i => (local_votes (g i) (f i)).1]
end RN
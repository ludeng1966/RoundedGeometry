import RN32Proof.Geometry
namespace RN
def Anti (E : Int → Int) := ∀ i j, i ≤ j → E j ≤ E i
theorem stationary {E : Int → Int} (m : Anti E) {l h j : Int}
    (e : E l = E h) (a : l ≤ j) (b : j ≤ h) : E j = E l := by
  have := m l j a; have := m j h b; omega

theorem cancel {l p a b s i j : Int}
    (x : bin (b-1) = bin (a+1)) (y : bin l = bin (l+2*p))
    (eq : s * stride (expn (b-1).natAbs) = p * stride (expn l.natAbs))
    (ps : 0 ≤ s) (_pp : 0 < p) (u : b-1 ≤ i-s) (v : i ≤ a+1)
    (w : l ≤ j) (z : j ≤ l+p) : q (i-s)+q (j+p) = q i+q j := by
  rw [affine (j:=i-s) x u (by omega),affine (j:=j+p) y (by omega) (by omega),
      affine (j:=i) x (by omega) v,affine (j:=j) y w (by omega)]
  rw [show i-s-(b-1) = i-(b-1)-s by omega, show j+p-l = j-l+p by omega,
      Int.sub_mul, Int.add_mul,eq]
  omega

-- A first-true cut also represents an upper endpoint after adding one.
def CutSpec (E : Int → Int) (test : Int → Prop) (lo hi : Int) :=
  ∀ j i, lo ≤ i → i ≤ hi → (test (q i + q j) ↔ E j ≤ i)
theorem shift_cut {E : Int → Int} {test : Int → Prop} {lo hi l p a b s : Int}
    (spec : CutSpec E test lo hi) (mono : Anti E)
    (al : E l = a) (_bh : E (l+2*p) = b) (hs : a-b = 2*s)
    (pp : 0 < p) (ps : 0 < s) (lb : lo < b) (ub : a < hi)
    (x : bin (b-1) = bin (a+1)) (y : bin l = bin (l+2*p))
    (eq : s * stride (expn (b-1).natAbs) = p * stride (expn l.natAbs)) :
    E (l+p) = a-s ∧ ∀ j, l ≤ j → j ≤ l+p →
      b-1 ≤ E j-1-s ∧ E j+1 ≤ a+1 ∧ E (j+p) = E j-s := by
  have move (j : Int) (u : l ≤ j) (v : j ≤ l+p) (low : b+s ≤ E j) (high : E j ≤ a) :
      E (j+p) = E j-s := by
    have same (i : Int) (m : E j-1 ≤ i) (n : i ≤ E j) :
        E (j+p) ≤ i-s ↔ E j ≤ i := by
      rw [← spec _ _ (by omega) (by omega), ← spec j i (by omega) (by omega),
        cancel x y eq (by omega) pp (by omega) (by omega) u v]
    have := same (E j) (by omega) (by omega)
    have := same (E j-1) (by omega) (by omega)
    omega
  have mid := move l (by omega) (by omega) (by omega) (by omega)
  refine ⟨by omega,?_⟩
  intro j u v
  have := mono l j u
  have := mono j (l+p) v
  exact ⟨by omega,by omega,move j u v (by omega) (by omega)⟩

theorem boundary_spec (r : Seg) (k : Int) (_live : r.live) :
    CutSpec (fun j => boundary r j k)
      (fun t => 2*t > wall2 k ∨ (2*t = wall2 k ∧ k%2 ≠ 0)) r.a r.b := by
  intro j i lo hi
  unfold boundary
  have m : ∀ a b : Int, a ≤ b →
      (2*q a > wall2 k - 2*q j || (2*q a == wall2 k - 2*q j && k%2 != 0)) = true →
      (2*q b > wall2 k - 2*q j || (2*q b == wall2 k - 2*q j && k%2 != 0)) = true := by
    intro a b ab h
    by_cases e : a = b
    · exact e ▸ h
    have := strict (show a < b by omega)
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at *
    omega
  have t := (lower_spec (fun a => 2*q a > wall2 k - 2*q j ||
    (2*q a == wall2 k - 2*q j && k%2 != 0)) m r.a (r.b+1) (by omega)).2.2 i lo (by omega)
  rw [← t]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
  omega

def translate (r : Seg) (s : Int) : Seg := ⟨r.a-s,r.b-s⟩
theorem mixed (x y : Seg) (s t : Int) (hs : s%2 = 0) (ht : t%2 = 0)
    (hx : x.a ≤ x.b) (hy : y.a ≤ y.b)
    (sep : s = t ∨ (x.b+1 < y.a ∧ x.b-s+1 < y.a-t) ∨
      (y.b+1 < x.a ∧ y.b-t+1 < x.a-s) ∨
      (x.a ≤ y.b ∧ y.a ≤ x.b ∧ x.a-s ≤ y.b-t ∧ y.a-t ≤ x.b-s)) :
    owns (translate x s) (translate y t) = owns x y ∧
    near (translate x s) (translate y t) = near x y ∧
    overlap (translate x s) (translate y t) = overlap x y := by
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [owns,overlap,near,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  all_goals simp only [translate]
  all_goals omega
theorem boundary_bounds (r : Seg) (j k : Int) (hr : r.live) :
    r.a ≤ boundary r j k ∧ boundary r j k ≤ r.b+1 := by
  let p := fun a => 2*q a > wall2 k - 2*q j || (2*q a == wall2 k - 2*q j && k%2 != 0)
  have m : ∀ a b : Int, a ≤ b → p a → p b := by
    intro a b h e
    by_cases t : a = b
    · exact t ▸ e
    have := strict (show a < b by omega)
    simp only [p,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at *
    omega
  have h := lower_spec p m r.a (r.b+1) (by unfold Seg.live at hr; omega)
  exact ⟨h.1,h.2.1⟩

theorem boundary_anti (r : Seg) (k : Int) (hr : r.live) : Anti (fun j => boundary r j k) := by
  intro i j ij
  change boundary r j k ≤ boundary r i k
  by_cases e : i = j
  · subst j; exact Int.le_refl _
  have lt := strict (show i < j by omega)
  have a := boundary_bounds r i k hr
  have b := boundary_bounds r j k hr
  by_cases h : boundary r i k ≤ r.b
  · have x := (boundary_spec r k hr i _ a.1 h).mpr (Int.le_refl _)
    apply (boundary_spec r k hr j _ a.1 h).mp
    omega
  · omega

-- Both first-true and last-false cuts use the same two neighbours.
theorem endpoint_shift (r : Seg) (hr : r.live) (k u : Int) (hu : u = 0 ∨ u = 1)
    (l p a b s : Int) (al : boundary r l k - u = a) (bh : boundary r (l+2*p) k - u = b)
    (hs : a-b = 2*s) (pp : 0 < p) (ps : 0 ≤ s)
    (y : bin l = bin (l+2*p))
    (guarded : s ≠ 0 → r.a < b ∧ a < r.b ∧ bin (b-1) = bin (a+1) ∧
      s*(q b-q (b-1)) = p*(q (l+1)-q l)) :
    ∀ j, l ≤ j → j ≤ l+p → boundary r (j+p) k - u = boundary r j k - u - s := by
  let E := fun j => boundary r j k - u
  have m : Anti E := by
    intro i j t; unfold E; have h : boundary r j k ≤ boundary r i k := boundary_anti r k hr i j t; omega
  intro j t v
  change E (j+p) = E j - s
  change E l = a at al
  change E (l+2*p) = b at bh
  by_cases zero : s = 0
  · have e : E l = E (l+2*p) := by omega
    rw [stationary m e (j:=j+p) (by omega) (by omega),stationary m e t (by omega),zero,Int.sub_zero]
  obtain ⟨lb,ub,x,eq⟩ := guarded zero
  have reduce (a b : Int) : a+b-a = b := by omega
  rw [affine (j:=b) x (by omega) (by omega), affine (j:=l+1) y (by omega) (by omega),
      show b-(b-1) = 1 by omega,show l+1-l = 1 by omega,Int.one_mul,Int.one_mul,
      reduce,reduce] at eq
  have move (z : Int) (lo : l ≤ z) (hi : z ≤ l+p) (minE : b+s ≤ E z) (maxE : E z ≤ a) :
      E (z+p) = E z-s := by
    have same (i : Int) (c : E z+u-1 ≤ i) (d : i ≤ E z+u) :
        boundary r (z+p) k ≤ i-s ↔ boundary r z k ≤ i := by
      rw [← boundary_spec r k hr _ _ (by omega) (by omega),
          ← boundary_spec r k hr z i (by omega) (by omega),
          cancel x y eq ps pp (by omega) (by omega) lo hi]
    have := same (E z+u) (by omega) (by omega)
    have := same (E z+u-1) (by omega) (by omega)
    unfold E at *
    omega
  have := move l (by omega) (by omega) (by omega) (by omega)
  have := m l j t
  have := m j (l+p) v
  exact move j t v (by omega) (by omega)

theorem shift_parity {a b s : Int} (div : (a-b)%4 = 0) (half : s = (a-b)/2) :
    s%2 = 0 ∧ a-b = 2*s := by omega

theorem graph_iso {d : Nat} (x y : Box d) (u v : Fin d → Int)
    (inv : ∀ i, owns (translate (x i) (u i)) (translate (y i) (v i)) = owns (x i) (y i) ∧
      owns (translate (y i) (v i)) (translate (x i) (u i)) = owns (y i) (x i) ∧
      near (translate (x i) (u i)) (translate (y i) (v i)) = near (x i) (y i) ∧
      overlap (translate (x i) (u i)) (translate (y i) (v i)) = overlap (x i) (y i))
    (hx : ∀ i, (x i).live) (hy : ∀ i, (y i).live) :
    let X := fun i => translate (x i) (u i)
    let Y := fun i => translate (y i) (v i)
    ((meets X Y ∨ meets Y X) ↔ (meets x y ∨ meets y x)) ∧ (face X Y ↔ face x y) := by
  intro X Y
  have a (i) : (X i).live := by have := hx i; unfold Seg.live at *; simp [X,translate,this]
  have b (i) : (Y i).live := by have := hy i; unfold Seg.live at *; simp [Y,translate,this]
  rw [contact X Y a b,contact x y hx hy,face_iff X Y a b,face_iff x y hx hy]
  simp only [X,Y,fun i => (inv i).1,fun i => (inv i).2.1,fun i => (inv i).2.2.1,
    fun i => (inv i).2.2.2,iff_self, and_self]
abbrev EndpointOK (r : Seg) (l p a b : Int) :=
  let t := (a-b)/2
  0 ≤ t ∧ t%2 = 0 ∧ a-b = 2*t ∧ (t ≠ 0 → r.a < b ∧ a < r.b ∧ bin (b-1) = bin (a+1) ∧
    t*(q b-q (b-1)) = p*(q (l+1)-q l))
abbrev Safe (x z y t : Seg) :=
  z.a > x.b ∨ t.a > y.b ∨ (x.a-z.a)/2 = (y.b-t.b)/2 ∨ x.a ≤ t.b ∨ z.a ≥ y.b+2
abbrev AxisTest (r : Seg) (l h : Int) (m : Nat) (a b : Nat → Seg) :=
  r.a ≤ r.b ∧ ∀ w, w < m →
    EndpointOK r l ((h-l)/2) (a w).a (b w).a ∧
    EndpointOK r l ((h-l)/2) (a w).b (b w).b ∧
    ((a w).a-(b w).a = (a w).b-(b w).b ∨ (a w).a ≤ (b w).b ∨ (b w).a > (a w).b) ∧
    ∀ v, v < m → Safe (a w) (b w) (a v) (b v)
abbrev AxisOK (s : Stmt) (o : Bool) (l h : Int) (d : Nat) :=
  AxisTest (s.axes[d]!.span o) l h s.words.size (fun w => cut s o d w l) (fun w => cut s o d w h)
abbrev CopyOK (s : Stmt) (o : Bool) (l h : Int) :=
  0 < (h-l)/2 ∧ (h-l)%4 = 0 ∧ bin l = bin h ∧
  (∀ i, i < s.pins.size → s.pins[i]![0]! < l ∨ h < s.pins[i]![0]!) ∧
  ∀ d, d < s.axes.size → d ≠ 0 → AxisOK s o l h d
set_option synthInstance.maxSize 4096
@[noinline] def decideAxis (r : Seg) (l h : Int) (m : Nat) (a b : Nat → Seg) :
    Decidable (AxisTest r l h m a b) := by
  unfold AxisTest EndpointOK Safe; dsimp only; infer_instance

def cachedCuts (n : Nat) (f : Nat → Seg) (t : Array Seg) (i : Nat) :=
  if i < n then t[i]! else f i
theorem cachedCuts_eq (n : Nat) (f : Nat → Seg) :
    cachedCuts n f ((Array.range n).map f) = f := by
  funext i
  unfold cachedCuts
  split
  · rename_i hi
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  · rfl
instance axisDec (s : Stmt) (o : Bool) (l h : Int) (d : Nat) : Decidable (AxisOK s o l h d) := by
  let n := s.words.size
  let a := fun w => cut s o d w l
  let b := fun w => cut s o d w h
  let x := (Array.range n).map a
  let y := (Array.range n).map b
  have z := decideAxis (s.axes[d]!.span o) l h n (cachedCuts n a x) (cachedCuts n b y)
  dsimp only [x,y] at z
  rw [cachedCuts_eq,cachedCuts_eq] at z
  exact z
instance copyDec (s : Stmt) (o : Bool) (l h : Int) : Decidable (CopyOK s o l h) := by
  unfold CopyOK; infer_instance

structure Motion (x z u v : Seg) : Prop where
  low : v.a = u.a - (x.a-z.a)/2
  high : v.b = u.b - (x.b-z.b)/2
  evenA : ((x.a-z.a)/2)%2 = 0
  evenB : ((x.b-z.b)/2)%2 = 0
  bounds : z.a ≤ v.a ∧ v.a ≤ u.a ∧ u.a ≤ x.a ∧ z.b ≤ v.b ∧ v.b ≤ u.b ∧ u.b ≤ x.b
  life : v.live ↔ u.live

variable {s : Stmt} {o : Bool} {l h j k : Int} {w v d : Nat}
theorem cut_translation (a : AxisOK s o l h d) (cp : CopyOK s o l h) (hw : w < s.words.size)
    (u : l ≤ j) (v : j ≤ l+(h-l)/2) :
    Motion (cut s o d w l) (cut s o d w h) (cut s o d w j) (cut s o d w (j+(h-l)/2)) := by
  obtain ⟨live,words⟩ := a
  obtain ⟨lo,hi,life,_⟩ := words w hw
  obtain ⟨pp,even,binEq,_⟩ := cp
  have endEq : l+2*((h-l)/2) = h := by omega
  have y : bin l = bin (l+2*((h-l)/2)) := by rw [endEq,binEq]
  let r := s.axes[d]!.span o
  let t := s.words[w]![d-1]!
  have low := endpoint_shift r live (t.a-1) 0 (.inl rfl) l ((h-l)/2)
    (cut s o d w l).a (cut s o d w h).a _
    (by rw [Int.sub_zero];rfl) (by rw [endEq,Int.sub_zero];rfl) lo.2.2.1 pp lo.1 y lo.2.2.2 j u v
  have high := endpoint_shift r live t.b 1 (.inr rfl) l ((h-l)/2)
    (cut s o d w l).b (cut s o d w h).b _
    rfl (by rw [endEq];rfl) hi.2.2.1 pp hi.1 y hi.2.2.2 j u v
  simp only [Int.sub_zero] at low
  have anti (i k : Int) (ik : i ≤ k) : (cut s o d w k).a ≤ (cut s o d w i).a ∧
      (cut s o d w k).b ≤ (cut s o d w i).b :=
    ⟨boundary_anti r (t.a-1) live i k ik,Int.sub_le_sub_right (boundary_anti r t.b live i k ik) 1⟩
  have A := anti l j u
  have B := anti j (j+(h-l)/2) (by omega)
  have C := anti (j+(h-l)/2) h (by omega)
  refine ⟨low,high,lo.2.1,hi.2.1,⟨C.1,B.1,A.1,C.2,B.2,A.2⟩,?_⟩
  change (cut s o d w (j+(h-l)/2)).a = (cut s o d w j).a - _ at low
  change (cut s o d w (j+(h-l)/2)).b = (cut s o d w j).b - _ at high
  unfold Seg.live
  dsimp only at life
  rcases life with eq|eq|eq
  · rw [low,high,eq]; exact (show ∀ a b c : Int, a-c ≤ b-c ↔ a ≤ b from by intros; omega) _ _ _
  · omega
  · omega

def Directed (x y X Y : Seg) :=
  (X.a ≤ Y.b ↔ x.a ≤ y.b) ∧ (X.a ≤ Y.b+1 ↔ x.a ≤ y.b+1) ∧
  (X.a = Y.b+1 ↔ x.a = y.b+1) ∧ X.a%2 = x.a%2 ∧ Y.b%2 = y.b%2
theorem directed_motion {a b c e x y X Y : Seg}
    (m : Motion a b x X) (n : Motion c e y Y) (f : Safe a b c e)
    (hx : x.live) (hy : y.live) : Directed x y X Y := by
  have := m.low; have := n.high; have := m.evenA; have := n.evenB
  have := m.bounds; have := n.bounds
  unfold Safe at f
  unfold Seg.live at hx hy
  unfold Directed
  rcases f with f|f|f|f|f <;> omega
end RN


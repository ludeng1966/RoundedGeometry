import RN32Proof.RankCover
import RN32Proof.MarginPaths
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {s : Stmt}
variable {S : VecD K d → Prop} {p v : VecD K d} {e r : K}
attribute [local instance] Semiring.natCast Ring.intCast
section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
theorem addMargin (a b : Int) : dyadicD (K:=K) (a+b) = dyadicD a + dyadicD b := by
  unfold dyadicD; rw [Ring.intCast_add]; grind
theorem subMargin (a b : Int) : dyadicD (K:=K) (a-b) = dyadicD a - dyadicD b := by
  unfold dyadicD; rw [Ring.intCast_sub,subMulD]
theorem zeroMargin : dyadicD (K:=K) 0 = 0 := by
  unfold dyadicD; grind
end
def liftMargin (x : TickVector s) : VecD K (Dim s) := fun i => dyadicD (x i)
theorem coverOKMargin (good : GoodD s) {a b u : TickVector s} (ok : coverMargin s a b)
    (bounds : ∀ i, a i ≤ u i ∧ u i ≤ b i) : GuardD s good.dim u := by
  rw [cover_eq_enum] at ok
  unfold enumCoverMargin at ok
  rw [dite_eq_left good.dim] at ok
  have h := enumOKMargin ok bounds (by simp)
  obtain ⟨w,m,t⟩ := List.any_eq_true.mp h
  exact ⟨w,List.mem_range.mp m,of_decide_eq_true t⟩

def checkBoxMargin (s : Stmt) (n : Int) (x y : TickVector s) :=
  let a := fun i => key (min (x i) (y i) - n + (if x i < y i then 1 else 0))
  let b := fun i => key (max (x i) (y i) + n - (if y i < x i then 1 else 0))
  decide (∀ i : Fin (Dim s),
    s.axes[i.val]!.lo ≤ min (x i) (y i) - n ∧ max (x i) (y i) + n ≤ s.axes[i.val]!.hi ∧
    wall (a i-1) ≤ min (x i) (y i) - n ∧ max (x i) (y i) + n ≤ wall (b i) ∧
    (y i - n = wall (a i-1) → a i % 2 = 0) ∧ (y i + n = wall (b i) → b i % 2 = 0)) &&
    coverMargin s a b
theorem boundsMargin {a b l h x y n : Int} {t w : K}
    (ok : l ≤ min x y - n ∧ max x y + n ≤ h ∧
    wall (a-1) ≤ min x y - n ∧ max x y + n ≤ wall b ∧
    (y-n = wall (a-1) → a%2 = 0) ∧ (y+n = wall b → b%2 = 0))
    (ht : 0 < t) (hu : t ≤ 1)
    (hw : let z := dyadicD x + t*(dyadicD y - dyadicD x)
          z - dyadicD n ≤ w ∧ w ≤ z + dyadicD n) :
    (dyadicD l ≤ w ∧ w ≤ dyadicD h) ∧ InAxis (wallAxisD dyadicD) ⟨a,b⟩ w := by
  have step (u v : Int) (lo : u ≤ min x y - n) (hi : max x y + n ≤ v) :=
    axis_mixD (K:=K) (t:=t) (x:=dyadicD x) (y:=dyadicD y)
      (a:=dyadicD (u+n)) (b:=dyadicD (v-n))
      ⟨(emb_leD dyadic_orderD _ _).mpr (by omega),(emb_leD dyadic_orderD _ _).mpr (by omega)⟩
      ⟨(emb_leD dyadic_orderD _ _).mpr (by omega),(emb_leD dyadic_orderD _ _).mpr (by omega)⟩ ht hu
  have c := step l h ok.1 ok.2.1
  have m := step _ _ ok.2.2.1 ok.2.2.2.1
  simp only [addMargin,subMargin] at c m
  dsimp at hw
  simp only [InAxis,wallAxisD,mesh_predD,mesh_wallD]
  refine ⟨by grind,by grind,by grind,?_,?_⟩
  · intro eq
    apply ok.2.2.2.2.1
    apply (emb_eqD (dyadic_orderD (K:=K)) _ _).mp
    rw [subMargin]; grind
  · intro eq
    apply ok.2.2.2.2.2
    apply (emb_eqD (dyadic_orderD (K:=K)) _ _).mp
    rw [addMargin]; grind
abbrev PathMargin (s : Stmt) (n : K) (x y : TickVector s) :=
  ErodedPathD (PhysicalD s dyadicD) (liftMargin x) (liftMargin y) n
theorem boxOKMargin (good : GoodD s) {n : Int} {x y : TickVector s} (ok : checkBoxMargin s n x y)
    {t : K} (ht : 0 < t) (hu : t ≤ 1) :
    SafeMargin (PhysicalD s dyadicD) (dyadicD n) (affineD (liftMargin x) (liftMargin y) t) := by
  intro w hw
  unfold checkBoxMargin at ok
  obtain ⟨c,m⟩ := Bool.and_eq_true_iff.mp ok
  have u (i) := boundsMargin (of_decide_eq_true c i) ht hu (hw i)
  have clip : ClipD s dyadicD false w := fun i => (u i).1
  obtain ⟨r,hr⟩ := clip_rankD dyadic_orderD good clip
  apply (physical_rankD dyadic_orderD good clip hr).mpr
  apply coverOKMargin good m
  intro i
  have h := (rank_boxD (axis_orderD dyadic_orderD) (hr i) _).mp (u i).2
  simpa only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] using h
def dirMargin (s : Stmt) (n : Int) (x y : TickVector s) := checkBoxMargin s n x y && checkBoxMargin s n x x
theorem dirOKMargin (good : GoodD s) {n : Int} {x y : TickVector s} (ok : dirMargin s n x y) :
    PathMargin s (dyadicD (K:=K) n) x y := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  apply PolyD.leg
  intro t ht hu
  by_cases h : 0 < t
  · exact boxOKMargin good a h hu
  rw [show affineD (liftMargin x) (liftMargin y) t = affineD (liftMargin x) (liftMargin x) 1 by
    funext i; unfold affineD; grind]
  exact boxOKMargin good b (by grind) (by grind)
def walkMargin (s : Stmt) (n : Int) (x : TickVector s) : List (TickVector s) → Bool
  | [] => dirMargin s n x (pinMargin s 1) || dirMargin s n (pinMargin s 1) x
  | y::ys => (dirMargin s n x y || dirMargin s n y x) && walkMargin s n y ys
theorem walkOKMargin (good : GoodD s) {n : Int} {x : TickVector s} {l : List (TickVector s)}
    (ok : walkMargin s n x l) : PathMargin s (dyadicD (K:=K) n) x (pinMargin s 1) := by
  have step (u v : TickVector s) (h : dirMargin s n u v || dirMargin s n v u) :
      PathMargin s (dyadicD (K:=K) n) u v := by
    rcases Bool.or_eq_true_iff.mp h with a|b
    · exact dirOKMargin good a
    · exact PolyD.rev (dirOKMargin good b)
  induction l generalizing x with
  | nil => exact step _ _ ok
  | cons y ys ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact PolyD.join (step _ _ a) (ih b)

theorem crossingMargin (complete : CompleteD K) (h : PolyD S p v) (i j : Fin d) (a b : K)
    (sep : (p i - p j < a-b ∧ a-b < v i - v j) ∨
           (v i - v j < a-b ∧ a-b < p i - p j)) :
    ∃ z, S z ∧ z i - z j = a-b := by
  classical
  apply Classical.byContradiction
  intro bad
  let f := fun z : VecD K d => if z i - z j < a-b then 0 else 1
  have eq := path_componentD complete h f (by
    intro z hz
    have ne : z i - z j ≠ a-b := fun e => bad ⟨z,hz,e⟩
    refine ⟨fun w => f w = f z,?_,fun _ u _ => u⟩
    by_cases c : z i - z j < a-b
    · refine ⟨(a-b-(z i-z j))/2,by grind,fun w hw => ?_⟩
      have := hw i; have := hw j; unfold f; grind
    · refine ⟨(z i-z j-(a-b))/2,by grind,fun w hw => ?_⟩
      have := hw i; have := hw j; unfold f; grind)
  unfold f at eq; grind
theorem belowMargin {x : K} {u k : Int} (h : AtRankD (wallAxisD dyadicD) u x)
    (l : x ≤ dyadicD (wall k)) (tie : x = dyadicD (wall k) → k%2 = 0) : u ≤ k := by
  by_cases a : u ≤ k
  · exact a
  have b := h.1
  have t := h.2.2.1
  simp only [wallAxisD,mesh_predD] at b t
  have eq : u-1 = k := by
    by_cases e : u-1 = k
    · exact e
    have m := (axis_orderD (dyadic_orderD (K:=K))) (2*k+1) (2*u-1) (by omega)
    simp only [wallAxisD,mesh_wallD,mesh_predD] at m
    grind
  rw [eq] at b t
  have := tie (by grind)
  have := t (by grind)
  omega
theorem aboveMargin {x : K} {u k : Int} (h : AtRankD (wallAxisD dyadicD) u x)
    (l : dyadicD (wall (k-1)) < x) : k ≤ u := by
  by_cases a : k ≤ u
  · exact a
  have b := h.2.1
  have m := (emb_leD (axis_orderD (dyadic_orderD (K:=K))) (2*u+1) (2*k-1)).mpr (by omega)
  simp only [wallAxisD,mesh_wallD,mesh_predD] at m b
  grind
def cutMargin (s : Stmt) (n : Int) (strict : Bool) (i j : Fin (Dim s)) (a b l m u v : Int) :=
  let p := pinMargin s 0
  let t := pinMargin s 1
  decide (i.val = 0 ∧ j.val ≠ 0 ∧
    ((p i-p j < a-b ∧ a-b < t i-t j) ∨ (t i-t j < a-b ∧ a-b < p i-p j)) ∧
    a-n ≤ wall l ∧ b-n ≤ wall m ∧
    (strict = false → (a-n = wall l → l%2 = 0) ∧ (b-n = wall m → m%2 = 0)) ∧
    wall (u-1) ≤ a+n ∧ wall (v-1) ≤ b+n) &&
  (List.range s.words.size).all fun w =>
    let g := s.words[w]![j.val-1]!
    decide (sumMargin m l < g.a ∧ g.b < sumMargin v u)
def thresholdMargin (o : Bool) (x y : K) := x ≤ y ∧ (o = true → x < y)
theorem cutOKMargin (complete : CompleteD K) {n a b l m u w : Int} {o : Bool} {i j : Fin (Dim s)}
    (ok : cutMargin s n o i j a b l m u w) (th : thresholdMargin o (dyadicD n) r) (pos : 0 ≤ r) :
    ¬ PathMargin s r (pinMargin s 0) (pinMargin s 1) := by
  obtain ⟨c,g⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,hj,sep,lo,lp,tie,up,uq⟩ := _root_.of_decide_eq_true c
  intro path
  obtain ⟨z,hz,eq⟩ := crossingMargin complete path i j (dyadicD a) (dyadicD b) (by
    simp only [liftMargin,← subMargin,emb_ltD dyadic_orderD]
    exact sep)
  have low := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr lo
  have low' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr lp
  have high := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr up
  have high' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr uq
  rw [subMargin] at low low'
  rw [addMargin] at high high'
  obtain ⟨le,lt⟩ := th
  have reject (y : VecD K (Dim s)) (hy : ClosedBallD z r y)
      (bad : ∀ x, RankedD dyadicD y x → (x i ≤ l ∧ x j ≤ m) ∨ (u ≤ x i ∧ w ≤ x j)) : False := by
    obtain ⟨_,hd,x,rx,k,hk,h⟩ := hz y hy
    have mem := h j hj
    rw [show (⟨0,hd⟩ : Fin (Dim s)) = i by exact Fin.ext hi.symm] at mem
    have out := _root_.of_decide_eq_true (List.all_eq_true.mp g k (List.mem_range.mpr hk))
    simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at mem
    change _ ≤ sumMargin (x j) (x i) ∧ sumMargin (x j) (x i) ≤ _ at mem
    rcases bad x rx with t|t
    · have := monoMargin t.2 t.1; omega
    · have := monoMargin t.2 t.1; omega
  by_cases side : z i ≤ dyadicD a
  · apply reject (fun k => z k-r) (fun k => by dsimp;grind)
    intro x rx
    left
    constructor
    · apply belowMargin (rx i) (by dsimp;grind)
      intro e
      apply (tie (by dsimp at e;grind)).1
      apply (emb_eqD (dyadic_orderD (K:=K)) _ _).mp
      rw [subMargin];dsimp at e;grind
    · apply belowMargin (rx j) (by dsimp;grind)
      intro e
      apply (tie (by dsimp at e;grind)).2
      apply (emb_eqD (dyadic_orderD (K:=K)) _ _).mp
      rw [subMargin];dsimp at e;grind
  · apply reject (fun k => z k+r) (fun k => by dsimp;grind)
    intro x rx
    exact .inr ⟨aboveMargin (rx i) (by dsimp;grind),aboveMargin (rx j) (by dsimp;grind)⟩

def hitMargin (p n k : Int) (o : Bool) :=
  decide (wall (k-1) < wall k ∧
    (wall (k-1) < p+n ∨ (wall (k-1) = p+n ∧ (o = true ∨ k%2 = 0))) ∧
    (p-n < wall k ∨ (p-n = wall k ∧ (o = true ∨ k%2 = 0))))
theorem hitOKMargin {x n k : Int} {o : Bool} (h : hitMargin x n k o)
    (th : thresholdMargin o (dyadicD n) r) (pos : 0 ≤ r) :
    ∃ y, (dyadicD x-r ≤ y ∧ y ≤ dyadicD x+r) ∧ AtRankD (wallAxisD dyadicD) k y := by
  obtain ⟨a,b,c⟩ := _root_.of_decide_eq_true h
  have A := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr a
  have B : dyadicD (wall (k-1)) < dyadicD x+r ∨
      (dyadicD (wall (k-1)) = dyadicD x+r ∧ k%2 = 0) := by
    have := (emb_leD (dyadic_orderD (K:=K)) (wall (k-1)) (x+n)).mpr (by omega)
    have t : dyadicD (K:=K) (wall (k-1)) = dyadicD (x+n) → o = true ∨ k%2 = 0 :=
      fun e => by have := (emb_eqD dyadic_orderD _ _).mp e; grind
    rw [addMargin] at this t
    unfold thresholdMargin at th; grind
  have C : dyadicD x-r < dyadicD (wall k) ∨ (dyadicD x-r = dyadicD (wall k) ∧ k%2 = 0) := by
    have := (emb_leD (dyadic_orderD (K:=K)) (x-n) (wall k)).mpr (by omega)
    have t : dyadicD (K:=K) (x-n) = dyadicD (wall k) → o = true ∨ k%2 = 0 :=
      fun e => by have := (emb_eqD dyadic_orderD _ _).mp e; grind
    rw [subMargin] at this t
    unfold thresholdMargin at th; grind
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD]
  let mid : K := (dyadicD (wall (k-1))+dyadicD (wall k))/2
  by_cases l : mid < dyadicD x-r
  · exact ⟨dyadicD x-r,by unfold mid at l; grind⟩
  by_cases u : dyadicD x+r < mid
  · exact ⟨dyadicD x+r,by unfold mid at u; grind⟩
  exact ⟨mid,by unfold mid at *; grind⟩
def missMargin (s : Stmt) (n : Int) (o : Bool) (x k : TickVector s) :=
  if hd : 0 < s.axes.size then
    decide (∀ i, hitMargin (x i) n (k i) o = true) && !guardMargin s ⟨0,hd⟩ k
  else false
theorem missOKMargin (good : GoodD s) {n : Int} {o : Bool} {x k : TickVector s}
    (ok : missMargin s n o x k) (th : thresholdMargin o (dyadicD n) r) (pos : 0 ≤ r) :
    ¬ SafeMargin (PhysicalD s dyadicD) r (liftMargin x) := by
  unfold missMargin at ok
  rw [dite_eq_left good.dim] at ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have t (i) := hitOKMargin (of_decide_eq_true a i) th pos
  let y := fun i => Classical.choose (t i)
  have h (i) := Classical.choose_spec (t i)
  intro safe
  have phy := safe y (fun i => (h i).1)
  obtain ⟨w,hw,m⟩ := (physical_rankD dyadic_orderD good phy.1 (show RankedD dyadicD y k from
    fun i => (h i).2)).mp phy
  have yes : guardMargin s ⟨0,good.dim⟩ k := List.any_eq_true.mpr
    ⟨w,List.mem_range.mpr hw,decide_eq_true m⟩
  simp [yes] at b
def edgeMargin (s : Stmt) (n : Int) (o : Bool) (i : Fin (Dim s)) :=
  decide (s.axes[i.val]!.hi < pinMargin s 0 i+n ∨
    (s.axes[i.val]!.hi = pinMargin s 0 i+n ∧ o = true))
theorem edgeOKMargin {n : Int} {o : Bool} {i : Fin (Dim s)} (ok : edgeMargin s n o i)
    (th : thresholdMargin o (dyadicD n) r) (pos : 0 ≤ r) :
    ¬ SafeMargin (PhysicalD s dyadicD) r (liftMargin (pinMargin s 0)) := by
  intro h
  have c := (clip_weakD ((h (fun j => dyadicD (pinMargin s 0 j)+r)
    (fun j => by unfold liftMargin; grind)).1 i)).2
  have m := _root_.of_decide_eq_true ok
  rcases m with l|⟨l,e⟩
  · have := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr l
    rw [addMargin] at this; have := th.1; grind
  · rw [l,addMargin] at c; have := th.2 e;grind

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
def pitchMargin (t : Seg) (D : Int) :=
  bin (t.a-1) = bin (t.b+1) ∧ stride (expn (t.a-1).natAbs) = D ∧ D ∣ q (t.a-1)
instance decPitchMargin (t : Seg) (D : Int) : Decidable (pitchMargin t D) := by unfold pitchMargin; infer_instance
theorem latticeMargin {t : Seg} {D j : Int} (h : pitchMargin t D) (m : t.has j) :
    (D ∣ q j) ∧ wall (j-1) = (2*q j-D)*(scale/2) ∧ wall j = (2*q j+D)*(scale/2) := by
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨a,b,⟨k,c⟩⟩ := h
  have f (i) (l : t.a-1 ≤ i) (u : i ≤ t.b+1) : q i = D*k+(i-(t.a-1))*D := by
    rw [affine a l u,b,c]
  refine ⟨⟨k+(j-(t.a-1)),by rw [f j (by omega) (by omega)];grind⟩,?_,?_⟩
  · unfold wall wall2
    rw [show j-1+1 = j by omega,f (j-1) (by omega) (by omega),f j (by omega) (by omega)]
    congr 1;grind
  · unfold wall wall2
    rw [f j (by omega) (by omega),f (j+1) (by omega) (by omega)]
    congr 1;grind
def stripMargin (o : Bool) (g : Seg) (D l h n a b : Int) :=
  g.a ≤ plus (D*l) ∧ plus (D*h) ≤ g.b ∧
  (D*l*scale < min a b - n - n ∨ (o = true ∧ D*l*scale = min a b - n - n)) ∧
  (max a b + n + n < D*h*scale ∨ (o = true ∧ max a b + n + n = D*h*scale))
instance decStripMargin (o : Bool) (g : Seg) (D l h n a b : Int) : Decidable (stripMargin o g D l h n a b) := by
  unfold stripMargin; infer_instance
theorem stripOKMargin {o : Bool} {g : Seg} {D l h n a b i j : Int} {u v : Seg} {x y : K}
    (ok : stripMargin o g D l h n a b) (pos : 0 < D)
    (p1 : pitchMargin u D) (p2 : pitchMargin v D) (m1 : u.has i) (m2 : v.has j)
    (r1 : AtRankD (wallAxisD dyadicD) i x) (r2 : AtRankD (wallAxisD dyadicD) j y)
    (lo : thresholdMargin o (dyadicD (min a b - n - n)) (x+y)) (hi : thresholdMargin o (x+y) (dyadicD (max a b + n + n))) :
    g.has (sumMargin i j) := by
  obtain ⟨⟨k,e1⟩,b1,c1⟩ := latticeMargin p1 m1
  obtain ⟨⟨t,e2⟩,b2,c2⟩ := latticeMargin p2 m2
  obtain ⟨ga,gb,gl,gh⟩ := ok
  have upper := show x ≤ dyadicD (wall i) by simpa only [wallAxisD,mesh_wallD] using r1.2.1
  have upper' := show y ≤ dyadicD (wall j) by simpa only [wallAxisD,mesh_wallD] using r2.2.1
  have lower := show dyadicD (wall (i-1)) ≤ x by simpa only [wallAxisD,mesh_predD] using r1.1
  have lower' := show dyadicD (wall (j-1)) ≤ y by simpa only [wallAxisD,mesh_predD] using r2.1
  have A : D*l*scale < wall i + wall j := by
    apply (emb_ltD (dyadic_orderD (K:=K)) _ _).mp
    unfold thresholdMargin at lo
    rw [addMargin]
    rcases gl with lt|⟨eq,E⟩
    · have := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr lt; grind
    · have := lo.2 eq; grind
  have B : wall (i-1)+wall (j-1) < D*h*scale := by
    apply (emb_ltD (dyadic_orderD (K:=K)) _ _).mp
    unfold thresholdMargin at hi
    rw [addMargin]
    rcases gh with lt|⟨eq,E⟩
    · have := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr lt; grind
    · have := hi.2 eq; grind
  have mul (a b : Int) : (2*a+b)*(scale/2) = a*scale + b*(scale/2) := by
    rw [Int.add_mul,Int.mul_comm 2,Int.mul_assoc,show 2*(scale/2) = scale by decide]
  have half : D*(scale/2)+D*(scale/2) = D*scale := by
    rw [← Int.mul_add,show scale/2+scale/2 = scale by decide]
  rw [c1,c2,mul,mul] at A
  rw [b1,b2,Int.sub_eq_add_neg,Int.sub_eq_add_neg,mul,mul,Int.neg_mul] at B
  have sc : 0 < scale := by decide
  have low : l ≤ k+t := by
    by_cases z : l ≤ k+t
    · exact z
    have H := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left
      (show k+t+1 ≤ l by omega) (Int.le_of_lt pos)) (Int.le_of_lt sc)
    rw [Int.mul_add,Int.mul_add,Int.mul_one,Int.add_mul,Int.add_mul,← e1,← e2] at H
    omega
  have high : k+t ≤ h := by
    by_cases z : k+t ≤ h
    · exact z
    have H := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left
      (show h+1 ≤ k+t by omega) (Int.le_of_lt pos)) (Int.le_of_lt sc)
    rw [Int.mul_add,Int.mul_add,Int.mul_one,Int.add_mul,Int.add_mul,← e1,← e2] at H
    omega
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq,sumMargin,e1,e2,← Int.mul_add]
  exact ⟨Int.le_trans ga (plus_mono (Int.mul_le_mul_of_nonneg_left low (by omega))),
    Int.le_trans (plus_mono (Int.mul_le_mul_of_nonneg_left high (by omega))) gb⟩

def longMargin (o : Bool) (s : Stmt) (n D : Int) (x y l h : TickVector s) :=
  if hd : 0 < s.axes.size then
    let z : Fin (Dim s) := ⟨0,hd⟩
    decide (0 < D ∧ 0 < s.words.size ∧ ∀ i : Fin (Dim s),
      pitchMargin s.axes[i.val]!.full D ∧
      s.axes[i.val]!.lo ≤ min (x i) (y i)-n ∧ max (x i) (y i)+n ≤ s.axes[i.val]!.hi ∧
      (i.val ≠ 0 → stripMargin o s.words[0]![i.val-1]! D (l i) (h i) n (x i+x z) (y i+y z)))
  else false
theorem longOKMargin (good : GoodD s) {n D : Int} {x y l h : TickVector s} {o : Bool} (ok : longMargin o s n D x y l h) (bound : thresholdMargin o r (dyadicD n)) :
    PathMargin s r x y := by
  obtain ⟨le,lt⟩ := bound
  unfold longMargin at ok
  rw [dite_eq_left good.dim] at ok
  obtain ⟨pos,hw,g⟩ := _root_.of_decide_eq_true ok
  apply PolyD.leg
  intro t ht hu w bw
  have c (i) := bw i
  simp only [affineD,liftMargin] at c
  have clip : ClipD s dyadicD false w := by
    intro i
    have lo := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (g i).2.1
    have hi := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (g i).2.2.1
    rw [subMargin] at lo
    rw [addMargin] at hi
    have b := between_lineD (dyadicD (x i)) (dyadicD (y i)) t ht hu
    have := c i
    change dyadicD _ ≤ w i ∧ w i ≤ dyadicD _
    have m := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.min_le_left (x i) (y i))
    have m' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.min_le_right (x i) (y i))
    have M := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.le_max_left (x i) (y i))
    have M' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.le_max_right (x i) (y i))
    unfold BetweenD at b; grind
  obtain ⟨u,ru⟩ := clip_rankD dyadic_orderD good clip
  have mem := rank_clip_inD dyadic_orderD good clip ru
  refine ⟨clip,good.dim,u,ru,0,hw,?_⟩
  intro i hi
  let z : Fin (Dim s) := ⟨0,good.dim⟩
  have pair (a b : Int) (e : a = x i + x z) (f : b = y i + y z) :
      thresholdMargin o (dyadicD (min a b - n - n)) (w i+w z) ∧ thresholdMargin o (w i+w z) (dyadicD (max a b + n + n)) := by
    unfold thresholdMargin
    have B := between_lineD (dyadicD a) (dyadicD b) t ht hu
    have m := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.min_le_left a b)
    have m' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.min_le_right a b)
    have M := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.le_max_left a b)
    have M' := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (Int.le_max_right a b)
    have ca := c i; have cb := c z
    have ea : dyadicD (K:=K) a = dyadicD (x i)+dyadicD (x z) := by rw [e,addMargin]
    have eb : dyadicD (K:=K) b = dyadicD (y i)+dyadicD (y z) := by rw [f,addMargin]
    rw [subMargin,subMargin,addMargin,addMargin]
    unfold BetweenD at B
    rw [ea,eb,show dyadicD (y i)+dyadicD (y z)-(dyadicD (x i)+dyadicD (x z)) =
      (dyadicD (K:=K) (y i)-dyadicD (x i))+(dyadicD (y z)-dyadicD (x z)) by grind,
      Semiring.left_distrib] at B
    grind
  have P := pair _ _ rfl rfl
  exact stripOKMargin ((g i).2.2.2 hi) pos (g i).1 (g z).1 (mem i) (mem z) (ru i) (ru z) P.1 P.2

def unitMargin (a : Int) := a * 2^1042
def readMargin (t : String) : Option Int := do
  match t.splitOn "/" with
  | [a] => return (← a.toNat?) * (2^1074 : Int)
  | [a,b] =>
    let n := (← a.toNat?) * (2^1074 : Int)
    let d : Int := ← b.toNat?
    guard (0 < d && n%d == 0)
    return n/d
  | _ => none
def vecMargin (s : Stmt) (a : List Int) : TickVector s := fun i => unitMargin a[i.val]!
def verticesMargin (s : Stmt) (t : String) : Option (List (TickVector s)) :=
  (t.splitOn "|").mapM fun row => do
    let a ← (row.splitOn ",").mapM String.toInt?
    guard (a.length == Dim s)
    return vecMargin s a
def nodeMargin (s : Stmt) (n : Int) (u : TickVector s) : Prop :=
  (∀ i, let x := q (u i)*scale
        s.axes[i.val]!.lo ≤ x-n ∧ x+n ≤ s.axes[i.val]!.hi ∧
        wall (u i-1) < x-n ∧ x+n < wall (u i)) ∧
  ∃ hd : 0 < Dim s, 0 < s.words.size ∧ ∀ i : Fin (Dim s), i.val ≠ 0 →
    s.words[0]![i.val-1]!.has (sumMargin (u i) (u ⟨0,hd⟩))
def centerMargin (s : Stmt) (u : TickVector s) : TickVector s := fun i => q (u i)*scale
theorem nodeLegMargin (good : GoodD s) {n : Int} {u v : TickVector s}
    (a : nodeMargin s n u) (b : nodeMargin s n v) (le : ∀ i, u i ≤ v i) :
    PathMargin s (dyadicD (K:=K) n) (centerMargin s u) (centerMargin s v) := by
  apply PolyD.leg
  intro t ht hu w hw
  have bounds (i : Fin (Dim s)) :
      (dyadicD s.axes[i.val]!.lo ≤ w i ∧ w i ≤ dyadicD s.axes[i.val]!.hi) ∧
      dyadicD (wall (u i-1)) < w i ∧ w i < dyadicD (wall (v i)) := by
    have m := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr
      (Int.mul_le_mul_of_nonneg_right (q_monoD (le i)) (show 0 ≤ scale by decide))
    have f := between_lineD (dyadicD (q (u i)*scale)) (dyadicD (q (v i)*scale)) t ht hu
    have L := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (a.1 i).1
    have H := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (b.1 i).2.1
    have J := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr (a.1 i).2.2.1
    have T := (emb_ltD (dyadic_orderD (K:=K)) _ _).mpr (b.1 i).2.2.2
    rw [subMargin] at L J
    rw [addMargin] at H T
    have c := hw i
    unfold affineD liftMargin centerMargin at c
    unfold BetweenD at f; grind
  have clip : ClipD s dyadicD false w := fun i => (bounds i).1
  obtain ⟨r,hr⟩ := clip_rankD dyadic_orderD good clip
  have ran (i) : u i ≤ r i ∧ r i ≤ v i :=
    ⟨aboveMargin (hr i) (bounds i).2.1,belowMargin (hr i) (by have := (bounds i).2.2;grind)
      (by have := (bounds i).2.2;grind)⟩
  obtain ⟨hd,hw',ga⟩ := a.2
  obtain ⟨_,_,gb⟩ := b.2
  refine ⟨clip,hd,r,hr,0,hw',?_⟩
  intro i hi
  have lo := ga i hi
  have up := gb i hi
  let z : Fin (Dim s) := ⟨0,hd⟩
  change s.words[0]![i.val-1]!.has (sumMargin (r i) (r z))
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at lo up ⊢
  exact ⟨Int.le_trans lo.1 (monoMargin (ran i).1 (ran z).1),
    Int.le_trans (monoMargin (ran i).2 (ran z).2) up.2⟩
def stairMargin (s : Stmt) (n D : Int) (N : Nat) :=
  if hd : 0 < Dim s then
    let a := pinMargin s 0
    let b := pinMargin s 1
    let z : Fin (Dim s) := ⟨0,hd⟩
    decide (0 < s.words.size ∧ n < D*(scale/2) ∧ 0 < D ∧ 0 < N ∧
      ∀ i : Fin (Dim s), let j := key (a i)
                         let k := key (b i)
                         let t : Seg := ⟨min j k,max j k⟩
                         pitchMargin t D ∧ k = (if i.val = 0 then j-N else j+N) ∧
                         a i = q j*scale ∧ b i = q k*scale ∧
                         s.axes[i.val]!.lo ≤ min (a i) (b i)-n ∧ max (a i) (b i)+n ≤ s.axes[i.val]!.hi ∧
                         (i.val ≠ 0 → let g := s.words[0]![i.val-1]!
                                      g.a ≤ plus (q j+q (key (a z))-D) ∧ plus (q j+q (key (a z))) ≤ g.b))
  else false
theorem stairOKMargin (good : GoodD s) {n D : Int} {N : Nat} (ok : stairMargin s n D N) :
    PathMargin s (dyadicD (K:=K) n) (pinMargin s 0) (pinMargin s 1) := by
  unfold stairMargin at ok
  rw [dite_eq_left good.dim] at ok
  obtain ⟨hw,small,pos,count,g⟩ := _root_.of_decide_eq_true ok
  let a := pinMargin s 0
  let b := pinMargin s 1
  let z : Fin (Dim s) := ⟨0,good.dim⟩
  let R := fun (x y : Nat) (i : Fin (Dim s)) => if i.val = 0 then key (a i)-x else key (a i)+y
  have node (x y : Nat) (xy : y ≤ x) (yx : x ≤ y+1) (xn : x ≤ N) : nodeMargin s n (R x y) := by
    have range (i : Fin (Dim s)) :
        min (key (a i)) (key (b i)) ≤ R x y i ∧ R x y i ≤ max (key (a i)) (key (b i)) := by
      have c := (g i).2.1
      unfold R a b; split <;> split at c <;> grind
    have diff (i : Fin (Dim s)) :
        q (R x y i) = q (key (a i)) + (R x y i-key (a i))*D := by
      let l := min (key (a i)) (key (b i))
      have u := (g i).1.1
      have v := (g i).1.2.1
      have c := range i
      have f := affine (j:=R x y i) u (by dsimp [a,b] at c;dsimp;omega) (by dsimp [a,b] at c;dsimp;omega)
      have t := affine (j:=key (a i)) u (by dsimp [a];omega) (by dsimp [a];omega)
      rw [v] at f t
      rw [f,t];grind
    constructor
    · intro i
      have c := range i
      have h := g i
      obtain ⟨_,low,high⟩ := latticeMargin h.1 (j:=R x y i) (by
        simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq];exact c)
      have mul (u v : Int) : (2*u+v)*(scale/2) = u*scale+v*(scale/2) := by
        rw [Int.add_mul,Int.mul_comm 2,Int.mul_assoc,show 2*(scale/2) = scale by decide]
      rw [show 2*q (R x y i)-D = 2*q (R x y i)+ -D by omega,mul,Int.neg_mul] at low
      rw [mul] at high
      have between : BetweenD (a i) (b i) (q (R x y i)*scale) := by
        have mono {j k : Int} (m : j ≤ k) :=
          Int.mul_le_mul_of_nonneg_right (q_monoD m) (show 0 ≤ scale by decide)
        have A : a i = q (key (a i))*scale := h.2.2.1
        have B : b i = q (key (b i))*scale := h.2.2.2.1
        rw [A,B]
        by_cases o : key (a i) ≤ key (b i)
        · exact .inl ⟨mono (by omega),mono (by omega)⟩
        · exact .inr ⟨mono (by omega),mono (by omega)⟩
      have L : s.axes[i.val]!.lo ≤ min (a i) (b i)-n := h.2.2.2.2.1
      have H : max (a i) (b i)+n ≤ s.axes[i.val]!.hi := h.2.2.2.2.2.1
      dsimp;unfold BetweenD at between;omega
    · refine ⟨good.dim,hw,?_⟩
      intro i hi
      have band := (g i).2.2.2.2.2.2 hi
      have eq : q (R x y i)+q (R x y z) = q (key (a i))+q (key (a z)) + ((y:Int)-x)*D := by
        rw [diff,diff];simp only [R,hi,ite_false,show z.val = 0 from rfl,ite_true];grind
      have m : -D ≤ ((y:Int)-x)*D ∧ ((y:Int)-x)*D ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right (show (-1:Int) ≤ (y:Int)-x by omega) (Int.le_of_lt pos)
        have := Int.mul_le_mul_of_nonneg_right (show (y:Int)-x ≤ 0 by omega) (Int.le_of_lt pos)
        grind
      change s.words[0]![i.val-1]!.has (sumMargin (R x y i) (R x y z))
      unfold sumMargin
      rw [eq]
      simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Int.le_trans band.1 (plus_mono (by unfold a z;omega)),Int.le_trans
        (plus_mono (by unfold a z;omega)) band.2⟩
  have start : centerMargin s (R 0 0) = a := by
    funext i; unfold centerMargin;rw [show R 0 0 i = key (a i) by unfold R;split <;> omega]
    exact (g i).2.2.1.symm
  have finish : centerMargin s (R N N) = b := by
    funext i
    have E : R N N i = key (b i) := (g i).2.1.symm
    unfold centerMargin;rw [E];exact (g i).2.2.2.1.symm
  have chain (k : Nat) (hk : k ≤ N) : PathMargin s (dyadicD (K:=K) n) a (centerMargin s (R k k)) := by
    induction k with
    | zero =>
      rw [← start]
      exact nodeLegMargin good (node 0 0 (by omega) (by omega) (by omega)) (node 0 0 (by omega) (by omega) (by omega)) (by intros;omega)
    | succ k ih =>
      have mid := node (k+1) k (by omega) (by omega) hk
      exact PolyD.join (ih (by omega)) (PolyD.join
        (PolyD.rev (nodeLegMargin good mid (node k k (by omega) (by omega) (by omega))
          (by intro i;unfold R;split <;> omega)))
        (nodeLegMargin good mid (node (k+1) (k+1) (by omega) (by omega) hk)
          (by intro i;unfold R;split <;> omega)))
  have done := chain N (by omega)
  rw [finish] at done
  exact done

def positiveMargin (s : Stmt) (n : Int) (text : String) (o : Bool := false) : Bool :=
  match text.splitOn ":" with
  | ["stair",pitch,count] =>
    match pitch.toInt?,count.toNat? with
    | some D,some N => stairMargin s n D N
    | _,_ => false
  | ["walk",rows] =>
    match verticesMargin s rows with
    | some l => walkMargin s n (pinMargin s 0) l
    | _ => false
  | ["run",pitch,rows,low,high] =>
    match pitch.toInt?,verticesMargin s rows,(low.splitOn ",").mapM String.toInt?,
        (high.splitOn ",").mapM String.toInt? with
    | some D,some [x,y],some l,some h =>
      if l.length = Dim s ∧ h.length = Dim s then
        dirMargin s n (pinMargin s 0) x && dirMargin s n y (pinMargin s 1) &&
          longMargin o s n D x y (fun i => l[i.val]!) (fun i => h[i.val]!)
      else false
    | _,_,_,_ => false
  | _ => false
abbrev ReachMargin (s : Stmt) (r : K) := PathMargin s r (pinMargin s 0) (pinMargin s 1)
theorem positiveBoundMargin (good : GoodD s) {n : Int} {text : String} {o : Bool} (ok : positiveMargin s n text o) (bound : thresholdMargin o r (dyadicD n)) :
    ReachMargin s r := by
  unfold positiveMargin at ok
  split at ok
  · split at ok
    · exact downMargin (stairOKMargin good ok) bound.1
    · contradiction
  · split at ok
    · exact downMargin (walkOKMargin good ok) bound.1
    · contradiction
  · split at ok
    · split at ok
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
        exact PolyD.join (downMargin (dirOKMargin good c) bound.1) (PolyD.join (longOKMargin good b bound) (downMargin (dirOKMargin good d) bound.1))
      · contradiction
    · contradiction
  · contradiction
theorem positiveOKMargin (good : GoodD s) {n : Int} {text : String} (ok : positiveMargin s n text) :
    ReachMargin s (dyadicD (K:=K) n) :=
  positiveBoundMargin good ok ⟨by grind,by simp⟩
def witnessMargin (s : Stmt) (n : Int) (y : TickVector s) :=
  decide (∀ i, pinMargin s 1 i-n ≤ y i ∧ y i ≤ pinMargin s 1 i+n ∧
    -wall top < y i ∧ y i < wall top) &&
  (if hd : 0 < Dim s then !guardMargin s ⟨0,hd⟩ (fun i => key (y i)) else false)
theorem witnessOKMargin (good : GoodD s) {n : Int} {y : TickVector s} (ok : witnessMargin s n y)
    (le : dyadicD n ≤ r) : ¬ ReachMargin s r := by
  obtain ⟨c,g⟩ := Bool.and_eq_true_iff.mp ok
  have h := _root_.of_decide_eq_true c
  rw [dite_eq_left good.dim] at g
  intro path
  have phy := (endsMargin path).2 (liftMargin y) (by
    intro i
    have lo := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (h i).1
    have hi := (emb_leD (dyadic_orderD (K:=K)) _ _).mpr (h i).2.1
    rw [subMargin] at lo;rw [addMargin] at hi
    unfold liftMargin;grind)
  have ranks : RankedD (dyadicD (K:=K)) (liftMargin y) (fun i => key (y i)) :=
    fun i => key_embedD dyadic_orderD _ (h i).2.2.1 (h i).2.2.2
  obtain ⟨w,m,t⟩ := (physical_rankD dyadic_orderD good phy.1 ranks).mp phy
  have yes : guardMargin s ⟨0,good.dim⟩ (fun i => key (y i)) := List.any_eq_true.mpr
    ⟨w,List.mem_range.mpr m,decide_eq_true t⟩
  simp [yes] at g
def negativeMargin (s : Stmt) (n : Int) (o : Bool) (text : String) :=
  if hd : 1 < Dim s then
    match text.splitOn ":" with
    | ["point",row] =>
      match verticesMargin s row with
      | some [y] => witnessMargin s n y
      | _ => false
    | ["edge"] => edgeMargin s n o ⟨0,by omega⟩
    | ["edge",axis] =>
      match axis.toNat? with
      | some i => if h : i < Dim s then edgeMargin s n o ⟨i,h⟩ else false
      | none => false
    | ["miss",row] =>
      match (row.splitOn ",").mapM String.toInt? with
      | some l => if l.length = Dim s then missMargin s n o (pinMargin s 1) (fun i => l[i.val]!) else false
      | none => false
    | ["cut",row] =>
      match (row.splitOn ",").mapM String.toInt? with
      | some [j,a,b,l,m,u,w] =>
        if hj : 0 < j.toNat ∧ j.toNat < Dim s then
          cutMargin s n o ⟨0,by omega⟩ ⟨j.toNat,hj.2⟩ (unitMargin a) (unitMargin b) l m u w
        else false
      | some [a,b,l,m,u,w] => cutMargin s n o ⟨0,by omega⟩ ⟨1,hd⟩ (unitMargin a) (unitMargin b) l m u w
      | _ => false
    | _ => false
  else false
theorem negativeOKMargin (complete : CompleteD K) (good : GoodD s) {n : Int} {text : String} {o : Bool}
    (ok : negativeMargin s n o text) (th : thresholdMargin o (dyadicD n) r) (pos : 0 ≤ r) :
    ¬ ReachMargin s r := by
  intro path
  unfold negativeMargin at ok
  split at ok
  · split at ok
    · split at ok
      · exact witnessOKMargin good ok th.1 path
      · contradiction
    · exact edgeOKMargin ok th pos (endsMargin path).1
    · split at ok
      · split at ok
        · exact edgeOKMargin ok th pos (endsMargin path).1
        · contradiction
      · contradiction
    · split at ok
      · split at ok
        · exact missOKMargin good ok th pos (endsMargin path).2
        · contradiction
      · contradiction
    · split at ok
      · split at ok
        · exact cutOKMargin complete ok th pos path
        · contradiction
      · exact cutOKMargin complete ok th pos path
      · contradiction
    · contradiction
  · contradiction
def SupremumMarginOptimalD (s : Stmt) (e : K) :=
  ReachMargin s e ∧ ∀ r, e < r → ¬ ReachMargin s r
def PrescribedMarginD (s : Stmt) (e : K) := ReachMargin s e
def WideMargin (s : Stmt) (e : K) :=
  StrictErodedPathD (PhysicalD s dyadicD) (PinD s dyadicD 0) (PinD s dyadicD 1) e
def PrescribedImpossibilityD (s : Stmt) (e : K) := ¬ ReachMargin s e ∧ ¬ WideMargin s e
def claimMargin (s : Stmt) (e : K) (parts : List String) : Prop :=
  match parts with
  | ["yes",_] => PrescribedMarginD s e
  | ["wide",_,_] => WideMargin s e
  | ["no",_] => PrescribedImpossibilityD s e
  | ["upper",_] => ¬ WideMargin s e
  | ["open",_,_] => PrescribedImpossibilityD s e ∧ ∀ r, r < e → ReachMargin s r
  | ["max",_,_] => SupremumMarginOptimalD s e
  | ["bracket",t,_,_] => ∃ m, readMargin t = some m ∧ dyadicD m < e ∧ ReachMargin s (dyadicD (K:=K) m) ∧
      PrescribedImpossibilityD s e
  | _ => False
def checkMargin (s : Stmt) (n : Int) (parts : List String) :=
  match parts with
  | ["yes",p] => positiveMargin s n p
  | ["wide",t,p] => match readMargin t with
    | some m => decide (n < m) && positiveMargin s m p
    | _ => false
  | ["no",b] => negativeMargin s n false b
  | ["upper",b] => negativeMargin s n true b
  | ["open",p,b] => positiveMargin s n p true && negativeMargin s n false b
  | ["max",p,b] => positiveMargin s n p && negativeMargin s n true b
  | ["bracket",t,p,b] => match readMargin t with
    | some m => decide (0 ≤ m ∧ m < n) && positiveMargin s m p && negativeMargin s n false b
    | _ => false
  | _ => false
theorem checkOKMargin (complete : CompleteD K) (good : GoodD s) {n : Int} {parts : List String}
    (hn : 0 ≤ n) (ok : checkMargin s n parts) : claimMargin s (dyadicD (K:=K) n) parts := by
  have pos : 0 ≤ dyadicD (K:=K) n := by rw [← zeroMargin]; exact (emb_leD dyadic_orderD _ _).mpr hn
  have neg (b) (h : negativeMargin s n false b) : PrescribedImpossibilityD s (dyadicD (K:=K) n) := by
    have no := negativeOKMargin complete good h ⟨by grind,by simp⟩ pos
    refine ⟨no,fun w => ?_⟩
    obtain ⟨r,hr,path⟩ := strictMargin.mp w
    exact no (downMargin path (by grind))
  have cap (b) (h : negativeMargin s n true b) (r : K) (l : dyadicD n < r) :=
    negativeOKMargin complete good h (r:=r) ⟨by grind,by grind⟩ (by grind)
  unfold checkMargin at ok
  split at ok
  · exact positiveOKMargin good ok
  · split at ok
    · obtain ⟨l,p⟩ := Bool.and_eq_true_iff.mp ok
      exact strictMargin.mpr ⟨_,(emb_ltD dyadic_orderD _ _).mpr (of_decide_eq_true l),positiveOKMargin good p⟩
    · contradiction
  · exact neg _ ok
  · intro w
    obtain ⟨r,hr,path⟩ := strictMargin.mp w
    exact cap _ ok r hr path
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨neg _ b,fun _ l => positiveBoundMargin good a ⟨by grind,fun _ => l⟩⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨positiveOKMargin good a,cap _ b⟩
  · split at ok
    · rename_i eq
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨l,p⟩ := Bool.and_eq_true_iff.mp a
      exact ⟨_,eq,(emb_ltD dyadic_orderD _ _).mpr (_root_.of_decide_eq_true l).2,
        positiveOKMargin good p,neg _ b⟩
    · contradiction
  · contradiction

def verifyMarginQuery (stmt epsText cert : String) : Except String Unit :=
  match parseAll statement stmt,readMargin epsText with
  | .ok s,some n =>
    if s.pts.size = 2 ∧ 0 ≤ n ∧ checkMargin s n (cert.splitOn ";") = true then .ok ()
    else .error "certificate"
  | _,_ => .error "input"
def verifyRefutation (stmt epsText barrierText : String) : Except String Unit :=
  if ("no;" ++ barrierText).splitOn ";" = ["no",barrierText] then verifyMarginQuery stmt epsText ("no;" ++ barrierText)
  else .error "barrier"
theorem prescribed_margin_soundness (complete : CompleteD K) {stmt epsText cert : String}
    (ok : verifyMarginQuery stmt epsText cert = .ok ()) :
    ∃ s n, parseAll statement stmt = .ok s ∧ s.pts.size = 2 ∧ readMargin epsText = some n ∧
      0 ≤ n ∧ claimMargin s (dyadicD (K:=K) n) (cert.splitOn ";") := by
  unfold verifyMarginQuery at ok
  split at ok
  · rename_i s n parsed read
    split at ok
    · rename_i h
      exact ⟨s,n,parsed,h.1,read,h.2.1,checkOKMargin complete
        (statement_goodD (parse_successD _ _ _ parsed)) h.2.1 h.2.2⟩
    · contradiction
  · contradiction

theorem prescribed_refutation_soundness (complete : CompleteD K) {stmt epsText barrierText : String}
    {n : Int} (parsed : parseAll statement stmt = .ok s) (read : readMargin epsText = some n)
    (ok : verifyRefutation stmt epsText barrierText = .ok ()) :
    (¬ ErodedPathD (PhysicalD s dyadicD) (PinD s dyadicD 0) (PinD s dyadicD 1) (dyadicD (K:=K) n)) ∧
    ¬ WideMargin s (dyadicD (K:=K) n) := by
  unfold verifyRefutation at ok
  split at ok
  · rename_i eq
    obtain ⟨t,m,a,_,b,_,h⟩ := prescribed_margin_soundness complete ok
    rw [parsed] at a
    rw [read] at b
    injection a with e
    injection b with f
    subst t; subst m
    rw [eq] at h
    exact h
  · contradiction
theorem accepted_margin_query (complete : CompleteD K) {stmt epsText cert : String}
    {n : Int} (parsed : parseAll statement stmt = .ok s) (read : readMargin epsText = some n)
    (ok : verifyMarginQuery stmt epsText cert = .ok ()) :
    claimMargin s (dyadicD (K:=K) n) (cert.splitOn ";") := by
  obtain ⟨t,m,a,_,b,_,h⟩ := prescribed_margin_soundness complete ok
  rw [parsed] at a
  rw [read] at b
  injection a with e
  injection b with f
  subst t; subst m;exact h

theorem supremum_margin_optimality (complete : CompleteD K) {stmt epsText cert p b : String}
    {n : Int} (parsed : parseAll statement stmt = .ok s) (read : readMargin epsText = some n)
    (parts : cert.splitOn ";" = ["max",p,b]) (ok : verifyMarginQuery stmt epsText cert = .ok ()) :
    SupremumMarginOptimalD s (dyadicD (K:=K) n) := by
  have h := accepted_margin_query complete parsed read ok
  rw [parts] at h;exact h

theorem open_margin_supremum (complete : CompleteD K) {stmt epsText cert p b : String}
    {n : Int} (parsed : parseAll statement stmt = .ok s) (read : readMargin epsText = some n)
    (parts : cert.splitOn ";" = ["open",p,b]) (ok : verifyMarginQuery stmt epsText cert = .ok ()) :
    ∀ r : K, ReachMargin s r ↔ r < dyadicD n := by
  have h := accepted_margin_query complete parsed read ok
  rw [parts] at h
  change PrescribedImpossibilityD s (dyadicD (K:=K) n) ∧ ∀ r, r < dyadicD n → ReachMargin s r at h
  intro r
  refine ⟨fun path => ?_,h.2 r⟩
  by_cases lt : r < dyadicD n
  · exact lt
  · exact False.elim (h.1.1 (downMargin path (by grind)))
end RN

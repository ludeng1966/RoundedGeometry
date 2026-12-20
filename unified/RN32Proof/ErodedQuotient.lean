import RN32Proof.RationalMargin
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt} (D : DenQ)
-- Equal endpoints denote a singleton. Distinct endpoints denote an open interval.
-- These cells never serve as the strictly increasing walls of an IEEE mesh.
abbrev CellQ (s : Stmt) := Fin (Dim s) → Seg
def memberQ (b : CellQ s) (x : VecD K (Dim s)) :=
  ∀ i, (b i).a = (b i).b ∧ x i = valQ D (b i).a ∨ valQ D (b i).a < x i ∧ x i < valQ D (b i).b
def hullQ (b : CellQ s) (x : VecD K (Dim s)) :=
  ∀ i, valQ D (b i).a ≤ x i ∧ x i ≤ valQ D (b i).b
def centerQ (b : CellQ s) : VecD K (Dim s) := fun i => (valQ D (b i).a+valQ D (b i).b)/2
def liveQ (b : CellQ s) := decide (∀ i, (b i).a ≤ (b i).b)
theorem centerQ_mem {b : CellQ s} (h : liveQ b) : memberQ D b (centerQ (K:=K) D b) := by
  intro i
  have l : (b i).a ≤ (b i).b := of_decide_eq_true h i
  unfold centerQ
  by_cases e : (b i).a = (b i).b
  · exact .inl ⟨e,by rw [e];grind⟩
  have := val_order (K:=K) D (b i).a (b i).b (by omega);grind
theorem member_hullQ {b : CellQ s} {x : VecD K (Dim s)} (h : memberQ D b x) : hullQ D b x := by
  intro i;have := h i;grind
theorem cell_pathQ {S : VecD K (Dim s) → Prop} {x y} {b : CellQ s} (a : S x)
    (h : hullQ D b x) (m : memberQ D b y) (sub : ∀ z, memberQ D b z → S z) : PolyD S x y := by
  apply PolyD.leg
  intro t ht hu
  by_cases e : t = 0
  · rw [e,show affineD x y 0 = x by funext i;unfold affineD;grind];exact a
  apply sub
  intro i
  have l := h i
  rcases m i with ⟨eq,v⟩|u
  · unfold affineD;grind
  · exact .inr (strict_legD l u (by grind) hu)

def erodedQ (g : Scene s) (n : Int) (o : Bool) : VecD K (Dim s) → Prop :=
  let S := SafeMargin (RegionQ (K:=K) D g) (valQ D n)
  if o then InteriorD S else S

-- Moving the centre in an open neighbourhood is equivalent to enlarging
-- the radius by some positive amount. The reverse inclusion uses clamping.
theorem erodedQ_iff {g : Scene s} {n : Int} {o : Bool} {x : VecD K (Dim s)} (hn : 0 ≤ valQ (K:=K) D n) :
    erodedQ D g n o x ↔ ∃ r, thresholdMargin o (valQ D n) r ∧ SafeMargin (RegionQ D g) r x := by
  cases o <;> simp only [erodedQ,thresholdMargin,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨fun h => ⟨_,⟨by grind,by simp⟩,h⟩,by
      rintro ⟨r,⟨l,_⟩,h⟩ y hy;exact h y fun i => by have := hy i;grind⟩
  · constructor
    · rintro ⟨e,he,h⟩
      refine ⟨valQ D n+e/2,⟨by grind,by grind⟩,?_⟩
      intro y hy
      classical
      let z := fun i => if y i < x i-e/2 then x i-e/2 else if x i+e/2 < y i then x i+e/2 else y i
      apply h z (by intro i;unfold z;split <;> grind)
      intro i;have := hy i;have := i.isLt;unfold z;split <;> grind
    · rintro ⟨r,⟨_,l⟩,h⟩
      have := l trivial
      exact ⟨r-valQ D n,by grind,fun z hz y hy => h y fun i => by have := hz i;have := hy i;grind⟩

def borderQ (a b : Int) (allow : Bool) := decide (a < b ∨ a = b ∧ allow = true)
theorem border_soundQ {a b : Int} {allow : Bool} (h : borderQ a b allow) :
    valQ (K:=K) D a ≤ valQ D b ∧ (valQ (K:=K) D a = valQ D b → allow = true) := by
  have t : a < b ∨ a = b ∧ allow = true := of_decide_eq_true h
  rcases t with l|⟨rfl,e⟩
  · have := val_order (K:=K) D _ _ l;grind
  · grind
-- A strict endpoint can never own a tie. A singleton needs the actual
-- nearest-even owner, and the interior test also needs room to expand.
def goodAxisQ (n : Int) (o : Bool) (v : Seg) (l h a b : Int) :=
  let ok := v.a != v.b || !o
  borderQ l (v.a-n) ok && borderQ (v.b+n) h ok &&
  borderQ (wallQ D (a-1)) (v.a-n) (v.a != v.b || (!o && a%2 == 0)) &&
  borderQ (v.b+n) (wallQ D b) (v.a != v.b || (!o && b%2 == 0))
def localQ (o : Bool) (x : K) (P : K → Prop) :=
  ∃ r : K, 0 < r ∧ ∀ z, (o = false → z = x) → x-r < z → z < x+r → P z
theorem local_lowerQ {x a b : K} {o : Bool} {P : Prop} (le : a ≤ b)
    (tight : a = b → x = b → o = false ∧ P) (bx : b ≤ x) :
    localQ o x (fun z => a ≤ z ∧ (z = a → P)) := by
  by_cases e : a = x
  · have t := tight (by grind) (by grind)
    exact ⟨1,by grind,by grind⟩
  · exact ⟨x-a,by grind,by grind⟩
theorem local_upperQ {x a b : K} {o : Bool} {P : Prop} (le : b ≤ a)
    (tight : b = a → x = b → o = false ∧ P) (bx : x ≤ b) :
    localQ o x (fun z => z ≤ a ∧ (z = a → P)) := by
  by_cases e : a = x
  · have t := tight (by grind) (by grind)
    exact ⟨1,by grind,by grind⟩
  · exact ⟨a-x,by grind,by grind⟩
theorem local_andQ {x : K} {o : Bool} {P R : K → Prop} (a : localQ o x P) (b : localQ o x R) :
    localQ o x (fun z => P z ∧ R z) := by
  obtain ⟨r,l,h⟩ := a
  obtain ⟨u,v,w⟩ := b
  by_cases e : r ≤ u
  · exact ⟨r,l,fun z c i j => ⟨h z c i j,w z c (by grind) (by grind)⟩⟩
  · exact ⟨u,v,fun z c i j => ⟨h z c (by grind) (by grind),w z c i j⟩⟩
theorem goodAxis_soundQ {n l h a b : Int} {v : Seg} {o : Bool} {x : K}
    (ok : goodAxisQ D n o v l h a b)
    (mem : v.a = v.b ∧ x = valQ D v.a ∨ valQ D v.a < x ∧ x < valQ D v.b) :
    localQ o x (fun z => ∀ y, z-valQ D n ≤ y → y ≤ z+valQ D n →
      valQ D l ≤ y ∧ y ≤ valQ D h ∧ InAxis (wallAxisD dyadicD) ⟨a,b⟩ y) := by
  simp only [goodAxisQ,Bool.and_eq_true] at ok
  have A := border_soundQ (K:=K) D ok.1.1.1
  have B := border_soundQ (K:=K) D ok.1.1.2
  have C := border_soundQ (K:=K) D ok.1.2
  have E := border_soundQ (K:=K) D ok.2
  simp only [vadd,vsub,vw,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at A B C E
  have p := local_lowerQ (x:=x) (o:=o) (P:=True) (a:=valQ D l+valQ D n) (b:=valQ D v.a)
    (by grind) (by grind) (by grind)
  have q := local_upperQ (x:=x) (o:=o) (P:=True) (a:=valQ D h-valQ D n) (b:=valQ D v.b)
    (by grind) (by grind) (by grind)
  have u := local_lowerQ (x:=x) (o:=o) (P:=a%2=0) (a:=dyadicD (wall (a-1))+valQ D n) (b:=valQ D v.a)
    (by grind) (by grind) (by grind)
  have w := local_upperQ (x:=x) (o:=o) (P:=b%2=0) (a:=dyadicD (wall b)-valQ D n) (b:=valQ D v.b)
    (by grind) (by grind) (by grind)
  obtain ⟨r,hr,f⟩ := local_andQ (local_andQ p q) (local_andQ u w)
  refine ⟨r,hr,?_⟩
  intro z e i j y m k
  have := f z e i j
  simp only [InAxis,wallAxisD,mesh_predD,mesh_wallD];grind

def goodCellQ (g : Scene s) (n : Int) (o : Bool) (b : CellQ s) (a u : TickVector s) :=
  decide (∀ i, goodAxisQ D n o (b i) (g.l i) (g.h i) (a i) (u i) = true) && coverMargin s a u
theorem goodCell_soundQ {g : Scene s} {n : Int} {o : Bool} {b : CellQ s} {a u : TickVector s}
    (ok : goodCellQ D g n o b a u) {x : VecD K (Dim s)} (mem : memberQ D b x) :
    erodedQ D g n o x := by
  obtain ⟨valid,cover⟩ := Bool.and_eq_true_iff.mp ok
  have h (i) := goodAxis_soundQ D (of_decide_eq_true valid i) (mem i)
  have w (i) := Classical.choose_spec (h i)
  obtain ⟨r,hr,small⟩ := finite_radius (fun i => Classical.choose (h i)) (fun i => (w i).1)
  have safe (z) (eq : o = false → z = x) (near : BallD x r z) :
      SafeMargin (RegionQ D g) (valQ D n) z := by
    intro y hy
    have on (i) := (w i).2 (z i) (by intro e;rw [eq e])
      (by have := near i;have := small i;grind) (by have := near i;have := small i;grind) (y i) (hy i).1 (hy i).2
    have ranks (i) : ∃ k, AtRankD (wallAxisD dyadicD) k (y i) ∧ a i ≤ k ∧ k ≤ u i := by
      have t := (on i).2.2
      have l := axis_orderD (dyadic_orderD (K:=K)) (2*(a i-1)-1) (2*a i-1) (by omega)
      have m := axis_orderD (dyadic_orderD (K:=K)) (2*u i+1) (2*(u i+1)+1) (by omega)
      have v := t.1;have j := t.2.1
      simp only [wallAxisD,mesh_predD,mesh_wallD] at l m v j
      obtain ⟨k,rk,_⟩ := interior_rank (l:=a i-1) (h:=u i+1) (x:=y i) (by grind) (by grind)
      have := (rank_boxD (axis_orderD dyadic_orderD) rk _).mp t
      exact ⟨k,rk,by simpa only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] using this⟩
    rw [cover_eq_enum] at cover
    unfold enumCoverMargin at cover
    split at cover
    · rename_i hd
      let k := fun i => Classical.choose (ranks i)
      have spec (i) := Classical.choose_spec (ranks i)
      obtain ⟨j,p,v⟩ := List.any_eq_true.mp (enumOKMargin (u:=k) cover (fun i => (spec i).2) (by simp))
      exact ⟨fun i => ⟨(on i).1,(on i).2.1⟩,hd,k,fun i => (spec i).1,j,List.mem_range.mp p,of_decide_eq_true v⟩
    · contradiction
  cases o
  · exact safe x (by simp) (fun i => by grind)
  · exact ⟨r,hr,fun z hz => safe z (by simp) hz⟩

def badAxisQ (n : Int) (o : Bool) (v : Seg) (k : Int) :=
  let ok := v.a != v.b || o || k%2 == 0
  decide (wallQ D (k-1) < wallQ D k) && borderQ (wallQ D (k-1)) (v.a+n) ok &&
    borderQ (v.b-n) (wallQ D k) ok
theorem badAxis_soundQ {n k : Int} {o : Bool} {v : Seg} {x r : K}
    (ok : badAxisQ D n o v k) (mem : v.a = v.b ∧ x = valQ D v.a ∨ valQ D v.a < x ∧ x < valQ D v.b)
    (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) :
    ∃ y, (x-r ≤ y ∧ y ≤ x+r) ∧ AtRankD (wallAxisD dyadicD) k y := by
  simp only [badAxisQ,Bool.and_eq_true,decide_eq_true_eq] at ok
  have A := val_order (K:=K) D _ _ ok.1.1
  have B := border_soundQ (K:=K) D ok.1.2
  have C := border_soundQ (K:=K) D ok.2
  simp only [vw,vadd,vsub,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at A B C
  unfold thresholdMargin at th
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD]
  let mid : K := (dyadicD (wall (k-1))+dyadicD (wall k))/2
  by_cases l : mid < x-r
  · exact ⟨x-r,by unfold mid at l; grind⟩
  by_cases u : x+r < mid
  · exact ⟨x+r,by unfold mid at u; grind⟩
  exact ⟨mid,by unfold mid at *; grind⟩


def badCellQ (n : Int) (o : Bool) (b : CellQ s) (k : TickVector s) :=
  if hd : 0 < Dim s then decide (∀ i, badAxisQ D n o (b i) (k i) = true) && !guardMargin s ⟨0,hd⟩ k
  else false
theorem badCell_soundQ {g : Scene s} {n : Int} {o : Bool} {b : CellQ s} {k : TickVector s}
    (hn : 0 ≤ valQ (K:=K) D n) (ok : badCellQ D n o b k) {x : VecD K (Dim s)} (mem : memberQ D b x) :
    ¬ erodedQ D g n o x := by
  intro h
  obtain ⟨r,th,safe⟩ := (erodedQ_iff D hn).mp h
  have pos : 0 ≤ r := by have := th.1;grind
  unfold badCellQ at ok
  split at ok
  · rename_i hd
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have t (i) := badAxis_soundQ D (of_decide_eq_true a i) (mem i) th pos
    let y := fun i => Classical.choose (t i)
    have h (i) := Classical.choose_spec (t i)
    obtain ⟨_,_,v,rv,g⟩ := safe y (fun i => (h i).1)
    have eq : v = k := by
      funext i
      exact Int.le_antisymm (rank_orderD (axis_orderD dyadic_orderD) (rv i) (h i).2 (by grind))
        (rank_orderD (axis_orderD dyadic_orderD) (h i).2 (rv i) (by grind))
    subst v
    obtain ⟨w,hw,m⟩ := g
    have yes : guardMargin s ⟨0,hd⟩ k := List.any_eq_true.mpr
      ⟨w,List.mem_range.mpr hw,decide_eq_true m⟩
    simp [yes] at b
  · contradiction


def innerBoxQ (g : Scene s) (n : Int) (i : Fin (Dim s)) := Seg.mk (g.l i+n) (g.h i-n)
theorem eroded_boundQ {g : Scene s} {n : Int} {o : Bool} {x : VecD K (Dim s)}
    (hn : 0 ≤ valQ (K:=K) D n) (hx : erodedQ D g n o x) (i : Fin (Dim s)) :
    let v := innerBoxQ g n i
    valQ D v.a ≤ x i ∧ x i ≤ valQ D v.b ∧ (o = true → valQ D v.a < x i ∧ x i < valQ D v.b) := by
  obtain ⟨r,th,safe⟩ := (erodedQ_iff D hn).mp hx
  unfold thresholdMargin at th
  have l := (safe (fun j => x j-r) (fun j => by grind)).1 i
  have u := (safe (fun j => x j+r) (fun j => by grind)).1 i
  simp only [innerBoxQ,vadd,vsub];grind

def axisGridQ (a b : Int) : List Int → List Seg
  | [] => [⟨a,a⟩,⟨a,b⟩,⟨b,b⟩]
  | m::ms => ⟨a,a⟩::⟨a,m⟩::axisGridQ m b ms
def sortedGridQ (a b : Int) : List Int → Bool
  | [] => decide (a ≤ b)
  | m::ms => decide (a < m ∧ m < b) && sortedGridQ m b ms
theorem axisGrid_coverQ (a b : Int) (ms : List Int) (x : K) (l : valQ D a ≤ x) (u : x ≤ valQ D b) :
    ∃ v ∈ axisGridQ a b ms, v.a = v.b ∧ x = valQ D v.a ∨ valQ D v.a < x ∧ x < valQ D v.b := by
  induction ms generalizing a with
  | nil =>
    by_cases e : x = valQ D a
    · exact ⟨⟨a,a⟩,by simp [axisGridQ],.inl ⟨rfl,e⟩⟩
    by_cases f : x = valQ D b
    · exact ⟨⟨b,b⟩,by simp [axisGridQ],.inl ⟨rfl,f⟩⟩
    exact ⟨⟨a,b⟩,by simp [axisGridQ],.inr ⟨by grind,by grind⟩⟩
  | cons m ms ih =>
    by_cases e : x = valQ D a
    · exact ⟨⟨a,a⟩,by simp [axisGridQ],.inl ⟨rfl,e⟩⟩
    by_cases t : x < valQ D m
    · exact ⟨⟨a,m⟩,by simp [axisGridQ],.inr ⟨by grind,t⟩⟩
    obtain ⟨v,h,p⟩ := ih m (by grind)
    exact ⟨v,by simp [axisGridQ,h],p⟩

def gridQ (grid : Fin (Dim s) → List Seg) : List (Fin (Dim s)) → CellQ s → List (CellQ s)
  | [],b => [b]
  | i::is,b => (grid i).flatMap fun v => gridQ grid is (fun j => if j = i then v else b j)
theorem grid_memQ {grid : Fin (Dim s) → List Seg} {b : CellQ s} (h : ∀ i, b i ∈ grid i)
    (is : List (Fin (Dim s))) (u : CellQ s) (same : ∀ i, i ∉ is → u i = b i) :
    b ∈ gridQ grid is u := by
  induction is generalizing u with
  | nil => rw [show u = b from funext fun i => same i (by simp)];simp [gridQ]
  | cons i is ih =>
    rw [gridQ,List.mem_flatMap]
    refine ⟨b i,h i,ih _ ?_⟩
    intro j hj;split
    · subst j;rfl
    · exact same j (by simp_all)

structure RecordQ (s : Stmt) where
  box : CellQ s
  lo : TickVector s
  hi : TickVector s
  label : Nat
  depth : Nat

def sameCellQ (a b : CellQ s) := decide (∀ i, (a i).a = (b i).a ∧ (a i).b = (b i).b)
theorem sameCell_eqQ {a b : CellQ s} (h : sameCellQ a b) : a = b := by
  funext i
  have e : (a i).a = (b i).a ∧ (a i).b = (b i).b := of_decide_eq_true h i
  change Seg.mk (a i).a (a i).b = Seg.mk (b i).a (b i).b
  rw [e.1,e.2]
def onEdgeQ (g : Scene s) (n : Int) (o : Bool) (b : CellQ s) :=
  o && decide (∃ i, (b i).a = (b i).b ∧ ((b i).a = (innerBoxQ g n i).a ∨ (b i).b = (innerBoxQ g n i).b))
def cellsQ (g : Scene s) (n : Int) (grid : Fin (Dim s) → List Int) :=
  let v := innerBoxQ g n
  gridQ (s:=s) (fun i => axisGridQ (v i).a (v i).b (grid i)) (List.finRange _) v
-- It suffices to grid the inward clip. eroded_boundQ excludes everything
-- outside it. All positive records are checked, including any extra ones.
def partitionQ (g : Scene s) (n : Int) (o : Bool) (grid : Fin (Dim s) → List Int)
    (rs : List (RecordQ s)) :=
  decide (∀ i, sortedGridQ (innerBoxQ g n i).a (innerBoxQ g n i).b (grid i) = true) &&
  (rs.all fun a => a.label == 0 || (liveQ a.box && goodCellQ D g n o a.box a.lo a.hi)) &&
  (cellsQ g n grid).all fun b => onEdgeQ g n o b ||
    rs.any fun a => sameCellQ a.box b && (a.label != 0 || badCellQ D n o b a.lo)
def activeQ (rs : List (RecordQ s)) := rs.filter fun a => a.label != 0
def realizationQ (rs : List (RecordQ s)) (x : VecD K (Dim s)) := ∃ a ∈ rs, memberQ D a.box x
theorem partition_soundQ {g : Scene s} {n : Int} {o : Bool} {grid} {rs}
    (hn : 0 ≤ valQ (K:=K) D n) (ok : partitionQ D g n o grid rs) :
    (∀ a ∈ activeQ rs, liveQ a.box = true) ∧
    erodedQ (K:=K) D g n o = realizationQ D (activeQ rs) := by
  simp only [partitionQ,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne] at ok
  have good (a) (ha : a ∈ activeQ rs) := by
    obtain ⟨m,t⟩ := List.mem_filter.mp ha
    exact (ok.1.2 a m).resolve_left (by simpa using t)
  refine ⟨fun a h => (good a h).1,?_⟩
  funext x;apply propext;constructor
  · intro hx
    have step (i) := eroded_boundQ D hn hx i
    have cover (i) := axisGrid_coverQ D _ _ (grid i) (x i) (step i).1 (step i).2.1
    let b := fun i => Classical.choose (cover i)
    have m : memberQ D b x := fun i => (Classical.choose_spec (cover i)).2
    have mem : b ∈ cellsQ g n grid := grid_memQ (s:=s) (fun i => (Classical.choose_spec (cover i)).1)
      _ _ (by simp)
    rcases ok.2 b mem with edge|⟨a,ma,e,t⟩
    · obtain ⟨ho,hh⟩ := Bool.and_eq_true_iff.mp edge
      obtain ⟨i,l,u⟩ := _root_.of_decide_eq_true hh
      have := (step i).2.2 ho
      have := m i;grind
    · rcases t with h|h
      · exact ⟨a,List.mem_filter.mpr ⟨ma,by simpa using h⟩,by rw [sameCell_eqQ e];exact m⟩
      · exact False.elim (badCell_soundQ D hn h m hx)
  · rintro ⟨a,m,h⟩
    exact goodCell_soundQ D (good a m).2 h

def meetsQ (a b : CellQ s) := decide (∀ i,
  if (a i).a = (a i).b then (b i).a ≤ (a i).a ∧ (a i).a ≤ (b i).b
  else (b i).a < (a i).b ∧ (a i).a < (b i).b)
def faceQ (a b : CellQ s) := decide (∀ i, (b i).a ≤ (a i).a ∧ (a i).b ≤ (b i).b)
theorem face_soundQ {a b : CellQ s} {x : VecD K (Dim s)} (m : memberQ D a x)
    (f : faceQ a b) : hullQ D b x := by
  intro i
  have h : (b i).a ≤ (a i).a ∧ (a i).b ≤ (b i).b := of_decide_eq_true f i
  have := (emb_leD (val_order (K:=K) D) _ _).mpr h.1
  have := (emb_leD (val_order (K:=K) D) _ _).mpr h.2
  have := member_hullQ D m i;grind
theorem meets_soundQ {a b : CellQ s} {x : VecD K (Dim s)} (m : memberQ D a x)
    (h : hullQ D b x) : meetsQ a b := by
  unfold meetsQ
  apply _root_.decide_eq_true
  intro i
  have v := m i;have u := h i
  split
  · constructor <;> apply (emb_leD (val_order (K:=K) D) _ _).mp <;> grind
  · constructor <;> apply (emb_ltD (val_order (K:=K) D) _ _).mp <;> grind

theorem nearCellsQ (rs : List (RecordQ s)) (x : VecD K (Dim s)) :
    ∃ r : K, 0 < r ∧ ∀ y, BallD x r y → ∀ a ∈ rs, memberQ D a.box y → hullQ D a.box x := by
  induction rs with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons a rs ih =>
    obtain ⟨r,hr,f⟩ := ih
    by_cases h : hullQ D a.box x
    · exact ⟨r,hr,by intro y hy b m p;rcases List.mem_cons.mp m with e|e;subst b;exact h;exact f y hy b e p⟩
    have bad : ∃ i, ¬ (valQ D (a.box i).a ≤ x i ∧ x i ≤ valQ D (a.box i).b) :=
      Classical.byContradiction fun e => h fun i => Classical.byContradiction fun b => e ⟨i,b⟩
    obtain ⟨i,t⟩ := bad
    have aux : ∃ u : K, 0 < u ∧ ∀ y, BallD x u y → ¬ memberQ D a.box y := by
      by_cases l : x i < valQ D (a.box i).a
      · exact ⟨valQ D (a.box i).a-x i,by grind,by intro y hy m;have := hy i;have := member_hullQ D m i;grind⟩
      · exact ⟨x i-valQ D (a.box i).b,by grind,by intro y hy m;have := hy i;have := member_hullQ D m i;grind⟩
    obtain ⟨u,hu,g⟩ := aux
    have small : ∃ v : K, 0 < v ∧ v ≤ r ∧ v ≤ u := by
      by_cases e : r ≤ u
      · exact ⟨r,by grind⟩
      · exact ⟨u,by grind⟩
    obtain ⟨v,hv,vr,vu⟩ := small
    refine ⟨v,hv,?_⟩
    intro y hy b m p
    rcases List.mem_cons.mp m with e|e
    · subst b;exact False.elim (g y (fun j => by have := hy j;grind) p)
    · exact f y (fun j => by have := hy j;grind) b e p

-- Every body-to-hull contact preserves the label. A descending face chain
-- supplies actual polygonal paths to roots. Neither condition alone suffices.
def forestQ (rs : List (RecordQ s)) :=
  rs.all fun a => (rs.all fun b => !meetsQ a.box b.box || a.label == b.label) &&
    (a.depth == 0 || rs.any fun b => b.label == a.label && decide (b.depth < a.depth) &&
      (faceQ a.box b.box || faceQ b.box a.box))
def rootsQ (rs : List (RecordQ s)) := rs.filter fun a => a.depth == 0
-- Finiteness makes the chosen label locally constant even at singleton faces.
theorem colorQ (complete : CompleteD K) {rs : List (RecordQ s)} (ok : forestQ rs)
    {a b : RecordQ s} (ma : a ∈ rs) (mb : b ∈ rs) {x y : VecD K (Dim s)}
    (mx : memberQ D a.box x) (my : memberQ D b.box y) (p : PolyD (realizationQ D rs) x y) :
    a.label = b.label := by
  classical
  let S := realizationQ (K:=K) D rs
  let f := fun z => if h : S z then (Classical.choose h).label else 0
  have eq (u v : RecordQ s) (mu : u ∈ rs) (mv : v ∈ rs) {z : VecD K (Dim s)}
      (m : memberQ D u.box z) (h : hullQ D v.box z) : u.label = v.label := by
    have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok u mu)).1 v mv
    simpa [meets_soundQ D m h] using t
  have pick (u : RecordQ s) (mu : u ∈ rs) {z : VecD K (Dim s)} (m : memberQ D u.box z) : u.label = f z := by
    have h : S z := ⟨u,mu,m⟩
    have t := Classical.choose_spec h
    simp only [f,dite_eq_left h]
    exact eq _ _ mu t.1 m (member_hullQ D t.2)
  refine (pick a ma mx).trans ((path_componentD complete p f ?_).trans (pick b mb my).symm)
  rintro z ⟨u,mu,m⟩
  obtain ⟨r,hr,h⟩ := nearCellsQ D rs z
  refine ⟨BallD z r,⟨r,hr,fun _ t => t⟩,?_⟩
  rintro w hw ⟨v,mv,l⟩
  exact (pick v mv l).symm.trans ((eq _ _ mu mv m (h w hw v mv l)).symm.trans (pick u mu m))

theorem rootPathQ {rs : List (RecordQ s)} (ok : forestQ rs) (live : ∀ a ∈ rs, liveQ a.box = true)
    (a : RecordQ s) (ma : a ∈ rs) {x : VecD K (Dim s)} (mx : memberQ D a.box x) :
    ∃ b ∈ rootsQ rs, a.label = b.label ∧ PolyD (realizationQ D rs) x (centerQ D b.box) := by
  have center (b) (m : b ∈ rs) := centerQ_mem (K:=K) D (live b m)
  have sub (b) (m : b ∈ rs) (z : VecD K (Dim s)) (h : memberQ D b.box z) :
      realizationQ D rs z := ⟨b,m,h⟩
  have aux (k : Nat) (v : RecordQ s) (mv : v ∈ rs) (lt : v.depth < k) :
      ∃ b ∈ rootsQ rs, v.label = b.label ∧
        PolyD (realizationQ D rs) (centerQ (K:=K) D v.box) (centerQ D b.box) := by
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok v mv)).2
      simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      have cv := center v mv
      rcases h with e|⟨w,mw,⟨eq,small⟩,f⟩
      · exact ⟨v,List.mem_filter.mpr ⟨mv,by simp [e]⟩,rfl,
          cell_pathQ D (sub _ mv _ cv) (member_hullQ D cv) cv (sub _ mv)⟩
      obtain ⟨b,mb,t,p⟩ := ih w mw (by omega)
      refine ⟨b,mb,eq.symm.trans t,PolyD.join ?_ p⟩
      have cw := center w mw
      rcases f with f|f
      · exact cell_pathQ D (sub _ mv _ cv) (face_soundQ D cv f) cw (sub _ mw)
      · exact (cell_pathQ D (sub _ mw _ cw) (face_soundQ D cw f) cv (sub _ mv)).rev
  obtain ⟨b,m,e,p⟩ := aux (a.depth+1) a ma (by omega)
  exact ⟨b,m,e,(cell_pathQ D (sub _ ma _ mx) (member_hullQ D mx) (center a ma) (sub _ ma)).join p⟩

def distinctQ (rs : List (RecordQ s)) := decide (((rootsQ rs).map RecordQ.label).Nodup)
theorem componentsQ (complete : CompleteD K) {rs : List (RecordQ s)} (ok : forestQ rs)
    (live : ∀ a ∈ rs, liveQ a.box = true) (uniq : distinctQ rs) :
    ComponentsD (realizationQ (K:=K) D rs) (rootsQ rs).length := by
  have act (a) (m : a ∈ rootsQ rs) := (List.mem_filter.mp m).1
  refine ⟨(rootsQ rs).map (fun a => centerQ D a.box),?_,?_,?_,by simp⟩
  · intro x h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact ⟨a,act a m,centerQ_mem D (live a (act a m))⟩
  · rw [List.pairwise_map]
    have h : ((rootsQ rs).map RecordQ.label).Nodup := of_decide_eq_true uniq
    unfold List.Nodup at h
    rw [List.pairwise_map] at h
    exact h.imp_of_mem fun {a b} ma mb ne path => ne (colorQ D complete ok (act a ma) (act b mb)
      (centerQ_mem D (live a (act a ma))) (centerQ_mem D (live b (act b mb))) path)
  · rintro x ⟨a,m,h⟩
    obtain ⟨b,mb,_,p⟩ := rootPathQ D ok live a m h
    exact ⟨_,List.mem_map_of_mem mb,p⟩

def pinInQ (a : RecordQ s) (x : TickVector s) :=
  decide (∀ i, (a.box i).a = (a.box i).b ∧ x i = (a.box i).a ∨ (a.box i).a < x i ∧ x i < (a.box i).b)
theorem pinIn_iffQ {a : RecordQ s} {x : TickVector s} :
    pinInQ a x = true ↔ memberQ D a.box (lift (K:=K) D x) := by
  simp only [pinInQ,decide_eq_true_eq,memberQ,lift,emb_eqD (val_order D),emb_ltD (val_order D)]
def connectedQ (rs : List (RecordQ s)) (g : Scene s) :=
  rs.any fun a => pinInQ a g.p && rs.any fun b => pinInQ b g.b && a.label == b.label
theorem uniqueLabelQ {rs : List (RecordQ s)} (h : (rs.map RecordQ.label).Nodup)
    {u v : RecordQ s} (a : u ∈ rs) (b : v ∈ rs) (e : u.label = v.label) : u = v := by
  induction rs with
  | nil => simp at a
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with ea|ma <;> rcases List.mem_cons.mp b with eb|mb
    · exact ea.trans eb.symm
    · subst x;exact False.elim (h.1 (List.mem_map.mpr ⟨v,mb,e.symm⟩))
    · subst x;exact False.elim (h.1 (List.mem_map.mpr ⟨u,ma,e⟩))
    · exact ih h.2 ma mb
theorem connected_iffQ (complete : CompleteD K) {rs : List (RecordQ s)} (ok : forestQ rs)
    (live : ∀ a ∈ rs, liveQ a.box = true) (uniq : distinctQ rs) (g : Scene s) :
    connectedQ rs g = true ↔ PolyD (realizationQ D rs) (lift (K:=K) D g.p) (lift D g.b) := by
  simp only [connectedQ,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,pinIn_iffQ (K:=K) D]
  constructor
  · rintro ⟨a,ma,ha,b,mb,hb,e⟩
    obtain ⟨u,mu,f,p⟩ := rootPathQ D ok live a ma ha
    obtain ⟨v,mv,t,q⟩ := rootPathQ D ok live b mb hb
    have h : ((rootsQ rs).map RecordQ.label).Nodup := of_decide_eq_true uniq
    have eq : u = v := uniqueLabelQ h mu mv (f.symm.trans (e.trans t))
    subst v;exact p.join q.rev
  · intro path
    obtain ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩⟩ := endsMargin path
    exact ⟨a,ma,ha,b,mb,hb,colorQ D complete ok ma mb ha hb path⟩

structure QuotientQ (s : Stmt) where
  grid : Fin (Dim s) → List Int
  closedRows : List (RecordQ s)
  innerRows : List (RecordQ s)
  c0 : Nat
  t0 : Bool
  c1 : Nat
  t1 : Bool
def levelCheckQ (g : Scene s) (n : Int) (o : Bool) (grid : Fin (Dim s) → List Int)
    (rs : List (RecordQ s)) (count : Nat) (reach : Bool) :=
  let as := activeQ rs
  partitionQ D g n o grid rs && forestQ as && distinctQ as &&
    (rootsQ as).length == count && connectedQ as g == reach
def levelClaimQ (g : Scene s) (n : Int) (o : Bool) (count : Nat) (reach : Bool) (K : Type)
    [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] :=
  ComponentsD (erodedQ (K:=K) D g n o) count ∧
    (reach = true ↔ PolyD (erodedQ D g n o) (lift (K:=K) D g.p) (lift D g.b))
theorem levelCheck_soundQ (complete : CompleteD K) {g : Scene s} {n : Int} {o : Bool} {grid rs count reach}
    (hn : 0 ≤ valQ (K:=K) D n) (ok : levelCheckQ D g n o grid rs count reach) :
    levelClaimQ D g n o count reach K := by
  simp only [levelCheckQ,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨part,f⟩,u⟩,c⟩,t⟩ := ok
  obtain ⟨live,eq⟩ := partition_soundQ D hn part
  unfold levelClaimQ
  rw [eq,← c,← t]
  exact ⟨componentsQ D complete f live u,connected_iffQ D complete f live u g⟩

def checkQuotientQ (g : Scene s) (n : Int) (a : QuotientQ s) :=
  levelCheckQ D g n false a.grid a.closedRows a.c0 a.t0 &&
  levelCheckQ D g n true a.grid a.innerRows a.c1 a.t1
theorem eroded_quotient_sound (complete : CompleteD K) {g : Scene s} {n : Int} {a : QuotientQ s}
    (hn : 0 ≤ n) (ok : checkQuotientQ D g n a) :
    levelClaimQ D g n false a.c0 a.t0 K ∧ levelClaimQ D g n true a.c1 a.t1 K := by
  have pos := (emb_leD (val_order (K:=K) D) _ _).mpr hn
  rw [vzero] at pos
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨levelCheck_soundQ D complete pos p,levelCheck_soundQ D complete pos q⟩

def readRecordQ (s : Stmt) (t : String) : Option (RecordQ s) := do
  let [l,u,x,y,c,d] := t.splitOn ":" | none
  let lo ← vectorQ s l
  let hi ← vectorQ s u
  return ⟨fun i => ⟨lo i,hi i⟩,← vectorQ s x,← vectorQ s y,← c.toNat?,← d.toNat?⟩
def readQuotientQ (s : Stmt) (t : String) : Option (QuotientQ s) := do
  let ["quotient",counts,mesh,a,b] := (t.replace "\r" "").splitOn ";" | none
  let [c,u,k,v] ← (counts.splitOn ",").mapM String.toNat? | none
  guard (u ≤ 1 && v ≤ 1)
  let rows ← (mesh.splitOn "|").mapM fun r => if r == "_" then some [] else numbersQ r
  guard (rows.length == Dim s)
  let grid := rows.toArray
  return ⟨fun i => grid[i.val]!,← (splitQ a).mapM (readRecordQ s),← (splitQ b).mapM (readRecordQ s),
    c,u == 1,k,v == 1⟩
def verifyQuotientQ (file eps cert : String) : Bool :=
  match parseQ file eps with
  | some a => match readQ a.den eps,readQuotientQ a.stmt cert with
    | some n,some t => decide (0 ≤ n) && checkQuotientQ a.den a.scene n t
    | _,_ => false
  | _ => false
theorem quotient_cli_sound (complete : CompleteD K) {file eps cert : String} (ok : verifyQuotientQ file eps cert) :
    ∃ a n t, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
      readQuotientQ a.stmt cert = some t ∧ levelClaimQ a.den a.scene n false t.c0 t.t0 K ∧
      levelClaimQ a.den a.scene n true t.c1 t.t1 K := by
  unfold verifyQuotientQ at ok
  split at ok
  · rename_i a parsed
    split at ok
    · rename_i n t read rows
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨a,n,t,parsed,read,ok.1,rows,eroded_quotient_sound a.den complete ok.1 ok.2⟩
    · contradiction
  · contradiction
def verifyAllMargins (file eps cert : String) : Except String Unit :=
  if cert.startsWith "quotient;" then
    if verifyQuotientQ file eps cert then .ok () else .error "quotient"
  else verifyMarginCLI file eps cert

theorem verify_margin_cli_sound (complete : CompleteD K) {file eps cert : String}
    (ok : verifyAllMargins file eps cert = .ok ()) :
    ((∃ s n, parseAll statement file = .ok s ∧ s.pts.size = 2 ∧ readMargin eps = some n ∧
      0 ≤ n ∧ claimMargin s (dyadicD (K:=K) n) (cert.splitOn ";")) ∨
    (∃ a n, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
      claimQ a.den a.scene (valQ (K:=K) a.den n) (cert.splitOn ";"))) ∨
    (∃ a n t, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
      readQuotientQ a.stmt cert = some t ∧ levelClaimQ a.den a.scene n false t.c0 t.t0 K ∧
      levelClaimQ a.den a.scene n true t.c1 t.t1 K) := by
  unfold verifyAllMargins at ok
  split at ok
  · split at ok
    · exact .inr (quotient_cli_sound complete (by assumption))
    · contradiction
  · exact .inl (verify_margin_query_sound complete ok)
end RN

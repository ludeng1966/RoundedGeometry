import CriticalLayers

/-! External readback, with no imports of individual implementation files.
The only mathematical type classes describe ordered-field operations.
Completeness is explicit. Coordinates of both rounding stages are written out. -/
open Lean.Grind Std RN Wiring Unified Margin
open CriticalLayers CriticalLayers.Station
namespace Readback
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

def cube (x : VecD K d) (r : K) (y : VecD K d) :=
  ∀ i, x i-r ≤ y i ∧ y i ≤ x i+r

def openCube (x : VecD K d) (r : K) (y : VecD K d) :=
  ∀ i, x i-r < y i ∧ y i < x i+r

def closed (S : VecD K d → Prop) (r : K) (x : VecD K d) :=
  ∀ y, cube x r y → S y

def limit (S : VecD K d → Prop) (r : K) (x : VecD K d) :=
  ∀ y, openCube x r y → S y

def strict (S : VecD K d → Prop) (r : K) (x : VecD K d) :=
  ∀ y, cube x r y → ∃ δ, 0 < δ ∧ ∀ z, openCube y δ z → S z

def field (S : VecD K d → Prop) (c : VecD K d → K) :=
  ∀ x, 0 ≤ c x ∧ ∀ r, 0 < r → (limit S r x ↔ r ≤ c x)

def path (T : VecD K d → Prop) (p q : VecD K d) :=
  ∃ γ : K → VecD K d, γ 0 = p ∧ γ 1 = q ∧
    (∀ t, 0 ≤ t → t ≤ 1 → T (γ t)) ∧
    ∀ t, 0 ≤ t → t ≤ 1 → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
      ∀ u, 0 ≤ u → u ≤ 1 → t-δ < u → u < t+δ → openCube (γ t) ε (γ u)

def continuous (a b : K) (T : VecD K d → Prop) (R : K → VecD K d → VecD K d) :=
  ∀ u, a ≤ u → u ≤ b → ∀ x, T x → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ v, a ≤ v → v ≤ b → u-δ < v → v < u+δ →
      ∀ y, T y → openCube x δ y → openCube (R u x) ε (R v y)

def retracts (a b : K) (T C : VecD K d → Prop) (R : K → VecD K d → VecD K d) :=
  (∀ x, C x → T x) ∧ continuous a b T R ∧
  (∀ x, T x → R a x = x) ∧ (∀ x, T x → C (R b x)) ∧
  (∀ t, a ≤ t → t ≤ b → ∀ x, C x → R t x = x) ∧
  (∀ t, a ≤ t → t ≤ b → ∀ x, T x → T (R t x))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem unpack {a b : K} {T C : VecD K d → Prop} {R : K → VecD K d → VecD K d}
    (h : Strong a b T C R) : retracts a b T C R :=
  ⟨h.sub,h.joint,h.start,h.last,h.fixed,h.stay⟩

open Classical in
theorem direction_A (complete : CompleteD K) (dim : 0 < d) (S : VecD K d → Prop)
    (W : Fin d → List K) (a b : K)
    (bounded : ∃ l h : VecD K d, ∀ x, S x → ∀ i, l i ≤ x i ∧ x i ≤ h i)
    (grid : ∀ x y, (∀ i, ∀ w ∈ W i, (x i ≤ w ↔ y i ≤ w) ∧ (w ≤ x i ↔ w ≤ y i)) → S x → S y)
    (na : 0 ≤ a) (lt : a < b)
    (avoid : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, x < y → (y-x)/2 ≤ a ∨ b ≤ (y-x)/2) :
    ∃ (c : VecD K d → K) (R : K → VecD K d → VecD K d),
      field S c ∧ continuous a b (strict S a) R ∧
      (∀ T : VecD K d → Prop, (∀ x, T x → a < c x) → (∀ x, b ≤ c x → T x) →
        (∀ x y, T x → c x < c y → T y) → retracts a b T (limit S b) R) ∧
      (∀ x, a < c x → ∀ u v, a ≤ u → u ≤ v → v ≤ b →
        (v ≤ c x → R v x = x) ∧ c (R v x) = (if c x < v then v else c x) ∧
        R v (R u x) = R v x ∧ R u (R v x) = R v x ∧
        ∀ e, 0 ≤ e → (cube (R u x) e (R v x) ↔ c (R v x)-c (R u x) ≤ e)) ∧
      (∀ x, a < c x → c x < b → ∀ t, 0 ≤ t → t ≤ 1 → ∀ i,
        R (c x+t*(b-c x)) x i = x i+t*(R b x i-x i)) ∧
      (∀ x, a < c x → ∀ v, a < v → v ≤ b →
        let δ := (if c x < v then v else c x) - c x
        limit S v (R v x) ∧ 0 ≤ δ ∧ cube x δ (R v x) ∧
        ∀ z e, limit S v z → 0 ≤ e → cube x e z → δ ≤ e) ∧
      (∀ u, a < u → u ≤ b → ∀ x, limit S u x ↔ ∃ y, limit S b y ∧ cube x (b-u) y) ∧
      (∀ u, a ≤ u → u < b → ∀ x, strict S u x ↔ ∃ y, limit S b y ∧ openCube x (b-u) y) := by
  obtain ⟨c,R,h⟩ := quantitative_gap (S:=S) (W:=W) complete dim bounded grid ⟨na,lt,avoid⟩
  refine ⟨c,R,h.field,h.joint,fun T i j k => unpack (h.common T ⟨i,j,k⟩),?_,?_,
    h.nearest,h.closed,h.strict⟩
  · intro x m u v l o k
    have z := h.comp x m u v l o k
    have y := h.height x m v (by grind) k
    refine ⟨h.fixed x v,y,z.1,z.2,?_⟩
    intro e ne
    rw [y,h.height x m u l (by grind)]
    exact h.speed x m u v l o k e ne
  intro x m v t nt kt i
  exact congrFun (h.line x m v t nt kt) i

/-- Literal bounded nearest-even rank, including both midpoint ownership tests. -/
def rn (x : K) (i : Int) :=
  (-Int.ofNat (Rank.K binary32) ≤ i ∧ i ≤ Int.ofNat (Rank.K binary32)) ∧
  (RealAxis.wall (unitOf K binary32) binary32 (i-1) < x ∨
    RealAxis.wall (unitOf K binary32) binary32 (i-1) = x ∧ Rank.even binary32 i) ∧
  (x < RealAxis.wall (unitOf K binary32) binary32 i ∨
    x = RealAxis.wall (unitOf K binary32) binary32 i ∧ Rank.even binary32 i)

def value32 (K : Type) [Field K] (i : Int) := RealAxis.centre (unitOf K binary32) binary32 i

def passes (U : Program (d+1)) (x : VecD K (d+1)) :=
  (∀ i, ratLineD (U.lo i) ≤ x i ∧ x i ≤ ratLineD (U.hi i)) ∧
  ∃ v : VecD Int (d+1), (∀ i, rn (x i) (v i)) ∧
    ∃ w ∈ U.words, ∀ g ∈ w, ∃ j,
      rn (value32 K (v 0) + value32 K (v g.b)) j ∧ g.lo ≤ j ∧ j ≤ g.hi

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem raw_gate (U : Program (d+1)) (h : Station.Star U) :
    passes (K:=K) U = U.Region := by
  funext x
  apply propext
  have e : U.input = fun _ => binary32 := funext h.1
  unfold passes Program.Region
  rw [e]
  apply and_congr_right
  intro _
  refine exists_congr fun v => and_congr_right fun _ => exists_congr fun w =>
    and_congr_right fun mem => forall_congr' fun g => forall_congr' fun hg => ?_
  have a := (h.2 w mem).2.2 g hg
  unfold Unified.Gate.Pass
  rw [a.1,a.2.2.1]
  rfl

open Classical in
theorem direction_B (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    let m := n+n
    ∃ (lo hi : VecD Rat (m+1+1)) (pins : Fin n → VecD Rat (m+1+1)) (port : Fin (m+1+1))
      (make : Partition n → Program (m+1+1)) (c : VecD K (m+1+1) → K),
      (∀ i j, pins i = pins j → i=j) ∧
      (∀ a b, template port (make a) = template port (make b)) ∧
      ∀ a, let U := make a
           let S := passes (K:=K) U
           (∀ k, U.input k = binary32) ∧ U.lo = lo ∧ U.hi = hi ∧
           U.words.length = m+2*(n*n) ∧
           (∀ w ∈ U.words, w.length = m+1 ∧
             w.map Unified.Gate.b = (List.finRange (m+1)).map Fin.succ ∧
             ∀ g ∈ w, g.a=0 ∧ g.b≠0 ∧ g.output=binary32 ∧ Band.Good ⟨g.lo,g.hi⟩) ∧
           field S c ∧
           (∀ i, closed S 3 (embedPointD (pins i))) ∧
           (∀ r, 0 ≤ r →
             Components (closed S r)
                (if r < 5/2 then 1 else if r = 5/2 then n else if r ≤ 3 then m else 0) ∧
             Components (strict S r) (if r < 5/2 then 1 else if r < 3 then m else 0) ∧
             Components (if r=0 then S else limit S r)
                (if r ≤ 5/2 then 1 else if r ≤ 3 then m else 0)) ∧
           (∀ i j r, 0 ≤ r →
              (path (closed S r) (embedPointD (pins i)) (embedPointD (pins j)) ↔
               r ≤ 3 ∧ (i=j ∨ r < 5/2 ∨ r = 5/2 ∧ a.rel i j))) ∧
           ∀ i j, U.diagram.solve (pins i) (pins j) =
              if i=j then some (3,true) else some (5/2,decide (a.rel i j)) := by
  obtain ⟨lo,hi,pins,port,make,c,_,h⟩ := realize_partition complete n hn
  refine ⟨lo,hi,pins,port,make,c,fun _ _ => h.pin_injective,h.fixed,?_⟩
  intro a
  obtain ⟨star,size,l,u⟩ := h.shape a
  dsimp only
  rw [raw_gate _ star]
  exact ⟨star.1,l,u,size,star.2,h.common a,h.safe a,fun r n0 =>
    ⟨h.all_counts a .closed r n0,h.all_counts a .interior r n0,h.all_counts a .limit r n0⟩,
    h.spectrum a,h.answer a⟩

theorem forced (complete : CompleteD K) (S T U : VecD K d → Prop) (W : CutsD K d)
    (c : VecD K d → K) (f : field S c) (g : field T c) (h : field U c) (grid : OnGrid W U)
    (box : BoxBoundD U) (p q : VecD K d) (r : K) (pos : 0 < r)
    (slack_p : r < c p) (slack_q : r < c q)
    (win : path (closed S r) p q) (lose : ¬ path (closed T r) p q) :
    (∃ i, ∃ x ∈ W i, ∃ y ∈ W i, x < y ∧ (y-x)/2 = r) ∧
    ∀ t, 0 ≤ t → (path (closed S t) p q ↔ t ≤ r) ∧ (path (closed T t) p q ↔ t < r) := by
  have v := loss_location (S:=S) (T:=T) complete f g pos win lose h grid box
  exact ⟨Or.resolve_left (Or.resolve_left v (by grind)) (by grind),
    fun _ nt => endpoint_loss (S:=S) (T:=T) f g (by grind) win lose nt⟩


theorem ordinary (S U : VecD K d → Prop) (W : Fin d → List K)
    (c : VecD K d → K) (f : field S c) (g : field U c)
    (grid : ∀ x y, (∀ i, ∀ w ∈ W i, (x i ≤ w ↔ y i ≤ w) ∧ (w ≤ x i ↔ w ≤ y i)) → U x → U y)
    (p q : VecD K d) (r : K) (pos : 0 < r)
    (avoid : ¬∃ i, ∃ x ∈ W i, ∃ y ∈ W i, x < y ∧ (y-x)/2=r) :
    path (closed S r) p q ↔ closed S r p ∧ closed S r q ∧ path (fun x => r ≤ c x) p q :=
  regular_decoder (S:=S) (U:=U) (W:=W) pos avoid grid g f

open FiltrationCode

def readable (K : Type) [LE K] [LT K] [Field K] (n q : Nat) (all : Bool) :=
  ∃ read : ∀ d, (Fin n → VecD K d) → (VecD K d → K) → Fin q →
      {r : K // 0 ≤ r} → Fin n → Fin n → Prop,
  ∀ d (pins : Fin n → VecD K d) (c : VecD K d → K) (S : VecD K d → Prop),
    field S c → ∃ m, ∀ t : {r : K // 0 ≤ r}, ∀ i j, (all = true ∨ i ≠ j) →
      (read d pins c m t i j ↔ path (closed S t.val) (pins i) (pins j))

theorem simultaneous (complete : CompleteD K) (n q : Nat) :
    (readable K n q false ↔ bell n ≤ q) ∧
    (readable K n q true ↔ bell n * 2^n ≤ q) :=
  ⟨off_exact_all complete,full_exact complete⟩

open Classical in
theorem two_events (complete : CompleteD K) (n : Nat) (hn : 0 < n) :
    let N := Capacity.size n * 2
    ∃ (lo hi : VecD Rat (N+1+1)) (pins : Fin n → VecD Rat (N+1+1))
      (make : Partition n → (Fin n → Bool) → Program (N+1+1)) (c : VecD K (N+1+1) → K),
      (∀ i j, pins i = pins j → i=j) ∧
      (∀ a b a' b', SameTower K (make a b) (make a' b')) ∧
      ∀ a b, let U := make a b
             let S := passes (K:=K) U
             (∀ k, U.input k = binary32) ∧ U.lo = lo ∧ U.hi = hi ∧ U.words.length = N*N ∧
             (∀ w ∈ U.words, w.length = N+1 ∧
               w.map Unified.Gate.b = (List.finRange (N+1)).map Fin.succ ∧
               ∀ g ∈ w, g.a=0 ∧ g.b≠0 ∧ g.output=binary32 ∧ Band.Good ⟨g.lo,g.hi⟩) ∧
             field S c ∧
             (∀ r, 0 ≤ r →
               Components (closed S r)
                  (if r < 5/2 then 1 else if r = 5/2 then n else if r ≤ 3 then N else 0) ∧
               Components (strict S r) (if r < 5/2 then 1 else if r < 3 then N else 0) ∧
               Components (if r=0 then S else limit S r)
                  (if r ≤ 5/2 then 1 else if r ≤ 3 then N else 0)) ∧
             (∀ i j r, 0 ≤ r →
               (path (closed S r) (embedPointD (pins i)) (embedPointD (pins j)) ↔
                if i=j then r < 3 ∨ r = 3 ∧ b i = true
                else r < 5/2 ∨ r = 5/2 ∧ a.rel i j)) ∧
             ∀ i j, U.diagram.solve (pins i) (pins j) =
               if i=j then some (3,b i) else some (5/2,decide (a.rel i j)) := by
  obtain ⟨lo,hi,c,programs,tower,_⟩ := Roof.simultaneous complete n hn
  refine ⟨lo,hi,Roof.pins n,fun a b => Roof.make (a,b),c,
    fun _ _ => Roof.distinct complete,fun _ _ _ _ => tower _ _,?_⟩
  intro a b
  obtain ⟨star,size,l,u,f,num,reach,answer⟩ := programs (a,b)
  dsimp only
  rw [raw_gate _ star]
  exact ⟨star.1,l,u,size,star.2,f,fun r nr =>
    ⟨num .closed r nr,num .interior r nr,num .limit r nr⟩,fun i j r nr => reach r nr i j,answer⟩

def numeric (n q : Nat) (all : Bool) :=
  ∃ read : (Fin n → Fin n → Rat) → Fin q → Fin n → Fin n → Option (Rat × Bool),
    ∀ d, 0 < d → ∀ (P : Program d) (pins : Fin n → VecD Rat d),
      let T := fun i j => P.diagram.solve (pins i) (pins j)
      let H := fun i j => ((T i j).map Prod.fst).getD 0
      ∃ m, ∀ i j, (all = true ∨ i ≠ j) → read H m i j = T i j

theorem numeric_eq (n q : Nat) (all : Bool) : numeric n q all ↔ Solver.TableRecovery n q all := by
  have e (T : Solver.Table n) :
      (fun i j => ((T i j).map Prod.fst).getD 0) = Solver.heights T := by
    funext i j
    unfold Solver.heights
    cases T i j <;> rfl
  unfold numeric Solver.TableRecovery
  simp only [Solver.answers,e]
  rfl

theorem minimum_widths (complete : CompleteD K) (n k : Nat) :
    (numeric n (2^k) false ↔ Solver.offWidth n ≤ k) ∧
    (numeric n (2^k) true ↔ Solver.offWidth n + n ≤ k) := by
  rw [numeric_eq,numeric_eq]
  exact Solver.widths complete n k


/-- Compare the half-open and closed intervals, including the empty one. -/
def smaller (H : Fin n → Fin n → K) (B : Fin n → Fin n → Bool) (i j k l : Fin n) :=
  H i j < H k l ∨ H i j = H k l ∧ (B i j = true → B k l = true)

theorem realization (complete : CompleteD K) (H : Fin n → Fin n → K)
    (nonneg : ∀ i j, 0 ≤ H i j) :
    ∃ (lo hi : VecD K (n+1)) (W : CutsD K (n+1)) (p : Fin n → VecD K (n+1))
        (c : VecD K (n+1) → K) (build : (Fin n → Fin n → Bool) → VecD K (n+1) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      ∀ B, OnGrid W (build B) ∧
        (∀ x, build B x → ∀ v, lo v ≤ x v ∧ x v ≤ hi v) ∧ field (build B) c ∧
        ((∀ r, 0 ≤ r → ∀ i j, path (closed (build B) r) (p i) (p j) ↔
            r < H i j ∨ r = H i j ∧ B i j = true) ↔
          (∀ i j, smaller H B i j j i) ∧
          (∀ i j k, smaller H B i j i k ∨ smaller H B j k i k)) := by
  obtain ⟨lo,hi,W,p,c,b,injection,grid,rule⟩ := Profile.universal complete H nonneg
  refine ⟨lo,hi,W,p,c,b,injection,fun B => ⟨(grid B).1,(grid B).2.1,(grid B).2.2,?_⟩⟩
  exact (rule B).1.trans (Profile.tests_iff nonneg).symm

open FiltrationCode.Solver

theorem needed (complete : CompleteD K) (H : Fin n → Fin n → Rat)
    (h : Profile.checkHeight H = true) :
    ∃ (lo hi : VecD K (n+1)) (W : CutsD K (n+1)) (p : Fin n → VecD K (n+1))
        (c : VecD K (n+1) → K) (build : (Fin n → Fin n → Bool) → VecD K (n+1) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧ field (build B) c) ∧
      (∀ full t, t < Profile.messages H full →
        let T := Profile.readLocal H full t
        Exact (build (Profile.flagsOf T)) p T ∧ heights T = H ∧ Profile.sendLocal T full = t) ∧
      ∀ full k,
        ((∃ read : Fin (2^k) → K → Fin n → Fin n → Prop,
          ∀ B, Profile.Coherent (Profile.embed K H) B → ∃ m,
          ∀ r, 0 ≤ r → ∀ i j, (full=true ∨ i≠j) →
            (read m r i j ↔ path (closed (build B) r) (p i) (p j))) ↔
            width (Profile.messages H full) ≤ k) := by
  obtain ⟨lo,hi,W,p,c,b,inj,geom,_,vals,bound⟩ := Profile.complete_family complete H h
  exact ⟨lo,hi,W,p,c,b,inj,geom,vals,bound⟩

theorem local_round_trip (T : Fin n → Fin n → Option (Rat × Bool))
    (h : Profile.check T = true) (full : Bool) :
    let H := fun i j => ((T i j).map Prod.fst).getD 0
    let t := Profile.sendLocal T full
    t < Profile.messages H full ∧
      ∀ i j, (full=true ∨ i≠j) → Profile.readLocal H full t i j = T i j := by
  have e : (fun i j => ((T i j).map Prod.fst).getD 0) = heights T := by
    funext i j
    unfold heights
    cases T i j <;> rfl
  rw [e]
  exact Profile.local_codec h full


theorem synchronized (complete : CompleteD K) (H : Fin n → Fin n → Rat)
    (h : Profile.checkHeight H = true) :
    let d := width (Profile.messages H true) + (n+1)
    ∃ (lo hi : VecD K d) (W : CutsD K d) (p : Fin n → VecD K d)
        (c : VecD K d → K) (build : (Fin n → Fin n → Bool) → VecD K d → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧ field (build B) c) ∧
      (∀ B D, ∃ F : VecD K d → VecD K d, (∀ x, F (F x) = x) ∧
        (∀ x y r, cube (F x) r (F y) ↔ cube x r y) ∧
        (∀ x, c (F x) = c x) ∧
        (∀ x, build B x ↔ build D (F x)) ∧
        ∀ mode : Quotients.Mode, ∀ t x, mode.track (build B) t x ↔ mode.track (build D) t (F x)) ∧
      (∀ mode : Quotients.Mode, ∀ r : K, 0 ≤ r → ∃ N, ∀ B, Components (mode.track (build B) r) N) ∧
      (∀ T : Table n, heights T = H → (Exact (build (Profile.flagsOf T)) p T ↔ Profile.check T = true)) ∧
      ∀ full k, ((∃ read : Fin (2^k) → K → Fin n → Fin n → Prop,
          ∀ B, Profile.Coherent (Profile.embed K H) B → ∃ m,
          ∀ r, 0 ≤ r → ∀ i j, (full=true ∨ i≠j) →
            (read m r i j ↔ path (closed (build B) r) (p i) (p j))) ↔
            width (Profile.messages H full) ≤ k) := by
  obtain ⟨lo,hi,W,p,c,b,inj,geo,ren,num,valid,_,bound⟩ := Profile.numerical_tower complete H h
  refine ⟨lo,hi,W,p,c,b,inj,geo,?_,num,valid,bound⟩
  intro B D
  obtain ⟨F,u,v,w⟩ := ren B D
  exact ⟨F,u.left,u.closed,v,u.map,fun a t => (w a t).map⟩

end Readback

/-! Print full declarations for direct review and audit every wrapper. -/
#print Readback.cube
#print Readback.openCube
#print Readback.closed
#print Readback.limit
#print Readback.strict
#print Readback.field
#print Readback.path
#print Readback.continuous
#print Readback.retracts
#print Readback.unpack
#print Readback.direction_A
#print Readback.rn
#print Readback.value32
#print Readback.passes
#print Readback.raw_gate
#print Readback.direction_B
#print Readback.forced
#print Readback.ordinary
#print Readback.readable
#print Readback.simultaneous
#print Readback.two_events
#print Readback.numeric
#print Readback.numeric_eq
#print Readback.minimum_widths
#print CriticalLayers.JointOn
#print CriticalLayers.Layer
#print CriticalLayers.Strong
#print CriticalLayers.InclusionEquiv
#print CriticalLayers.FlowSpec
#print CriticalLayers.quantitative_gap
#print CriticalLayers.FlowSpec.chain
#print CriticalLayers.independent_chain
#print CriticalLayers.critical_equivalences
#print CriticalLayers.endpoint_from_labels
#print CriticalLayers.labels_report
#print CriticalLayers.motion_endpoint_joint
#print CriticalLayers.motion_to_endpoint_comp
#print CriticalLayers.endpoint_loss
#print CriticalLayers.loss_location
#print CriticalLayers.Clipping.distance_iff_thin_cells
#print CriticalLayers.Clipping.different_cube_touches_face
#print CriticalLayers.Station.horizontal
#print CriticalLayers.Station.vertical
#print CriticalLayers.Station.star_shape
#print CriticalLayers.Station.region_iff
#print CriticalLayers.Station.erosion_iff
#print CriticalLayers.Station.physical_erosion
#print CriticalLayers.Station.physical_path
#print CriticalLayers.Station.station_count
#print CriticalLayers.Station.counts
#print CriticalLayers.Station.Realization
#print CriticalLayers.Station.realize_partition
#print CriticalLayers.Station.Realization.forced_event
#print CriticalLayers.Station.Realization.unavoidable
#print CriticalLayers.Station.Six.opposite_answers
#print CriticalLayers.Station.Five.iso
#print CriticalLayers.Station.Five.diagram
#print CriticalLayers.Station.balanced_realization
#print CriticalLayers.Station.Bits.independent_bits
#print CriticalLayers.Station.Capacity.Universal
#print CriticalLayers.Station.Capacity.size
#print CriticalLayers.Station.Capacity.upper
#print CriticalLayers.Station.Capacity.lower
#print CriticalLayers.Station.Capacity.linear
#print CriticalLayers.Station.Capacity.linear_lower
#print CriticalLayers.Station.Capacity.harmonic
#print CriticalLayers.Station.enhanced
#print CriticalLayers.Station.CanRead
#print CriticalLayers.Station.enhanced_universality
#print CriticalLayers.Station.phase_realization
#print CriticalLayers.Station.Phase.observe
#print CriticalLayers.Station.Phase.exact_bits
#print CriticalLayers.Station.Graph.Skeleton
#print CriticalLayers.Station.Graph.station_graph_equiv
#print CriticalLayers.Station.Graph.incidence
#print CriticalLayers.Station.Graph.physical_graph
#print CriticalLayers.Station.Graph.contractible_above
#print CriticalLayers.Station.Simple.specification
#print CriticalLayers.regular_decoder
#print CriticalLayers.shared_model
#print CriticalLayers.collision_of_shared_pins
#print CriticalLayers.pin_table_decoder
#print CriticalLayers.Line.Exit.counterexample
#print CriticalLayers.Line.Puncture.no_limit
#print CriticalLayers.Line.Puncture.no_extension
#print CriticalLayers.Station.Graph.projection_lipschitz
#print CriticalLayers.FiltrationCode.Nested
#print CriticalLayers.FiltrationCode.pack
#print CriticalLayers.FiltrationCode.unpack
#print CriticalLayers.FiltrationCode.Nested.edge
#print CriticalLayers.FiltrationCode.Nested.decode
#print CriticalLayers.FiltrationCode.pack_injective
#print CriticalLayers.FiltrationCode.classes
#print CriticalLayers.FiltrationCode.nested
#print CriticalLayers.FiltrationCode.off_diagonal
#print CriticalLayers.FiltrationCode.all_radii
#print CriticalLayers.FiltrationCode.diagonal_flags
#print CriticalLayers.FiltrationCode.Recovery
#print CriticalLayers.FiltrationCode.off_exact_all
#print CriticalLayers.FiltrationCode.full_exact
#print CriticalLayers.FiltrationCode.exact_costs
#print CriticalLayers.Station.Roof.read_upper
#print CriticalLayers.Station.Roof.region
#print CriticalLayers.Station.Roof.window
#print CriticalLayers.Station.Roof.common
#print CriticalLayers.Station.Roof.pin_test
#print CriticalLayers.Station.Roof.matrix
#print CriticalLayers.Station.Roof.simultaneous
#print CriticalLayers.Station.Capacity.MarkedUniversal
#print CriticalLayers.Station.Capacity.marked_upper
#print CriticalLayers.Station.Capacity.marked_lower
#print CriticalLayers.FiltrationCode.Solver.height_unique
#print CriticalLayers.FiltrationCode.Solver.same_heights
#print CriticalLayers.FiltrationCode.Solver.encode
#print CriticalLayers.FiltrationCode.Solver.decode
#print CriticalLayers.FiltrationCode.Solver.canonical
#print CriticalLayers.FiltrationCode.Solver.interchange
#print CriticalLayers.FiltrationCode.Numbering.Growth
#print CriticalLayers.FiltrationCode.Numbering.ways_eq
#print CriticalLayers.FiltrationCode.Numbering.read_number
#print CriticalLayers.FiltrationCode.Numbering.write_number
#print CriticalLayers.FiltrationCode.Numbering.count_bell
#print CriticalLayers.FiltrationCode.Numbering.digits_correct
#print CriticalLayers.FiltrationCode.Numbering.labels_index
#print CriticalLayers.FiltrationCode.Numbering.index_labels
#print CriticalLayers.FiltrationCode.Numbering.packet_serial
#print CriticalLayers.FiltrationCode.Solver.transport
#print CriticalLayers.FiltrationCode.Solver.solver_codec
#print CriticalLayers.FiltrationCode.Solver.TableRecovery
#print CriticalLayers.FiltrationCode.Solver.table_exact
#print CriticalLayers.FiltrationCode.Solver.same_cost
#print CriticalLayers.FiltrationCode.Solver.widths
#print Readback.smaller
#print Readback.realization
#print Readback.needed
#print Readback.local_round_trip
#print CriticalLayers.Profile.space
#print CriticalLayers.Profile.Coherent
#print CriticalLayers.Profile.Realizes
#print CriticalLayers.Profile.pin_iff
#print CriticalLayers.Profile.path
#print CriticalLayers.Profile.necessary
#print CriticalLayers.Profile.common_field
#print CriticalLayers.Profile.universal
#print CriticalLayers.Profile.below
#print CriticalLayers.Profile.Tests
#print CriticalLayers.Profile.tests_iff
#print CriticalLayers.Profile.table_iff
#print CriticalLayers.Profile.check
#print CriticalLayers.Profile.check_iff
#print CriticalLayers.Profile.check_program
#print CriticalLayers.Profile.exact_test
#print CriticalLayers.Profile.checked_codec
#print CriticalLayers.Profile.Good.exists_bits
#print CriticalLayers.Profile.Selection
#print CriticalLayers.Profile.factor
#print CriticalLayers.Profile.Selection.capacity
#print CriticalLayers.Profile.events
#print CriticalLayers.Profile.children
#print CriticalLayers.Profile.optional
#print CriticalLayers.Profile.local_link
#print CriticalLayers.Profile.combine_separate
#print CriticalLayers.Profile.separate_combine
#print CriticalLayers.Profile.completion_count
#print CriticalLayers.Profile.query_iff
#print CriticalLayers.Profile.sharp
#print CriticalLayers.Profile.bound
#print CriticalLayers.Profile.factorDP_eq
#print CriticalLayers.Profile.messages
#print CriticalLayers.Profile.checked_height
#print CriticalLayers.Profile.embed_cost
#print CriticalLayers.Profile.local_correct
#print CriticalLayers.Profile.readWords_eq
#print CriticalLayers.Profile.round_trip
#print CriticalLayers.Profile.full_range
#print CriticalLayers.Profile.local_codec
#print CriticalLayers.Profile.local_inverse
#print CriticalLayers.Profile.local_program
#print CriticalLayers.Profile.adaptive
#print CriticalLayers.Profile.complete_family
#print Readback.synchronized
#print CriticalLayers.grid_count
#print CriticalLayers.track_count
#print CriticalLayers.Profile.Orthant.reflection
#print CriticalLayers.Profile.Orthant.region
#print CriticalLayers.Profile.Orthant.congruent
#print CriticalLayers.Profile.Orthant.common_interior
#print CriticalLayers.Profile.Orthant.lift_arc
#print CriticalLayers.Profile.Orthant.lower_arc
#print CriticalLayers.Profile.Orthant.Twin
#print CriticalLayers.Profile.Orthant.tower
#print CriticalLayers.Profile.Orthant.represents
#print CriticalLayers.Profile.Orthant.retrieve
#print CriticalLayers.Profile.Orthant.cover_iff
#print CriticalLayers.Profile.symmetric_sharp
#print CriticalLayers.Profile.numerical_tower

#print axioms Readback.cube
#print axioms Readback.openCube
#print axioms Readback.closed
#print axioms Readback.limit
#print axioms Readback.strict
#print axioms Readback.field
#print axioms Readback.path
#print axioms Readback.continuous
#print axioms Readback.retracts
#print axioms Readback.unpack
#print axioms Readback.direction_A
#print axioms Readback.rn
#print axioms Readback.value32
#print axioms Readback.passes
#print axioms Readback.raw_gate
#print axioms Readback.direction_B
#print axioms Readback.forced
#print axioms Readback.ordinary
#print axioms Readback.readable
#print axioms Readback.simultaneous
#print axioms Readback.two_events
#print axioms Readback.numeric
#print axioms Readback.numeric_eq
#print axioms Readback.minimum_widths
#print axioms Readback.smaller
#print axioms Readback.realization
#print axioms Readback.needed
#print axioms Readback.local_round_trip
#print axioms Readback.synchronized

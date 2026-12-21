import PhaseCompile

/-! Identify the implementation's aggregate label with the paper's
ordinary / exact stationary dichotomy, including sentinel ranks. -/
namespace Wiring.Phase.Guards
variable {F : Rank.Format} {A : Axis} {i j : Int}

def ordinary (F : Rank.Format) (A : Axis) (i : Int) := Free F A i i

def sameLabel (F : Rank.Format) (A : Axis) (i j : Int) :=
  i=j ∨ ordinary F A i ∧ ordinary F A j ∧ band F i = band F j

theorem ordinary_tag (h : ordinary F A i) : tag F A i = 7*band F i := by
  have flat (k : Int) (a : i-3 ≤ k) (b : k ≤ i+3) : shade F A k = band F i := by
    have := h.left; have := h.right
    rw [shade,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (h.all k a b).symm
  have := flat (i-3) (by omega) (by omega); have := flat (i-2) (by omega) (by omega)
  have := flat (i-1) (by omega) (by omega); have := flat i (by omega) (by omega)
  have := flat (i+1) (by omega) (by omega); have := flat (i+2) (by omega) (by omega)
  have := flat (i+3) (by omega) (by omega)
  unfold tag; omega

theorem tag_iff (l : A.a-1 ≤ i) (r : j ≤ A.b+1) (ord : i ≤ j) :
    tag F A i = tag F A j ↔ sameLabel F A i j := by
  constructor
  · intro h
    by_cases eq : i=j
    · exact .inl eq
    have a := collar l r (show i < j by omega) h
    have c := a.left; have d := a.right
    have b := a.all j (by omega) (by omega)
    exact .inr ⟨⟨c,by omega,fun t u v => a.all t u (by omega)⟩,
      ⟨by omega,d,fun t u v => b.symm.trans (a.all t (by omega) v)⟩,b⟩
  rintro (rfl|⟨a,b,m⟩)
  · rfl
  rw [ordinary_tag a,ordinary_tag b,m]

namespace Input
variable {g : Input} {a n t e : Nat} {c : Rule}

def freeRun (g : Input) (a n : Nat) :=
  g.block a = g.block (a+n) ∧
    (∀ c ∈ g.rules, sameLabel g.fmt c.axis (g.pos c (a+n)) (g.pos c a)) ∧
    (n>0 → ∀ m ∈ g.marks, m<a ∨ a+n<m)

theorem color_iff (g : Input) (c : Rule) (a n : Nat) :
    g.color c a = g.color c (a+n) ↔ sameLabel g.fmt c.axis (g.pos c (a+n)) (g.pos c a) :=
  eq_comm.trans (tag_iff (range g.fmt c (g.Y (a+n))).1 (range g.fmt c (g.Y a)).2
    (g.falling c (by omega)))

theorem score_iff (g : Input) (a n : Nat) :
    g.score a = g.score (a+n) ↔ g.freeRun a n := by
  constructor
  · intro h
    obtain ⟨b,t,p⟩ := (g.order (show a ≤ a+n by omega)).2 h
    refine ⟨b,fun c m => (color_iff ..).mp (t c m),?_⟩
    intro pos r m
    have v := p r m; unfold pin at v
    repeat' first | omega | split at v
  rintro ⟨b,t,p⟩
  have q : sum g.rules (g.change a) = sum g.rules (g.change (a+n)) := by
    unfold sum
    rw [List.map_congr_left (l:=g.rules) (f:=g.change a) (g:=g.change (a+n))
      (by intro c m; unfold change; rw [(color_iff ..).mpr (t c m)])]
  have r : sum g.marks (pin a) = sum g.marks (pin (a+n)) := by
    unfold sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro i m
    by_cases z : n=0
    · simp [z]
    have := p (by omega) _ m
    unfold pin
    repeat' first | omega | split
  unfold score
  rw [q,r,b]

def activeSpacing (g : Input) (a n d : Nat) :=
  level g.fmt (g.anchor a) < d ∧
  ∃ c ∈ g.rules, (∀ j, a ≤ j → j ≤ a+n →
    ordinary g.fmt c.axis (g.pos c j) ∧ g.scale c j = d) ∧
    ∃ j k, a ≤ j ∧ j ≤ k ∧ k ≤ a+n ∧ g.pos c j ≠ g.pos c k

theorem Clean.moving (h : g.Clean a n e) (m : c ∈ g.rules)
    (w : g.pos c a ≠ g.pos c (a+n)) (l : a ≤ t) (r : t ≤ a+n) :
    ordinary g.fmt c.axis (g.pos c t) := by
  have b := g.falling c (show a ≤ a+n by omega)
  have y := h.labels c m (a+n) (by omega) (by omega)
  have f := collar (range g.fmt c (g.Y (a+n))).1 (range g.fmt c (g.Y a)).2
    (show g.pos c (a+n) < g.pos c a by omega) y.symm
  change Free g.fmt c.axis (g.pos c (a+n)) (g.pos c a) at f
  have x := g.falling c l; have z := g.falling c r
  have := f.left; have := f.right
  exact ⟨by omega,by omega,fun i u v =>
    (f.all _ (by omega) (by omega)).symm.trans (f.all i (by omega) (by omega))⟩

theorem Clean.levels (h : g.Clean a n e) (d : Nat) :
    d ∈ g.levelsAt a n ↔ g.activeSpacing a n d := by
  rw [(active_levels ..).2.1]
  constructor
  · rintro ⟨c,m,v,l,rfl⟩
    exact ⟨l,c,m,fun j s t => ⟨h.moving m v s t,h.scale_eq m s t⟩,
      a,a+n,by omega,by omega,by omega,v⟩
  rintro ⟨l,c,m,v,j,k,x,y,z,b⟩
  have := g.falling c x; have := g.falling c y; have := g.falling c z
  exact ⟨c,m,by omega,l,(v (a+n) (by omega) (by omega)).2⟩

def maximal (g : Input) : Nat → Nat → List Run → Prop
  | _,_,[] => False
  | a,n,r::rs => r.start=a ∧ g.freeRun a r.seams ∧
      if r.next then r.seams < n ∧ ¬ g.freeRun a (r.seams+1) ∧
        g.maximal (a+r.seams+1) (n-r.seams-1) rs
      else r.seams=n ∧ rs=[]

theorem maximal_runs (g : Input) (n : Nat) : g.maximal 0 n (g.runs n) := by
  have aux (fuel a m : Nat) (b : g.score (a+m)<g.score a + fuel) :
      g.maximal a m (partitionBy g.score fuel a m) := by
    induction fuel generalizing a m with
    | zero =>
      have := (g.order (show a ≤ a+m by omega)).1
      omega
    | succ fuel ih =>
      let p := (seekBy g.score a m).1
      obtain ⟨l,_,eq,gt⟩ := seek_ok g.score (fun _ _ h => (g.order h).1) a m
      change p ≤ m at l
      change g.score a=g.score (a+p) at eq
      by_cases h : p<m
      · have u : g.score a < g.score (a+p+1) := gt h
        have y : g.score (a+p+1+(m-p-1)) < g.score (a+p+1) + fuel := by
          rw [show a+p+1+(m-p-1)=a+m by omega]; omega
        simp only [partitionBy,ite_eq_left (show (seekBy g.score a m).1 < m from h),
          maximal,↓reduceIte]
        refine ⟨trivial,(score_iff ..).mp eq,h,?_,ih _ _ y⟩
        intro x
        have := (g.score_iff a (p+1)).mpr x
        rw [← Nat.add_assoc] at this
        omega
      have v : (seekBy g.score a m).1=m := by unfold p at *; omega
      unfold p at eq; rw [v] at eq
      simp [partitionBy,v,maximal,(score_iff ..).mp eq]
  exact aux _ _ _ (by rw [Nat.zero_add]; have := g.score_bound n; omega)

theorem run_count_pos (g : Input) (n : Nat) : 0 < (g.runs n).length := by
  have h := g.maximal_runs n
  cases e : g.runs n with
  | nil => rw [e] at h; exact False.elim h
  | cons => simp

theorem stratification (g : Input) (n : Nat) :
    g.maximal 0 n (g.runs n) ∧
    (∀ r ∈ g.runs n, (g.levelsAt r.start r.seams).Nodup ∧
      ∀ d, d ∈ g.levelsAt r.start r.seams ↔ g.activeSpacing r.start r.seams d) ∧
    ∀ d, g.D n ≤ d ↔ ∀ r ∈ g.runs n, (g.levelsAt r.start r.seams).length ≤ d := by
  refine ⟨g.maximal_runs n,?_,fun d => g.height_iff _ d⟩
  intro r m
  have z := g.score_bound n
  obtain ⟨_,_,t⟩ := g.partition_ok g.score (fun _ _ h => (g.order h).1)
    (g.runBound n) 0 n (by rw [Nat.zero_add]; omega)
  exact ⟨(active_levels ..).1,(clean_of_equal (t r m).2.2).levels⟩

end Input
end Wiring.Phase.Guards

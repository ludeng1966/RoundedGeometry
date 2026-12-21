import SpanGraph
import RN32Proof.Flood

/-! Store each boundary relation as a finite list of pairs. A diagonal
entry represents a live port. Each closure is tabulated on the fixed
port alphabet, so list lengths cannot grow with the expanded span. -/
namespace Wiring.Phase.Slices
variable {X Y U V : Type} {a b : U} {S : X → Prop} {E : X → X → Prop}
variable {f : U → X} {R : List (U × U)}

def Full (L : List U) := ∀ u, u ∈ L

def table (L : List U) (p : U → U → Bool) :=
  L.flatMap fun u => (L.filter (p u)).map fun v => (u,v)

theorem table_iff {L : List U} (h : Full L) (p : U → U → Bool) :
    (a,b) ∈ table L p ↔ p a b := by
  simp [table,h a,h b]

theorem flat_limit {L : List U} {g : U → List V} {n : Nat}
    (h : ∀ u ∈ L, (g u).length ≤ n) :
    (L.flatMap g).length ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun i m => h _ (List.mem_cons_of_mem _ m)) (h a (by simp))

theorem table_size (L : List U) (p : U → U → Bool) :
    (table L p).length ≤ L.length * L.length := by
  apply flat_limit
  intro u _
  rw [List.length_map]
  exact List.length_filter_le _ _

structure Describes (R : List (U × U)) (f : U → X) (S : X → Prop) (E : X → X → Prop) : Prop where
  onto : ∀ x, S x → ∃ u, f u = x
  ends : ∀ x y, E x y → S x ∧ S y
  self : ∀ x, S x → E x x
  read : ∀ u v, (u,v) ∈ R ↔ E (f u) (f v)

theorem Describes.diag (h : Describes R f S E) (u : U) :
    (u,u) ∈ R ↔ S (f u) :=
  (h.read u u).trans ⟨fun t => (h.ends _ _ t).1,h.self _⟩

theorem Describes.walk (h : Describes R f S E) :
    Walk (fun u v => (u,v) ∈ R) (fun u => (u,u) ∈ R) a b ↔ Walk E S (f a) (f b) := by
  constructor
  · exact fun w => w.map f (fun u m => (h.diag _).mp m)
      fun u v hu hv m => .step ((h.diag _).mp hu) ((h.diag _).mp hv) ((h.read _ _).mp m)
  have lift {x y} (w : Walk E S x y) :
      ∀ u v, f u=x → f v=y → Walk (fun p q => (p,q) ∈ R) (fun p => (p,p) ∈ R) u v := by
    induction w with
    | point t =>
      rintro u v rfl e
      exact .step ((h.diag _).mpr t) ((h.diag _).mpr (e.symm ▸ t))
        ((h.read _ _).mpr (by rw [e]; exact h.self _ t))
    | step t g m =>
      rintro u v rfl rfl
      exact .step ((h.diag _).mpr t) ((h.diag _).mpr g) ((h.read _ _).mpr m)
    | rev _ ih => exact fun u v l r => (ih v u r l).rev
    | @join x y z p _ l r =>
      obtain ⟨m,e⟩ := h.onto y p.ends.2
      exact fun u v i j => (l u m i e).join (r m v e j)
  exact fun w => lift w _ _ rfl rfl

variable [DecidableEq U]

def active (L : List U) (R : List (U × U)) :=
  L.filter fun u => decide ((u,u) ∈ R)

def arc (R : List (U × U)) (u v : U) :=
  decide ((u,v) ∈ R ∨ (v,u) ∈ R)

def search (L : List U) (R : List (U × U)) (a : U) :=
  RN.Flood.visit (arc R) L.length [a] L

def saturate (L : List U) (R : List (U × U)) :=
  let nodes := active L R
  nodes.flatMap fun u =>
    let reached := search nodes R u
    (nodes.filter fun v => decide (v ∈ reached)).map fun v => (u,v)

theorem active_mem {L : List U} (h : Full L) :
    a ∈ active L R ↔ (a,a) ∈ R := by simp [active,h a]

theorem search_iff {L : List U} (h : Full L) (v : (a,a) ∈ R) :
    b ∈ search (active L R) R a ↔
      Walk (fun x y => (x,y) ∈ R) (fun x => (x,x) ∈ R) a b := by
  let T (x : U) := (x,x) ∈ R
  let E (x y : U) := (x,y) ∈ R
  let nodes := active L R
  let done := search nodes R a
  have next {x y} (m : Walk E T a x) (t : y ∈ nodes) (e : arc R x y) :
      Walk E T a y := by
    have k := (active_mem h).mp t
    rcases of_decide_eq_true e with d|d
    · exact m.join (.step m.ends.2 k d)
    exact m.join (.rev (.step k m.ends.2 d))
  obtain ⟨invariant,start,step⟩ := RN.Flood.visit_spec (arc R) (Walk E T a)
    nodes.length [a] nodes (Nat.le_refl _) (by simp; exact .point v)
    (fun _ m _ t e => next m t e)
  refine ⟨invariant b,?_⟩
  have all {x y} (w : Walk E T x y) : x ∈ done ↔ y ∈ done := by
    induction w with
    | point => exact Iff.rfl
    | step m n e =>
      exact ⟨fun u => step _ u _ ((active_mem h).mpr n) (decide_eq_true (.inl e)),
        fun u => step _ u _ ((active_mem h).mpr m) (decide_eq_true (.inr e))⟩
    | rev _ ih => exact ih.symm
    | join _ _ i j => exact i.trans j
  exact fun w => (all w).mp (start _ (by simp))

theorem saturate_iff {L : List U} (h : Full L) :
    (a,b) ∈ saturate L R ↔ Walk (fun x y => (x,y) ∈ R) (fun x => (x,x) ∈ R) a b := by
  constructor
  · intro m
    obtain ⟨u,r,p⟩ := List.mem_flatMap.mp m
    obtain ⟨v,q,e⟩ := List.mem_map.mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (search_iff h ((active_mem h).mp r)).mp (of_decide_eq_true (List.mem_filter.mp q).2)
  intro w
  exact List.mem_flatMap.mpr ⟨_,(active_mem h).mpr w.ends.1,
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨(active_mem h).mpr w.ends.2,
      decide_eq_true ((search_iff h w.ends.1).mpr w)⟩,rfl⟩⟩

theorem Describes.saturated (h : Describes R f S E) {L : List U} (all : Full L) :
    Describes (saturate L R) f S (Walk E S) :=
  ⟨h.onto,fun _ _ w => w.ends,fun _ t => .point t,fun _ _ => (saturate_iff all).trans h.walk⟩

theorem saturate_size (L : List U) (R : List (U × U)) :
    (saturate L R).length ≤ L.length * L.length := by
  have len : (active L R).length ≤ L.length := List.length_filter_le _ _
  apply Nat.le_trans _ (Nat.mul_le_mul len len)
  apply flat_limit
  intro u _
  rw [List.length_map]
  exact List.length_filter_le _ _

def leaders (R : List (U × U)) : List U → List U
  | [] => []
  | u::xs =>
    let rest := leaders R xs
    if rest.any fun v => decide ((u,v) ∈ R) then rest else u::rest

def measure (R : List (U × U)) (L : List U) := (leaders R L).length

theorem leaders_size (R : List (U × U)) (L : List U) :
    measure R L ≤ L.length := by
  unfold measure
  induction L with
  | nil => simp [leaders]
  | cons a l ih =>
    rw [leaders,List.length_cons]
    dsimp only
    split <;> (try simp only [List.length_cons]) <;> omega

theorem measure_ok {L : List U} (on : ∀ u, u ∈ L ↔ S (f u))
    (onto : ∀ x, S x → ∃ u, f u=x)
    (exactly : ∀ u v, (u,v) ∈ R ↔ E (f u) (f v))
    (refl : ∀ x, S x → E x x) : Count S E (measure R L) := by
  have aux (J : List U) (sub : J ⊆ L) :
      (leaders R J ⊆ J) ∧
      (∀ u ∈ J, ∃ v ∈ leaders R J, E (f u) (f v)) ∧
      (leaders R J).Pairwise (fun u v => ¬ E (f u) (f v)) := by
    induction J with
    | nil => simp [leaders]
    | cons u J ih =>
      obtain ⟨t,g,q⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [leaders]; dsimp only
      split
      · rename_i h
        obtain ⟨v,m,r⟩ := List.any_eq_true.mp h
        refine ⟨fun _ a => List.mem_cons_of_mem _ (t a),?_,q⟩
        intro x k
        rcases List.mem_cons.mp k with rfl|k
        · exact ⟨v,m,(exactly _ _).mp (of_decide_eq_true r)⟩
        exact g _ k
      rename_i h
      refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,q⟩⟩
      · intro x k
        exact List.mem_cons.mpr ((List.mem_cons.mp k).imp_right fun m => t m)
      · intro x k
        rcases List.mem_cons.mp k with rfl|k
        · exact ⟨x,by simp,refl _ ((on x).mp (sub (by simp)))⟩
        obtain ⟨v,m,r⟩ := g x k
        exact ⟨v,List.mem_cons_of_mem _ m,r⟩
      intro v m e
      exact h (List.any_eq_true.mpr ⟨v,m,decide_eq_true ((exactly _ _).mpr e)⟩)
  obtain ⟨sub,cov,sep⟩ := aux L (fun _ m => m)
  refine ⟨(leaders R L).map f,⟨?_,?_,List.pairwise_map.mpr sep⟩,List.length_map f⟩
  · intro x m
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp m
    exact (on _).mp (sub b)
  intro x m
  obtain ⟨u,rfl⟩ := onto x m
  obtain ⟨v,h,g⟩ := cov u ((on _).mpr m)
  exact ⟨_,List.mem_map_of_mem h,g⟩

theorem Describes.count {L : List U} (all : Full L) (h : Describes R f S E) :
    Count S E (measure R (active L R)) :=
  measure_ok (fun u => (active_mem all).trans (h.diag u)) h.onto h.read h.self

end Wiring.Phase.Slices

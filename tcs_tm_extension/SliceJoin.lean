import SliceCircuit

/-! The join executable acts on two small public relations and two
binary counts. The hidden surface is counted after saturation. -/
namespace Wiring.Phase.Slices
open Wiring.Summary
variable {R A B D : Type} {i j k : Nat}

structure State (R : Type) where
  links : List (Port R × Port R)
  closed : Nat

structure Valid (G : Net R) (i j : Nat) (u : State R) : Prop where
  ordered : i < j
  partition : Describes u.links (place i j) (G.pub i j) (G.part i j)
  count : Count (G.hidden i j) (Walk G.edge (G.span i j)) u.closed

def rename (g : A → B) (T : List (A × A)) := T.map fun p => (g p.1,g p.2)

theorem renamed {T : List (A × A)} {f : A → D} {z : B → D} {S : D → Prop}
    {E : D → D → Prop} {g : A → B} (spec : Describes T f S E)
    (e : ∀ u, z (g u) = f u) (inj : ∀ u v, z u=z v → u=v) (x y : B) :
    (x,y) ∈ rename g T ↔ E (z x) (z y) := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,m,w⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    rw [e,e]
    exact (spec.read _ _).mp m
  intro h
  obtain ⟨a,b⟩ := spec.ends _ _ h
  obtain ⟨u,r⟩ := spec.onto _ a
  obtain ⟨v,t⟩ := spec.onto _ b
  exact List.mem_map.mpr ⟨(u,v),(spec.read _ _).mpr (by rwa [r,t]),
    Prod.ext (inj _ _ ((e u).trans r)) (inj _ _ ((e v).trans t))⟩

def splice (p q : State R) :=
  rename (liftPort 0 1) p.links ++ rename (liftPort 1 2) q.links

def surface (G : Net R) (i j k : Nat) :=
  either (G.pub i j) (G.pub j k)

def across (G : Net R) (i j k : Nat) :=
  merge G.edge (G.span i j) (G.span j k) (G.pub i j) (G.pub j k)

def newly (G : Net R) (i j k : Nat) :=
  lost G.edge (G.span i j) (G.span j k) (G.pub i j) (G.pub j k) (G.pub i k)

variable {G : Net R} {p q : State R} {rows : List R}

theorem Valid.spliced (a : Valid G i j p) (b : Valid G j k q) :
    Describes (splice p q) (locate i j k) (surface G i j k)
      (fun x y => G.part i j x y ∨ G.part j k x y) := by
  have inj := locate_inj (R:=R) a.ordered b.ordered
  have l (u : Port R) : locate i j k (liftPort 0 1 u) = place i j u :=
    lift_eq i j k 0 1 u
  have r (u : Port R) : locate i j k (liftPort 1 2 u) = place j k u :=
    lift_eq i j k 1 2 u
  constructor
  · intro x m
    rcases m with m|m
    · obtain ⟨u,e⟩ := a.partition.onto _ m
      exact ⟨_,(l u).trans e⟩
    obtain ⟨u,e⟩ := b.partition.onto _ m
    exact ⟨_,(r u).trans e⟩
  · intro x y h
    rcases h with h|h
    · exact ⟨.inl h.1,.inl h.2.1⟩
    exact ⟨.inr h.1,.inr h.2.1⟩
  · intro x h
    exact Or.imp (a.partition.self x) (b.partition.self x) h
  intro x y
  rw [splice,List.mem_append,renamed a.partition l inj,renamed b.partition r inj]

variable [DecidableEq R]

def joined (rows : List R) (p q : State R) :=
  saturate (hubs rows) (splice p q)

def hide (rows : List R) (U : List (Hub R × Hub R)) :=
  (active (hubs rows) U).filter fun x =>
    !((ports rows).any fun y => decide ((x,liftPort 0 2 y) ∈ U))

def keep (rows : List R) (U : List (Hub R × Hub R)) :=
  table (ports rows) fun x y => decide ((liftPort 0 2 x,liftPort 0 2 y) ∈ U)

def glue (rows : List R) (p q : State R) : State R :=
  let U := joined rows p q
  ⟨keep rows U,p.closed+q.closed+measure U (hide rows U)⟩

theorem Valid.merged (all : Full rows) (a : Valid G i j p) (b : Valid G j k q) :
    Describes (joined rows p q) (locate i j k) (surface G i j k) (across G i j k) :=
  (a.spliced b).saturated (hubs_full all)

theorem hide_mem (all : Full rows) {U : List (Hub R × Hub R)}
    (h : Describes U (locate i j k) (surface G i j k) (across G i j k)) (x : Hub R) :
    x ∈ hide rows U ↔ newly G i j k (locate i j k x) := by
  have eq (y : Port R) : locate i j k (liftPort 0 2 y) = place i k y := lift_eq i j k 0 2 y
  rw [hide,List.mem_filter,active_mem (hubs_full all),h.diag]
  simp only [Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq,h.read,eq]
  constructor
  · rintro ⟨m,t⟩
    refine ⟨m,?_⟩
    intro y b
    obtain ⟨u,rfl⟩ := G.pub_onto _ _ _ b
    exact t u (ports_full all u)
  rintro ⟨m,t⟩
  refine ⟨m,?_⟩
  intro y _ w
  have v := (h.ends _ _ w).2
  have l : G.live (place i k y) := v.elim And.left And.left
  exact t _ ((G.place_pub i k y).mpr l) w

theorem hide_count (all : Full rows) {U : List (Hub R × Hub R)}
    (h : Describes U (locate i j k) (surface G i j k) (across G i j k)) :
    Count (newly G i j k) (across G i j k) (measure U (hide rows U)) :=
  measure_ok (hide_mem all h) (fun _ m => h.onto _ m.1) h.read (fun _ m => h.self _ m.1)

theorem Valid.glue_ok (all : Full rows) (a : Valid G i j p) (b : Valid G j k q) :
    Valid G i k (glue rows p q) := by
  have h := a.merged all b
  have l := Nat.le_of_lt a.ordered
  have r := Nat.le_of_lt b.ordered
  have u := Nat.le_trans l r
  have cut := G.cut l r
  refine ⟨Nat.lt_trans a.ordered b.ordered,
    ⟨G.pub_onto _ _,fun _ _ w => ⟨w.1,w.2.1⟩,fun _ m => ⟨m,m,.point (G.sub u m)⟩,?_⟩,?_⟩
  · intro x y
    have eq (t : Port R) : locate i j k (liftPort 0 2 t) = place i k t := lift_eq i j k 0 2 t
    change _ ∈ keep rows (joined rows p q) ↔ _
    rw [keep,table_iff (ports_full all),decide_eq_true_eq,h.read,eq,eq]
    constructor
    · intro w
      have m := h.ends _ _ w
      have inside {t : Port R} (e : surface G i j k (place i k t)) : G.pub i k (place i k t) :=
        (G.place_pub i k t).mpr (e.elim And.left And.left)
      have s := cut.sound w
      rw [G.union l r] at s
      exact ⟨inside m.1,inside m.2,s⟩
    rintro ⟨m,n,w⟩
    apply (cut.exact_merge (G.outer i j k _ m) (G.outer i j k _ n)).mpr
    rwa [G.union l r]
  have c := cut.merge_count (G.outer i j k) a.count b.count (hide_count all h)
  rw [G.union l r] at c
  exact c

def base (rows : List R) (test : Port R → Port R → Bool) : State R :=
  ⟨saturate (ports rows) (table (ports rows) test),0⟩

theorem base_ok (all : Full rows) (G : Net R) (i : Nat) (test : Port R → Port R → Bool)
    (read : ∀ u v, test u v ↔ G.live (place i (i+1) u) ∧ G.live (place i (i+1) v) ∧
      G.edge (place i (i+1) u) (place i (i+1) v)) :
    Valid G i (i+1) (base rows test) := by
  let S := G.pub i (i+1)
  let E (x y) := S x ∧ S y ∧ G.edge x y
  have a := ports_full all
  have spec : Describes (table (ports rows) test) (place i (i+1)) S E := by
    refine ⟨G.pub_onto _ _,fun _ _ h => ⟨h.1,h.2.1⟩,fun _ m => ⟨m,m,G.loop _ m.1⟩,?_⟩
    intro u v
    rw [table_iff a,read]
    simp only [E,S,G.place_pub]
  have e : G.span i (i+1) = S := G.small (by omega) (by omega)
  have p : G.part i (i+1) = Walk E S := by
    funext x y
    apply propext
    unfold Net.part pi
    rw [e]
    constructor
    · rintro ⟨_,_,w⟩
      exact w.refine fun _ _ u v t => .step u v ⟨u,v,t⟩
    intro w
    exact ⟨w.ends.1,w.ends.2,w.mono (fun _ m => m) (fun _ _ z => z.2.2)⟩
  refine ⟨Nat.lt_succ_self _,?_,?_⟩
  · rw [p]; exact spec.saturated a
  refine ⟨[],⟨by simp,?_,by simp⟩,rfl⟩
  intro x m
  exact False.elim (m.2 x (show S x by rw [← e]; exact m.1) (.point m.1))

def finalCount (rows : List R) (p : State R) :=
  p.closed + measure p.links (active (ports rows) p.links)

def finalReach (p : State R) : Bool := decide ((.inl false,.inl true) ∈ p.links)

theorem Valid.result (all : Full rows) (a : Valid G i j p) :
    Count (G.span i j) (Walk G.edge (G.span i j)) (finalCount rows p) ∧
    (finalReach p ↔ Walk G.edge (G.span i j) (.inl false) (.inl true)) := by
  refine ⟨G.root_count (Nat.le_of_lt a.ordered) a.count
    (a.partition.count (ports_full all)),?_⟩
  rw [finalReach,decide_eq_true_eq,a.partition.read]
  exact ⟨fun m => m.2.2,fun w => ⟨⟨w.ends.1.1,trivial⟩,⟨w.ends.2.1,trivial⟩,w⟩⟩

end Wiring.Phase.Slices

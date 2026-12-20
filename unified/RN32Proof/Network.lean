import RN32Proof.Representatives
namespace RN
structure Frame where
  es : List Edge
  closed : Nat
  deriving Inhabited

abbrev Region := Nat → Prop
def Trace (G : Graph) (A : Region) (W : Graph) : Prop :=
  (∀ i, incident W i ↔ incident G i ∧ A i) ∧
  (∀ i j, A i → A j → (Walk W i j ↔ Walk G i j))
def Exact (G : Graph) (A : Region) (f : Frame) : Prop :=
  Trace G A (relation f.es) ∧ ∃ xs, Basis G (hidden G A) xs ∧ xs.length = f.closed

def wires (es ports : List Nat) (c : Nat → Nat) : List Edge :=
  ports.flatMap fun i => if i ∈ es then
    (ports.filter fun j => c i == c j).map fun j => (i,j) else []
def contract (es : List Edge) (out : List Nat) (base : Nat) : Frame :=
  let table := paints es
  ⟨wires (vertices es) out (repaint table),base + (vanished es out).length⟩

theorem wire_spec (es : List Edge) (out : List Nat) (i j : Nat) :
    relation (wires (vertices es) out (colors es)) i j ↔
      i ∈ out ∧ j ∈ out ∧ incident (relation es) i ∧ Walk (relation es) i j := by
  simp only [relation,wires,List.mem_flatMap,← reach_walk,← color_exact,← vertex_iff]
  constructor
  · rintro ⟨k,h,e⟩
    split at e
    · simp at e; grind
    · simp at e
  · rintro ⟨a,b,c,d⟩
    exact ⟨i,a,by simp [c,b,d]⟩

theorem contract_trace (es : List Edge) (out : List Nat) (n : Nat) :
    Trace (relation es) (· ∈ out) (relation (contract es out n).es) := by
  constructor
  · intro i
    constructor
    · rintro ⟨j,h|h⟩
      · obtain ⟨a,_,b,_⟩ := (wire_spec _ _ i j).mp h
        exact ⟨b,a⟩
      · obtain ⟨_,a,b,w⟩ := (wire_spec _ _ j i).mp h
        exact ⟨(walk_incident w).mp b,a⟩
    · rintro ⟨a,b⟩
      exact ⟨i,.inl ((wire_spec es out i i).mpr ⟨b,b,a,.refl _⟩)⟩
  · intro i j a b
    constructor
    · exact fun w => walk_imp w (fun x y e => ((wire_spec es out x y).mp e).2.2.2)
    · intro w
      by_cases e : incident (relation es) i
      · exact .edge ((wire_spec es out i j).mpr ⟨a,b,e,w⟩)
      · have eq : i = j := by
          have h := (reach_walk _ _ _).mpr w (fun k => if k = i then 1 else 0) (by
            intro x y xy
            have u : x ≠ i := by rintro rfl; exact e ⟨y,.inl xy⟩
            have v : y ≠ i := by rintro rfl; exact e ⟨x,.inr xy⟩
            simp [u,v])
          simpa [eq_comm] using h
        subst j; exact .refl _

theorem base_exact (es : List Edge) (out : List Nat) :
    Exact (relation es) (· ∈ out) (contract es out 0) :=
  ⟨contract_trace _ _ _,_,vanished_basis _ _,(Nat.zero_add _).symm⟩

theorem support_walk {G : Graph} {x y : Nat} (w : Walk G x y) :
    x = y ∨ incident G x ∧ incident G y := by
  induction w with
  | refl => exact .inl rfl
  | edge e => exact .inr ⟨⟨_,.inl e⟩,⟨_,.inr e⟩⟩
  | symm _ ih => grind
  | trans _ _ a b => grind

theorem restrict_trace {G W : Graph} {A S : Region} (tr : Trace G A W)
    (fit : ∀ i, incident G i → (S i ↔ A i)) :
    (∀ i j, W i j → Walk (boundaryG G S) i j) ∧
    (∀ i j, boundaryG G S i j → Walk W i j) := by
  constructor
  · intro i j e
    obtain ⟨x,a⟩ := (tr.1 i).mp ⟨j,.inl e⟩
    obtain ⟨y,b⟩ := (tr.1 j).mp ⟨i,.inr e⟩
    exact .edge ⟨(fit _ x).mpr a,(fit _ y).mpr b,(tr.2 i j a b).mp (.edge e)⟩
  · rintro i j ⟨a,b,w⟩
    rcases support_walk w with e|⟨x,y⟩
    · subst j; exact .refl _
    exact (tr.2 i j ((fit _ x).mp a) ((fit _ y).mp b)).mpr w

theorem in_union (L R : Graph) (i : Nat) :
    incident (unionG L R) i ↔ incident L i ∨ incident R i := by
  unfold incident unionG; grind

theorem union_walk {L R U V : Graph}
    (l : ∀ i j, L i j → Walk U i j) (r : ∀ i j, R i j → Walk V i j)
    {i j} (w : Walk (unionG L R) i j) : Walk (unionG U V) i j := by
  apply walk_imp w
  rintro x y (a|a)
  · exact walk_imp (l _ _ a) fun _ _ e => .edge (.inl e)
  · exact walk_imp (r _ _ a) fun _ _ e => .edge (.inr e)

structure Interface (L R : Graph) (A B O : Region) : Prop where
  common : ∀ i, incident L i → incident R i → A i ∧ B i
  left : ∀ i, incident L i → O i → A i
  right : ∀ i, incident R i → O i → B i

def combine (l r : Frame) (out : List Nat) := contract (l.es ++ r.es) out (l.closed+r.closed)

theorem combine_exact {L R : Graph} {A B : Region} {l r : Frame} (out : List Nat)
    (a : Exact L A l) (b : Exact R B r) (gl : Interface L R A B (· ∈ out)) :
    Exact (unionG L R) (· ∈ out) (combine l r out) := by
  let U := unionG L R
  let W := relation (l.es ++ r.es)
  let S := incident W
  let O := fun i => i ∈ out ∧ incident U i
  have eq : W = unionG (relation l.es) (relation r.es) := by
    funext i j; simp [W,relation,unionG]
  have mem (i) : S i ↔ (incident L i ∧ A i) ∨ (incident R i ∧ B i) := by
    unfold S; rw [eq,in_union,a.1.1,b.1.1]
  have fitL (i) (h : incident L i) : S i ↔ A i := by
    rw [mem]; have := gl.common i h; grind
  have fitR (i) (h : incident R i) : S i ↔ B i := by
    rw [mem]; have := gl.common i; grind
  have sep : Sep L R S := fun i x y => (fitL i x).mpr (gl.common i x y).1
  have act (i) (h : S i) : incident U i := by
    rw [in_union]; rw [mem] at h; grind
  have outer (i) (h : O i) : S i := by
    rcases (in_union L R i).mp h.2 with x|x
    · exact (fitL i x).mpr (gl.left _ x h.1)
    · exact (fitR i x).mpr (gl.right _ x h.1)
  have tL := restrict_trace a.1 fitL
  have tR := restrict_trace b.1 fitR
  have seam (i j) : Walk W i j ↔ Walk (seamGraph L R S) i j := by
    rw [eq]; exact ⟨union_walk tL.1 tR.1,union_walk tL.2 tR.2⟩
  have path (i j) (u : S i) (v : S j) : Walk W i j ↔ Walk U i j :=
    (seam i j).trans (separator_glue sep u v).symm
  constructor
  · unfold combine
    have t := contract_trace (l.es ++ r.es) out (l.closed+r.closed)
    constructor
    · intro i; rw [t.1]
      exact ⟨fun ⟨s,o⟩ => ⟨act i s,o⟩,fun ⟨h,o⟩ => ⟨outer i ⟨o,h⟩,o⟩⟩
    · intro i j hi hj
      rw [t.2 _ _ hi hj]
      constructor
      · intro w
        rcases support_walk w with e|⟨x,y⟩
        · subst j; exact .refl _
        exact (path i j x y).mp w
      · intro w
        rcases support_walk w with e|⟨x,y⟩
        · subst j; exact .refl _
        exact (path i j (outer _ ⟨hi,x⟩) (outer _ ⟨hj,y⟩)).mpr w
  · obtain ⟨xs,xsB,xlen⟩ := a.2
    obtain ⟨ys,ysB,ylen⟩ := b.2
    have changeP (G : Graph) (P Q : Region) (f : ∀ i, incident G i → (P i ↔ Q i)) :
        hidden G P = hidden G Q := by
      funext i; apply propext
      unfold hidden
      constructor
      · exact fun ⟨x,h⟩ => ⟨x,fun j q w => h j ((f j ((walk_incident w).mp x)).mpr q) w⟩
      · exact fun ⟨x,h⟩ => ⟨x,fun j p w => h j ((f j ((walk_incident w).mp x)).mp p) w⟩
    have X : Basis L (hidden L S) xs := by rw [changeP L S A fitL]; exact xsB
    have Y : Basis R (hidden R S) ys := by rw [changeP R S B fitR]; exact ysB
    let zs := vanished (l.es ++ r.es) out
    have z : Basis W (hidden W (· ∈ out)) zs := vanished_basis _ _
    have Z : Basis (seamGraph L R S) (lost L R S O) zs := by
      constructor
      · intro i hi
        have v := z.valid i hi
        exact ⟨v.1,fun j o w => v.2 j o.1 ((seam i j).mpr w)⟩
      · exact z.separate.imp (fun h w => h ((seam _ _).mpr w))
      · intro i h
        have v : hidden W (· ∈ out) i := ⟨h.1,fun j o w =>
          h.2 j ⟨o,act _ ((walk_incident w).mp h.1)⟩ ((seam _ _).mp w)⟩
        obtain ⟨x,m,w⟩ := z.cover i v
        exact ⟨x,m,(seam _ _).mp w⟩
    refine ⟨xs++ys++zs,?_,?_⟩
    · rw [changeP U (· ∈ out) O (by intro i h; simp [O,h])]
      exact closed_basis sep outer act X Y Z
    · simp [combine,contract,xlen,ylen,zs,Nat.add_assoc]
end RN

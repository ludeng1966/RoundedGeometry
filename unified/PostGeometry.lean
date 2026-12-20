import ArrayLayout
namespace Wiring
variable {f : Formula} {L : Layout f} {p q : Post} {b c : Bridge} {x y r s : Int} {j k a i : Nat}

theorem Layout.mono (L : Layout f) (jk : j ≤ k) (u : k ≤ f.n) : L.col k ≤ L.col j := by
  by_cases h : j = k
  · subst j; omega
  have := L.order j k (by omega) u; omega

theorem Layout.bounds (L : Layout f) (v : j ≤ f.n) :
    L.farR+2 ≤ L.col j ∧ L.col j ≤ L.col 0 ∧ L.col j + 2 ≤ L.retL := by
  have := L.mono v (by omega)
  have := L.mono (j:=0) (by omega) v
  have := L.gap
  have := L.near
  have := L.space
  omega

theorem station_size {a : Port} (v : ValidPost f (.station j a)) :
    0 ≤ Port.lo f j a ∧ Port.lo f j a + 8 ≤ Port.hi f j a ∧ Port.hi f j a ≤ H f := by
  cases a <;> simp [ValidPost,Port.lo,Port.hi,t,H] at v ⊢ <;> omega

theorem station_sep {a b : Port} (va : ValidPost f (.station j a))
    (vb : ValidPost f (.station j b))
    (a1 : Port.lo f j a ≤ r) (a2 : r ≤ Port.hi f j a)
    (b1 : Port.lo f j b ≤ s) (b2 : s ≤ Port.hi f j b)
    (ne : Next r s) : a = b := by
  cases a <;> cases b <;> simp [ValidPost,Port.lo,Port.hi,t,H,Next] at * <;> omega

theorem ValidPost.bounds (h : ValidPost f p) :
    bottom f ≤ low f p ∧ low f p ≤ high f p ∧ high f p ≤ H f := by
  have := f.pairs
  have := f.even
  cases p with
  | station j a =>
    have := station_size h
    simp only [low,high,bottom]; omega
  | back => simp only [low,high,bottom,H]; omega
  | clause c b =>
    simp only [ValidPost,low,high,row,H,bottom,seam,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    split <;> split <;> omega

theorem ValidPost.width (h : ValidPost f p) (L : Layout f) :
    L.farL ≤ left L p ∧ left L p ≤ right L p ∧ right L p ≤ L.retR := by
  have := L.bounds (j:=0) (by omega)
  have := L.far; have := L.near; have := L.space; have := L.ret
  cases p with
  | station j a =>
    have := L.bounds h.1
    simp only [left,right]; omega
  | clause c b => cases b <;> simp only [left,right] <;> omega
  | back => simp only [left,right]; omega

theorem ValidBridge.span (h : ValidBridge f b) (L : Layout f) : west L b < east L b := by
  have := L.bounds (j:=0) (by omega)
  have := L.space
  cases b with
  | wire j g =>
    have := L.order j (j+1) (by omega) h.1
    simp only [west,east,bridgeLeft,bridgeRight,left,right]; omega
  | lane | top | bottom => simp only [west,east,bridgeLeft,bridgeRight,left,right]; omega

theorem ValidBridge.ends (h : ValidBridge f b) (L : Layout f) :
    InPost L (bridgeLeft f b) (west L b) (height f b) ∧
    InPost L (bridgeRight b) (east L b) (height f b) := by
  have := f.pairs
  have := L.far
  have := L.near
  have := L.ret
  cases b with
  | wire j g =>
    cases g <;> simp [InPost,west,east,bridgeLeft,bridgeRight,ValidBridge,ValidPost,Gate.parent,
      Gate.child,Gate.height,height,left,right,low,high,Port.lo,Port.hi,t,H] at h ⊢ <;> grind
  | lane c i =>
    simp only [InPost,west,east,bridgeLeft,bridgeRight,ValidBridge,ValidPost,height,left,right,
      low,high,row] at h ⊢
    grind
  | top =>
    simp [InPost,west,east,bridgeLeft,bridgeRight,ValidPost,height,left,right,low,high,Port.lo,
      Port.hi,t,H,bottom]
    omega
  | bottom =>
    simp only [InPost,west,east,bridgeLeft,bridgeRight,ValidPost,height,left,right,low,high,
      H,bottom,row]
    grind

/-- Exactly two kinds of contact between different posts: the feed and
the one-sided alternating seam. -/
def Joins (f : Formula) (p q : Post) :=
  (p = .station 0 .low ∧ q = .clause 0 false) ∨
  ∃ c b, p = .clause c b ∧ q = .clause (c+1) b ∧ seam f c b = true

def Mates (f : Formula) (p q : Post) := p = q ∨ Joins f p q ∨ Joins f q p

theorem Mates.flip (h : Mates f p q) : Mates f q p := h.elim (fun e => .inl e.symm) (fun v => .inr v.symm)

theorem Mates.overlap (h : Mates f p q) (L : Layout f)
    (a : InPost L p x r) (d : InPost L q y s) : InPost L p y r ∨ InPost L q x s := by
  have atP (w : left L p ≤ y) (e : y ≤ right L p) : InPost L p y r :=
    ⟨a.1,w,e,a.2.2.2⟩
  have atQ (w : left L q ≤ x) (e : x ≤ right L q) : InPost L q x s :=
    ⟨d.1,w,e,d.2.2.2⟩
  have := L.near
  rcases h with rfl|(⟨rfl,rfl⟩|⟨c,b,rfl,rfl,_⟩)|(⟨rfl,rfl⟩|⟨c,b,rfl,rfl,_⟩)
  · exact .inl (atP d.2.1 d.2.2.1)
  · simp only [InPost,left,right] at a
    exact .inr (atQ (by simp only [left]; omega) (by simp only [right]; omega))
  · cases b <;> exact .inl (atP d.2.1 d.2.2.1)
  · simp only [InPost,left,right] at d
    exact .inl (atP (by simp only [left]; omega) (by simp only [right]; omega))
  · cases b <;> exact .inl (atP d.2.1 d.2.2.1)

end Wiring

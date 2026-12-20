import RN32Proof.Samples

open Lean.Grind Std
namespace RN.PL
variable {K I : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {L : List I} {f g h : I → K} {x y : K}

/-- Two finite labelled cut systems have the same weak order. In particular
ties must stay ties. Labels can be repeated. -/
def Agree (L : List I) (f g : I → K) :=
  ∀ i ∈ L, ∀ j ∈ L, (f i ≤ f j ↔ g i ≤ g j)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem Agree.refl (L : List I) (f : I → K) : Agree L f f := fun _ _ _ _ => Iff.rfl

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem Agree.symm (a : Agree L f g) : Agree L g f := fun i l j k => (a i l j k).symm

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem Agree.trans (a : Agree L f g) (b : Agree L g h) : Agree L f h :=
  fun i l j k => (a i l j k).trans (b i l j k)

inductive Key (I K : Type) where
  | lone (t : K)
  | hit (i : I)
  | left (i : I) (t : K)
  | right (i : I) (t : K)
  | gap (i j : I) (t : K)

/-- A normalized location on one axis. Tails use translations, open gaps
use affine interpolation. A cut belongs to its own zero-dimensional band. -/
def atKey (f : I → K) : Key I K → K
  | .lone t => t
  | .hit i => f i
  | .left i t | .right i t => f i+t
  | .gap i j t => f i+t*(f j-f i)

def Valid (L : List I) (f : I → K) : Key I K → Prop
  | .lone _ => L = []
  | .hit i => i ∈ L
  | .left i t => i ∈ L ∧ t < 0 ∧ ∀ j ∈ L, f i ≤ f j
  | .right i t => i ∈ L ∧ 0 < t ∧ ∀ j ∈ L, f j ≤ f i
  | .gap i j t => i ∈ L ∧ j ∈ L ∧ f i < f j ∧ 0 < t ∧ t < 1 ∧
      ∀ a ∈ L, f a ≤ f i ∨ f j ≤ f a

theorem Agree.carry (a : Agree L f g) {k : Key I K} (v : Valid L f k) : Valid L g k := by
  cases k with
  | lone => exact v
  | hit => exact v
  | left i t =>
    obtain ⟨hi,ht,m⟩ := v
    exact ⟨hi,ht,fun j hj => (a i hi j hj).mp (m j hj)⟩
  | right i t =>
    obtain ⟨hi,ht,m⟩ := v
    exact ⟨hi,ht,fun j hj => (a j hj i hi).mp (m j hj)⟩
  | gap i j t =>
    obtain ⟨hi,hj,lt,l,u,m⟩ := v
    have := a j hj i hi
    exact ⟨hi,hj,by grind,l,u,fun k hk =>
      (m k hk).imp (a k hk i hi).mp (a j hj k hk).mp⟩

theorem scaled_gap {a b t : K} (ab : a < b) (l : 0 < t) (u : t < 1) :
    a < a+t*(b-a) ∧ a+t*(b-a) < b := by
  have p := OrderedRing.mul_pos l (show 0 < b-a by grind)
  have q := OrderedRing.mul_pos (show 0 < 1-t by grind) (show 0 < b-a by grind)
  rw [subMulD,Semiring.one_mul] at q
  grind

theorem encode (L : List I) (f : I → K) (x : K) :
    ∃ k, Valid L f k ∧ atKey f k = x := by
  by_cases hit : ∃ i ∈ L, f i = x
  · obtain ⟨i,hi,e⟩ := hit
    exact ⟨.hit i,hi,e⟩
  have diff (i) (hi : i ∈ L) : f i ≠ x := fun e => hit ⟨i,hi,e⟩
  have bot := listBoundsD L (fun i => f i < x) f (by grind) (by grind) (by grind)
  have top := listBoundsD L (fun i => x < f i) (fun i => -f i) (by grind) (by grind) (by grind)
  rcases bot with n|⟨i,hi,lo,b⟩
  · rcases top with m|⟨j,hj,up,t⟩
    · refine ⟨.lone x,?_,rfl⟩
      unfold Valid
      cases L with
      | nil => rfl
      | cons i L =>
        have hi : i ∈ i::L := by simp
        have := n i hi; have := m i hi; have := diff i hi; grind
    refine ⟨.left j (x-f j),⟨hj,by grind,?_⟩,by unfold atKey; grind⟩
    intro k hk
    have := n k hk; have := t k hk; have := diff k hk; grind
  rcases top with m|⟨j,hj,up,t⟩
  · refine ⟨.right i (x-f i),⟨hi,by grind,?_⟩,by unfold atKey; grind⟩
    intro k hk
    have := m k hk; have := b k hk; have := diff k hk; grind
  let u := (x-f i)/(f j-f i)
  have pos : 0 < f j - f i := by grind
  have e : u*(f j-f i) = x-f i := Field.div_mul_cancel (by grind)
  have p : 0 < u := by
    have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos).mp
      (show 0*(f j-f i) < u*(f j-f i) by rw [e,Semiring.zero_mul]; grind)
    exact this
  have q : u < 1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos).mp
    (show u*(f j-f i) < 1*(f j-f i) by rw [e,Semiring.one_mul]; grind)
  refine ⟨.gap i j u,⟨hi,hj,by grind,p,q,?_⟩,by unfold atKey; grind⟩
  intro k hk
  have := b k hk; have := t k hk; have := diff k hk; grind

theorem Agree.compare (a : Agree L f g) {k : Key I K} (v : Valid L f k)
    (b : I) (hb : b ∈ L) :
    (atKey f k ≤ f b ↔ atKey g k ≤ g b) ∧ (f b ≤ atKey f k ↔ g b ≤ atKey g k) := by
  have z := a.carry v
  cases k with
  | lone => unfold Valid at v; simp [v] at hb
  | hit i => exact ⟨a i v b hb,a b hb i v⟩
  | left i t =>
    obtain ⟨hi,ht,m⟩ := v
    have := m b hb; have := z.2.2 b hb
    unfold atKey; grind
  | right i t =>
    obtain ⟨hi,ht,m⟩ := v
    have := m b hb; have := z.2.2 b hb
    unfold atKey; grind
  | gap i j t =>
    obtain ⟨hi,hj,lt,l,u,m⟩ := v
    have := scaled_gap lt l u
    have := scaled_gap z.2.2.1 l u
    have := m b hb; have := a b hb i hi; have := a j hj b hb
    unfold atKey; grind

end RN.PL

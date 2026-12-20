namespace RigidFiber

-- One unit here is 1/(2D). Odd codes represent open D-cells.
def spacing (d : Int) (z : Int) : Nat → Int
| 0 => d
| k+1 => if z < d*16777216 then d else spacing (2*d) z k

theorem sandwich (d a b c : Int) (k : Nat) (hd : 0 < d)
    (l : a ≤ b) (r : b ≤ c) :
    spacing d a k ≤ spacing d b k ∧ spacing d b k ≤ spacing d c k ∧ d ≤ spacing d a k := by
  induction k generalizing d with
  | zero => simp [spacing]
  | succ k ih =>
    obtain ⟨h,i,j⟩ := ih (2*d) (by omega)
    simp only [spacing]
    split <;> split <;> split <;> omega

structure Spec where
  unit : Int
  len : Int
  anchor : Int
  words : List (List (Int × Int × Int))

def mag (a : Int) := max a (-a)
def grid (s : Spec) (z : Int) := spacing s.unit (mag z) 253
def limit (s : Spec) := s.unit * 2^277
def part (z h : Int) := ((z+3*(h/2)-1)/(2*h) + (z+h/2)/(2*h))*h
def rn (s : Spec) (z : Int) := part z (grid s z)
def Phi (s : Spec) (u : Int) := fun t : Int => rn s (t+u) - rn s (s.anchor+u)
def P_S (s : Spec) (f : Int → Int) : Bool :=
  s.words.any fun w => w.all fun (t,l,h) =>
    let y := rn s (f t)
    l ≤ y && y ≤ h && mag y < limit s
def finite (s : Spec) (u : Int) : Bool :=
  mag (rn s (s.anchor+u)) < limit s &&
  s.words.all fun w => w.all fun t => mag (rn s (t.1+u)) < limit s
def truth (s : Spec) (u : Int) := finite s u && P_S s (Phi s u)

def verifyCoupledWitness (s : Spec) (u : Int) : Except Unit Int :=
  if 0 ≤ u && u ≤ s.len && !truth s u then .ok u else .error ()

theorem witness_sound {s : Spec} {u v : Int} (e : verifyCoupledWitness s u = .ok v) :
    0 ≤ v ∧ v ≤ s.len ∧ truth s v = false := by
  unfold verifyCoupledWitness at e
  split at e <;> simp_all

theorem witness_finite {s : Spec} {u v : Int} (e : verifyCoupledWitness s u = .ok v)
    (f : finite s v) : 0 ≤ v ∧ v ≤ s.len ∧ ¬ P_S s (Phi s v) := by
  have H := witness_sound e
  simp [truth, f] at H
  simp [H]

def axis (s : Spec) (a b p last : Int) : Bool :=
  let low := max 0 (max a (-(b+last)))
  let high := max (mag a) (mag (b+last))
  let h := grid s a
  0 < s.unit && 0 < h && spacing s.unit low 253 == h &&
    spacing s.unit high 253 == h && p % (2*h) == 0 &&
    (a+3*(h/2)-1)/(2*h) == (b+3*(h/2)-1)/(2*h) &&
    (a+h/2)/(2*h) == (b+h/2)/(2*h) &&
    mag (rn s a) < limit s && mag (rn s a + last) < limit s

theorem jump (a b z p k h c : Int) (pos : 0 < h) (l : a ≤ z) (r : z ≤ b)
    (div : p % (2*h) = 0) (eq : (a+c)/(2*h) = (b+c)/(2*h)) :
    (z+k*p+c)/(2*h) = (a+c)/(2*h)+k*(p/(2*h)) := by
  have X := Int.ediv_le_ediv (show 0 < 2*h by omega) (show a+c ≤ z+c by omega)
  have Y := Int.ediv_le_ediv (show 0 < 2*h by omega) (show z+c ≤ b+c by omega)
  have e := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero div)
  rw [show z+k*p+c = z+c+k*(p/(2*h))*(2*h) by rw [Int.mul_assoc k, e]; omega,
    Int.add_mul_ediv_right _ _ (by omega)]
  omega

theorem axis_sound {s : Spec} {a b p last z k : Int} (l : a ≤ z) (r : z ≤ b)
    (kl : 0 ≤ k*p) (kr : k*p ≤ last) (ok : axis s a b p last) :
    rn s (z+k*p) = rn s a + k*p ∧ mag (rn s (z+k*p)) < limit s := by
  simp only [axis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d,h⟩,lo⟩,hi⟩,dv⟩,e⟩,f⟩,m⟩,n⟩ := ok
  have G : grid s (z+k*p) = grid s a := by
    obtain ⟨i,j,_⟩ := sandwich s.unit (max 0 (max a (-(b+last)))) (mag (z+k*p))
      (max (mag a) (mag (b+last))) 253 d (by unfold mag; omega) (by unfold mag; omega)
    change spacing s.unit (mag (z+k*p)) 253 = _
    omega
  have A : rn s (z+k*p) = rn s a + k*p := by
    let t := grid s a
    have J := jump a b z p k t (3*(t/2)-1) h l r dv (by simp only [← Int.add_sub_assoc] at *; exact e)
    have K := jump a b z p k t (t/2) h l r dv f
    have R := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero dv)
    change part _ _ = part _ _ + _
    rw [G]
    change part _ t = part _ t + _
    unfold part
    rw [Int.add_sub_assoc, Int.add_sub_assoc a, J, K]
    have T : k*(p/(2*t))*(2*t) = k*p := by rw [Int.mul_assoc k, R]
    have U : k*(p/(2*t))*t*2 = k*p := by rw [Int.mul_assoc _ t, Int.mul_comm t 2]; exact T
    simp only [Int.add_mul]
    omega
  unfold mag at *
  omega


def strip (s : Spec) (a b p last : Int) :=
  truth s a && axis s (s.anchor+a) (s.anchor+b) p last &&
  s.words.all fun w => w.all fun t => axis s (t.1+a) (t.1+b) p last

theorem strip_sound {s : Spec} {a b p last z k : Int} (l : a ≤ z) (r : z ≤ b)
    (kl : 0 ≤ k*p) (kr : k*p ≤ last) (ok : strip s a b p last) :
    truth s (z+k*p) := by
  simp only [strip, Bool.and_eq_true, List.all_eq_true] at ok
  have move (t : Int) (e : axis s (t+a) (t+b) p last) :
      rn s (t+(z+k*p)) = rn s (t+a)+k*p ∧ mag (rn s (t+(z+k*p))) < limit s := by
    rw [← Int.add_assoc]
    exact axis_sound (by omega) (by omega) kl kr e
  have A := move _ ok.1.2
  simp only [truth, finite, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    P_S, List.any_eq_true] at *
  refine ⟨⟨A.2, fun w hw t ht => (move _ (ok.2 w hw t ht)).2⟩, ?_⟩
  obtain ⟨w,hw,H⟩ := ok.1.1.2
  refine ⟨w,hw,fun t ht => ?_⟩
  have eq : Phi s (z+k*p) t.1 = Phi s a t.1 := by
    unfold Phi
    rw [A.1, (move _ (ok.2 w hw t ht)).1]
    omega
  rw [eq]
  exact H t ht

def phases (s : Spec) (p last stop a : Int) : List Int → Bool
| [] => a == stop
| b::bs => a ≤ b && strip s a b (if last == 0 then 0 else p) last && phases s p last stop (b+1) bs

theorem phases_sound {s : Spec} {p last stop k z a : Int} {bs : List Int}
    (kl : 0 ≤ k*p) (kr : k*p ≤ last) (l : a ≤ z) (r : z < stop)
    (ok : phases s p last stop a bs) : truth s (z+k*p) := by
  induction bs generalizing a with
  | nil => simp [phases] at ok; omega
  | cons b bs ih =>
    simp only [phases, Bool.and_eq_true] at ok
    by_cases h : z ≤ b
    · by_cases e : last = 0
      · have t := ok.1.2
        simp only [e, beq_self_eq_true, ↓reduceIte] at t
        have R := strip_sound (k:=0) l h (by decide : (0:Int) ≤ 0*0) (by decide) t
        rwa [show k*p = 0*0 by omega]
      · have t := ok.1.2
        simp [e] at t
        exact strip_sound l h kl kr t
    · exact ih (by omega) ok.2

abbrev Block := Int × Int × List Int
def blocks (s : Spec) (a : Int) : List Block → Bool
| [] => s.len < a
| (p,q,bs)::tail => 0 < p && 0 < q && phases s p ((q-1)*p) (a+p) a bs &&
    blocks s (a+q*p) tail

theorem blocks_sound {s : Spec} {u a : Int} {cs : List Block}
    (l : a ≤ u) (r : u ≤ s.len) (ok : blocks s a cs) : truth s u := by
  induction cs generalizing a with
  | nil => simp [blocks] at ok; omega
  | cons c cs ih =>
    obtain ⟨p,q,bs⟩ := c
    simp only [blocks, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : u < a+q*p
    · have hp := ok.1.1.1
      let k := (u-a)/p
      have hk : k < q := (Int.ediv_lt_iff_lt_mul hp).mpr (by omega)
      have nz : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
      have lo := Int.mul_nonneg nz (show 0 ≤ p by omega)
      have hi := Int.mul_le_mul_of_nonneg_right (show k ≤ q-1 by omega) (show 0 ≤ p by omega)
      have x : k*p ≤ u-a := (Int.le_ediv_iff_mul_le hp).mp (Int.le_refl k)
      have y : u-a < (k+1)*p := (Int.ediv_lt_iff_lt_mul hp).mp (show k < k+1 by omega)
      rw [Int.add_mul, Int.one_mul] at y
      have t := phases_sound lo hi (show a ≤ u-k*p by omega) (by omega : u-k*p < a+p) ok.1.2
      rwa [Int.sub_add_cancel] at t
    · exact ih (by omega) ok.2

def verifyCoupledSafe (s : Spec) (cs : List Block) : Except Unit Unit :=
  if blocks s 0 cs then .ok () else .error ()
theorem safe_sound {s : Spec} {cs : List Block} (e : verifyCoupledSafe s cs = .ok ()) :
    ∀ u : Int, 0 ≤ u → u ≤ s.len → truth s u := by
  unfold verifyCoupledSafe at e
  split at e
  · intro u l r
    exact blocks_sound l r (by assumption : blocks s 0 cs)
  · contradiction
#print axioms safe_sound
#print axioms witness_sound


-- A scaled real is an integer plus a binary fraction. Use the terminating
-- expansion at dyadics. No computation of equality on infinite streams.
structure Shift where
  whole : Int
  bits : Nat → Bool
  canonical : ∀ i, ∃ j, i ≤ j ∧ bits j = false
open Classical in
noncomputable def code (u : Shift) : Int :=
  if ∃ i, u.bits i = true then 2*u.whole+1 else 2*u.whole
def inside (s : Spec) (u : Shift) :=
  0 ≤ u.whole ∧ (2*u.whole < s.len ∨ (2*u.whole = s.len ∧ ∀ i, u.bits i = false))
theorem continuous_sound {s : Spec} {cs : List Block} (e : verifyCoupledSafe s cs = .ok ()) :
    ∀ u : Shift, inside s u → truth s (code u) := by
  intro u h
  unfold inside at h
  apply safe_sound e
  · unfold code; split <;> omega
  · unfold code
    split
    · next ex =>
        obtain ⟨i,hi⟩ := ex
        rcases h.2 with h'|h'
        · omega
        · have := h'.2 i; simp_all
    · omega
#print axioms continuous_sound

def runLine (line : String) : Bool := Id.run do
  let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toInt? | return false
  let tag::d::l::a::n::m::args := xs | return false
  if n < 1 || m < 1 || d ≤ 0 || d % 2 != 0 || l < 0 then return false
  let mut rest := args
  let mut ws := []
  for _ in [:m.toNat] do
    let mut w := []
    for _ in [:n.toNat] do
      let t::b::c::tail := rest | return false
      w := (t,b,c)::w
      rest := tail
    ws := w::ws
  let s : Spec := ⟨d,l,a,ws⟩
  if tag == 1 then
    let [u] := rest | return false
    return (verifyCoupledWitness s u).toOption.isSome
  if tag != 0 then return false
  let count::tail := rest | return false
  rest := tail
  let mut cs := []
  for _ in [:count.toNat] do
    let p::q::num::more := rest | return false
    if num ≤ 0 || more.length < num.toNat then return false
    cs := (p,q,more.take num.toNat)::cs
    rest := more.drop num.toNat
  return rest.isEmpty && (verifyCoupledSafe s cs.reverse).toOption.isSome


end RigidFiber

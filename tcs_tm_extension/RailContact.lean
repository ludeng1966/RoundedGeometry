import RailStar

/-! Contact on both tracks. On the original track a consistent
ownership direction is required, including parity at ties. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
variable {c : Bool} {V : X → VecD Int 3} {A B : X → RN.Seg}
variable {P Q : X → RN.Box 3} {a₁ a₂ : (x : X) → Tag (I x)}

structure Ends (E : Env X) (A : X → Seg) : Prop where
  lo : Signed E (fun x => (A x).a)
  hi : Signed E (fun x => (A x).b)

theorem Ends.lift (p : Ends E A) (e : Ext E G r) : Ends G (fun y => A (r y)) :=
  ⟨p.lo.lift e,p.hi.lift e⟩

theorem Ends.has (p : Ends E A) (w : Signed E z) : Bit E (fun x => (A x).has (z x)) :=
  (p.lo.le w).and (w.le p.hi)

theorem Ends.overlap (p : Ends E A) (q : Ends E B) :
    Bit E (fun x => RN.overlap (A x) (B x)) :=
  (p.lo.le q.hi).and (q.lo.le p.hi)

theorem Ends.near (p : Ends E A) (q : Ends E B) : Bit E (fun x => RN.near (A x) (B x)) :=
  (p.lo.le (q.hi.add (.const 1))).and (q.lo.le (p.hi.add (.const 1)))

theorem Ends.owns (p : Ends E A) (q : Ends E B) : Bit E (fun x => RN.owns (A x) (B x)) := by
  have a := ((p.hi.add (.const 1)).same q.lo).and ((p.hi.mod (.const 2)).same (.const 0))
  have b := ((q.hi.add (.const 1)).same p.lo).and ((p.lo.mod (.const 2)).same (.const 0))
  exact (((p.overlap q).or a).or b).iff (by intro x;simp [RN.owns])

def Solid (E : Env X) (P : X → RN.Box 3) := ∀ i, Ends E (fun x => P x i)

theorem Solid.contact (p : Solid E P) (q : Solid E Q) (σ : Bool) :
    Bit E (fun x => touch σ (P x) (Q x)) := by
  cases σ
  · have a := Bit.all3 (a:=fun x i => owns (P x i) (Q x i)) (fun i => (p i).owns (q i))
    have b := Bit.all3 (a:=fun x i => owns (Q x i) (P x i)) (fun i => (q i).owns (p i))
    exact (a.or b).iff (by intro x;simp [touch_spec,contactP])
  have a := Bit.all3 (a:=fun x i => near (P x i) (Q x i)) (fun i => (p i).near (q i))
  have b := Bit.all3 (a:=fun x i => (List.finRange 3).all fun j =>
    overlap (P x i) (Q x i) || overlap (P x j) (Q x j) || decide (i=j))
    (fun i => Bit.all3 (fun j => (((p i).overlap (q i)).or ((p j).overlap (q j))).or (.const _)))
  apply (a.and b).iff
  intro x
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    decide_eq_true_eq,touch_spec,contactP,↓reduceIte]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun j => by grind

theorem Site.band (p : Site E I) (i : Fin 3) (σ : Bool) (u : Ends E A) :
    Bit E (fun x => bandOK (I x) i σ (A x)) := by
  have b (x) := Cost.bounds (p.ok x) i
  have v (x) := (box (I x) i).valid
  have m := p.fmt.cut ((p.right i).sub (.const 1)) (by
    intro x;unfold Unified.limit;have := b x;have := v x;omega)
  have n := p.fmt.cut (p.left i) (by
    intro x;unfold Unified.limit;have := b x;have := v x;omega)
  have d := ((u.lo.same (p.right i)).not).or (m.lt (p.hi i))
  have e := ((u.hi.same (p.left i)).not).or ((p.lo i).lt n)
  apply ((u.lo.le u.hi).and ((Bit.const (!σ)).or ((((p.lo i).lt (p.hi i)).and d).and e))).iff
  intro x
  simp [bandOK]

end Rail
end Uniform

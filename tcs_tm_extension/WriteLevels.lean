import WriteSplit

/-! The varying quantifier columns and connector rules. The list of
deletions depends on one quantifier bit, accessible from the prefix. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}

theorem portLo (p : Access E F) (n : Num E j) (v : Port) :
    Signed E (fun x => Port.lo (F x) (j x) v) := by
  cases v
  · exact .const 0
  · exact p.level n
  exact p.ceiling.sub (p.level n.succ)

theorem portHi (p : Access E F) (n : Num E j) (v : Port) :
    Signed E (fun x => Port.hi (F x) (j x) v) := by
  cases v
  · exact p.level n.succ
  · exact p.ceiling.sub (p.level n)
  exact p.ceiling

theorem wireHeight (p : Access E F) (n : Num E j) (v : Wiring.Gate) :
    Signed E (fun x => Wiring.Gate.height (F x) (j x) v) := by
  cases v
  · exact .const 0
  · exact p.ceiling.sub (p.level n.succ)
  · exact p.level n.succ
  exact p.ceiling

theorem enabled {R : X → Rule} (t : Bit E (fun x => decide (Issued (F x) false (R x))))
    (a : Calc E (fun x => Writer.blockBits (F x) (emit (F x) 0 (R x)))) :
    Calc E (fun x => Writer.ruleBits (F x) (R x)) :=
  (t.ite a (.nil _)).eq (by intro;simp [Writer.ruleBits])

theorem tower (p : Access E F) (n : Num E j) (v : Port) :
    Calc E (fun x => Writer.ruleBits (F x) (.tower (j x) v)) := by
  apply enabled (R:=fun x => .tower (j x) v) (F:=F)
  · have mid := ((Num.const 0).lt n).and (p.gate (Ext.refl E) n.pred)
    apply ((n.le p.depth).and ((Bit.const (decide (v=.mid))).not.or mid)).iff
    intro x;cases v <;> simp [Issued,ValidPost]
  have z := p.station n
  exact p.single (L:=fun x => postX (F x) (.station (j x) v)) ⟨z,z⟩
    (p.band (p.portLo n v) (p.portHi n v))

theorem wire (p : Access E F) (n : Num E j) (v : Wiring.Gate) :
    Calc E (fun x => Writer.ruleBits (F x) (.edge (.wire (j x) v))) := by
  have u := p.gate (Ext.refl E) n
  apply enabled (R:=fun x => .edge (.wire (j x) v)) (F:=F)
  · apply ((n.lt p.depth).and ((Bit.const (decide (v.parent=.mid))).not.or u)).iff
    intro x;cases v <;> simp [Issued,ValidBridge,Gate.parent]
  have h : Segment E (fun x => edgeX (F x) (.wire (j x) v)) :=
    ⟨p.station n.succ,p.station n⟩
  have y := p.wireHeight n v
  have b := p.band y y
  have first := p.filterMark n false
  have last := p.varMark n (.const v.inner)
  apply (u.ite (p.piece_two h b first last) (p.piece_one h b first)).eq
  intro x
  simp only [emit,rowTests,height,pieces,id]
  by_cases z : (F x).universal (j x)=true <;> simp [z]

theorem lane (p : Access E F) (m : Num E c) (h : ∀ x, c x<(F x).m)
    (i : Nat) (g : i≤3) :
    Calc E (fun x => Writer.ruleBits (F x) (.edge (.lane (c x) i))) := by
  apply enabled (R:=fun x => .edge (.lane (c x) i)) (F:=F)
  · exact (Bit.const true).iff (by intro x;simp [Issued,ValidBridge,h,g])
  have z : Segment E (fun x => edgeX (F x) (.lane (c x) i)) := ⟨p.far,p.near⟩
  have y := (offset m).sub (.const (2*(i:Int)))
  have b := p.band y y
  by_cases e : i<3
  · obtain ⟨r,u⟩ := p.get (Ext.refl E) m (.const i) h (fun _ => e)
    apply (p.piece_one z b (p.varMark r u)).eq
    intro x;simp [emit,rowTests,height,pieces,e]
  apply (p.piece_one z b (p.filterMark p.depth.pred true)).eq
  intro x;simp [emit,rowTests,height,pieces,e]

end Uniform.Game.Access

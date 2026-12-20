import ActiveBlocks

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}
variable {e : Assignment}

def Across (G : Geometry f) (k : Int) (j : Nat) (a b : Port) :=
  Walk Facet (Occupied G) (portPoint G k j a) (portPoint G k j b)

theorem Decoder.matrix_walk (d : Decoder G) (h : Active f 0 a e)
    (l : Live k) (m : inBlock 0 a k) (ok : Matrix f e) : Across G k 0 .low .high := by
  have ak := h.inside _ m
  obtain ⟨sel,iffM⟩ := h.at_leaf l m
  have pass := (d.matrix ak l sel).mpr (iffM.mpr ok)
  have bottom := (d.clear ak l (b:=.bottom) trivial).mpr (by simp [rowTests])
  have top := (d.clear ak l (b:=.top) trivial).mpr (by simp [rowTests])
  exact matrix_chain (posts_in_slice G ak l) bottom top pass

/-- Traverse one arm of the gate, using an independently chosen live
slice of the chosen child. The two ends can move through their own bands. -/
theorem Decoder.arm (d : Decoder G) (h : Active f (j+1) a e) (lk : Live k)
    (m : inBlock (j+1) a k) (bit : Bool)
    (child : ∀ b, Active f j b (assign e j bit) → ∀ l, Live l → inBlock j b l →
      Across G l j .low .high)
    (first last : Gate) (inLo : first.child = .low) (outHi : last.child = .high)
    (left : first.parent = .mid → f.universal j = true)
    (right : last.parent = .mid → f.universal j = true)
    (test : f.universal j = true → first.inner = bit ∧ last.inner = bit) :
    Across G k (j+1) first.parent last.parent := by
  obtain ⟨b,act,l,ll,n,t,sel,matchBit⟩ := h.child bit
  have al := act.inside l n
  have ak := h.inside k m
  have z := child b act l ll n
  have same : idx (j+1) k = idx (j+1) l := (idx_unique m).trans (idx_unique t).symm
  have one (g : Gate) (v : g.parent = .mid → f.universal j = true)
      (w : f.universal j = true → g.inner = bit) :
      Walk Facet (Occupied G) (portPoint G k (j+1) g.parent) (portPoint G l j g.child) := by
    have valid : ValidBridge f (.wire j g) := ⟨h.valid,v⟩
    have full := (d.wire al ll valid).mpr ⟨sel,fun u => by rw [w u]; exact matchBit⟩
    have base := link_path al ll _ valid full
    have vp : ValidPost f (.station (j+1) g.parent) :=
      ((valid.ends (G.lay k)).1).1
    exact (change_slice G ak lk al ll vp same).join base
  have A := one first left (fun b => (test b).1)
  have B := one last right (fun b => (test b).2)
  rw [inLo] at A
  rw [outHi] at B
  exact (A.join z).join B.rev

theorem Decoder.true_walk (d : Decoder G) (h : Active f j a e) (truth : Eval f j e)
    (lk : Live k) (m : inBlock j a k) : Across G k j .low .high := by
  induction j generalizing a e k with
  | zero => exact d.matrix_walk h lk m truth
  | succ j ih =>
    rw [Eval] at truth
    split at truth
    · rename_i uni
      have A := d.arm h lk m true (fun b act _ l n => ih act truth.1 l n)
        .low .toMid rfl rfl (fun _ => uni) (fun _ => uni) (fun _ => ⟨rfl,rfl⟩)
      have B := d.arm h lk m false (fun b act _ l n => ih act truth.2 l n)
        .fromMid .high rfl rfl (fun _ => uni) (fun _ => uni) (fun _ => ⟨rfl,rfl⟩)
      exact Walk.join A B
    rename_i ex
    obtain ⟨bit,ok⟩ : ∃ bit, Eval f j (assign e j bit) :=
      truth.elim (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)
    exact d.arm h lk m bit (fun b act _ l n => ih act ok l n)
      .low .high rfl rfl (by simp [Gate.parent]) (by simp [Gate.parent])
      (fun t => False.elim (ex t))

end Wiring

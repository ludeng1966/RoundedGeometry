import RowPower
import PhaseReport
import StarMembership

/-! Recover the geometric data needed by each local transition from
the original input. No auxiliary list of precomputed ranks is supplied. -/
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

def nRows (I : Instance) := I.body.words.length

structure Site (E : Env X) (I : X → Instance) : Prop where
  ok : ∀ x, (I x).Legal
  fmt : Floating E (fun x => Front.fmt (I x))
  lo : Reader.Coord E (fun x => (I x).body.lo)
  hi : Reader.Coord E (fun x => (I x).body.hi)
  src : Reader.Coord E (fun x => (I x).source)
  dst : Reader.Coord E (fun x => (I x).target)
  count : Num E (fun x => nRows (I x))
  read : ∀ {Y : Type} {G : Env Y} {r : Y → X} {u : (y : Y) → Row (I (r y))},
    Ext E G r → Num G (fun y => (u y).val) →
    let p := fun y => gates (I (r y)) (u y)
    Signed G (fun y => (p y).1.lo) ∧ Signed G (fun y => (p y).1.hi) ∧
    Signed G (fun y => (p y).2.lo) ∧ Signed G (fun y => (p y).2.hi)

theorem Site.lift (p : Site E I) (e : Ext E G r) : Site G (fun y => I (r y)) :=
  ⟨fun _ => p.ok _,p.fmt.lift e,p.lo.lift e,p.hi.lift e,p.src.lift e,p.dst.lift e,p.count.lift e,
    fun w => p.read (e.join w)⟩

theorem unpackGates (a : Reader.Input) (u : Row a.prog) :
    gates a.prog u =
      (⟨0,1,a.fmt,(a.field u.val).1,(a.field u.val).2.1⟩,
       ⟨0,2,a.fmt,(a.field u.val).2.2.1,(a.field u.val).2.2.2⟩) := by
  simp [gates,Reader.Input.prog,Unified.Rails.Endpoint.unpack,readRow]

theorem of_known {A : X → Reader.Input} (a : Reader.Known E A)
    (ok : ∀ x, (A x).prog.Legal) : Site E (fun x => (A x).prog) := by
  refine ⟨ok,a.fmt,a.lo,a.hi,a.src,a.dst,a.size.eq (by simp [nRows,Reader.Input.prog,Unified.Rails.Endpoint.unpack]),?_⟩
  intro Y G r u e b
  simp only [unpackGates]
  exact a.get e b

theorem of_word (a : Calc E u) (h : ∀ x, readBits3 (u x) = some (I x)) (ok : ∀ x, (I x).Legal) :
    Site E I := by
  have e : (fun x => (Reader.payload (u x)).prog) = I := by
    funext x
    have t := h x
    rw [Reader.read_eq] at t
    split at t
    · exact Option.some.inj t
    contradiction
  rw [← e]
  exact of_known (Reader.payload_fast a) (by rw [← e] at ok;exact ok)

theorem quick (a : Floating E φ) (q : Ratio E d) :
    Signed E (fun x => Unified.quickIndex (φ x) (d x)) :=
  (a.extended q).eq (by intro;rw [Unified.quick_eq])

theorem Site.left (p : Site E I) (i : Fin 3) : Signed E (fun x => (box (I x) i).a) :=
  quick p.fmt (p.lo i)

theorem Site.right (p : Site E I) (i : Fin 3) : Signed E (fun x => (box (I x) i).b) :=
  (p.left i).max (quick p.fmt (p.hi i))

theorem Site.height (p : Site E I) : Binary E (fun x => H (I x)) :=
  ((p.right 0).sub (p.left 0)).toNat

theorem Site.anchor (p : Site E I) (c : Binary E f) :
    Signed E (fun x => (extract (I x)).anchor (f x)) := (p.left 0).add c.cast

theorem tick (a : Floating E φ) (b : Signed E z) (v : ∀ x, (z x).natAbs≤Rank.K (φ x)+1) :
    Signed E (fun x => Guards.tick (φ x) (z x)) :=
  (a.code b v).eq (by intro;simp [Guards.tick,fast_eq,Unified.code_eq])

theorem Site.anchorTick (p : Site E I) (c : Binary E f) (h : ∀x, f x ≤ lengthY (I x)) :
    Signed E (fun x => (extract (I x)).Y (f x)) :=
  tick p.fmt (p.anchor c) (fun x => Cost.anchor_width (p.ok x) (h x))

end Rail
end Uniform

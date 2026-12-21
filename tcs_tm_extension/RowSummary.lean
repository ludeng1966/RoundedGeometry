import RowLabels
import BitArithmetic

/-! A summary stores a finite relation and the low bits of the
sealed count. All decisions read only the relation. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase.Slices
namespace Border
variable {s₁ s₂ : Fin 3} {l t : (x : X) → Port (Fin (f x))}
variable {p q : (x : X) → State (Fin (f x))}
variable {P : (x : X) → List (Hub (Fin (f x)) × Hub (Fin (f x)))} 

def rows (n : Nat) := List.finRange n
def encoded {n : Nat} (k : Nat) (p : State (Fin n)) :=
  TM.wrap (block (fun x => TM.wrap (tag x.1) (tag x.2)) p.links) (digits k (p.closed % 2^k))

structure Held (E : Env X) (g : X → Nat) (p : (x : X) → State (Fin (f x))) : Prop where
  links : Roster E (couples (pc f)) (fun x => (p x).links)
  count : Binary E (fun x => (p x).closed % 2^g x)

theorem held (b : Num E g) :
    Calc E (fun x => encoded (g x) (p x)) ↔ Held E g p := by
  constructor
  · intro v
    obtain ⟨a,h⟩ := TM.split_wrap (u:=fun x => block (couples (pc f) x) (p x).links)
      (v:=fun x => digits (g x) ((p x).closed%2^g x)) v
    exact ⟨a,_,h,fun _ => val_digits (Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
  intro h
  exact TM.wrap_fast h.links.data (h.count.fixed b (fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))))

theorem Held.lift (a : Held E g p) (e : Ext E G r) :
    Held G (fun y => g (r y)) (fun y => p (r y)) :=
  ⟨a.links.lift e,a.count.lift e⟩

theorem Held.joined (a : Held E g p) (b : Held E g q) (h : Num E f) :
    Roster E (couples (hc f))
      (fun x => Wiring.Phase.Slices.joined (rows (f x)) (p x) (q x)) :=
  (hubList h).saturate (hubFaith f) ((renamed a.links 0 1).append (renamed b.links 1 2))

theorem keepLinks (a : Roster E (couples (hc f)) P) (h : Num E f) :
    Roster E (couples (pc f)) (fun x => keep (rows (f x)) (P x)) := by
  apply (portList h).table (rel:=fun x u v =>
    decide ((liftPort 0 2 u,liftPort 0 2 v) ∈ P x))
  intro Y G r u v e l t
  apply ((a.lift e).link (l:=fun y => liftPort 0 2 (u y)) (t:=fun y => liftPort 0 2 (v y))
    ((hubFaith f).pre r) (raised (l:=u) l 0 2) (raised (l:=v) t 0 2)).eq
  intro y;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]

theorem hidden (a : Roster E (couples (hc f)) P) (h : Num E f) :
    Roster E (hc f) (fun x => hide (rows (f x)) (P x)) := by
  apply ((hubList h).active (hubFaith f) a).filter (p:=fun x u =>
    !((ports (rows (f x))).any fun v => decide ((u,liftPort 0 2 v) ∈ P x)))
  intro Y G r u e _ l
  apply Bit.not
  apply ((portList h).lift e).any
  intro Z H i v d _ t
  apply ((a.lift (e.join d)).link (l:=fun z => u (i z)) (t:=fun z => liftPort 0 2 (v z))
    ((hubFaith f).pre _) (l.lift d) (raised (l:=v) t 0 2)).eq
  intro y;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]

theorem Held.glue (a : Held E g p) (b : Held E g q) (h : Num E f) (k : Num E g) :
    Held E g (fun x => Wiring.Phase.Slices.glue (rows (f x)) (p x) (q x)) := by
  have j := a.joined b h
  have m := (hidden j h).measured (hubFaith f) j
  refine ⟨keepLinks j h,(((a.count.add b.count).add m.binary).mod k.twoPow).eq ?_⟩
  intro x
  simp only [Wiring.Phase.Slices.glue,Nat.add_assoc,Nat.mod_add_mod]
  rw [Nat.add_comm _ (_ % _ + _),Nat.add_assoc,Nat.mod_add_mod]
  simp only [Nat.add_comm,Nat.add_left_comm]

theorem Held.final (a : Held E g p) (h : Num E f) (k : Num E g) :
    Binary E (fun x => finalCount (rows (f x)) (p x)%2^g x) ∧
    Bit E (fun x => finalReach (p x)) := by
  have m := ((portList h).active (portFaith f) a.links).measured (portFaith f) a.links
  constructor
  · exact ((a.count.add m.binary).mod k.twoPow).eq (by simp [rows,finalCount,Nat.mod_add_mod])
  apply (a.links.link (l:=fun _ => Sum.inl false) (t:=fun _ => Sum.inl true)
    (portFaith f) (.const [false,false]) (.const [false,true])).eq
  intro x;apply Bool.eq_iff_iff.mpr;simp only [finalReach,decide_eq_true_eq]

end Border
end Uniform

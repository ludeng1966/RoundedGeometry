import SerialRat
import PhaseWidths

/-! Parser combinators with failure, an explicit unread suffix and a
clock. Both success and failure budgets are proved, including inputs
shorter than a binary length field claims. -/
namespace Unified.Rails.Endpoint.SerialRead
open Bits Upper
abbrev Reader (α : Type) := Stream → Option (α × Stream) × Nat
variable {α β : Type} {A : Codec α} {B : Codec β} {f : Reader α} {g : Reader β}
variable {n m a b : Nat} {s t : Stream}

def Suffix (s : Stream) : Option (α × Stream) → Prop
  | none => True
  | some (_,t) => t.length ≤ s.length

def Sim (n : Nat) (f : Reader α) (A : Codec α) (a : Nat) :=
  ∀ s : Stream, s.length ≤ n →
    (f s).1 = A.get s ∧ Suffix s (A.get s) ∧ (f s).2 ≤ a

def both (f : Reader α) (g : Reader β) : Reader (α × β) := fun s =>
  let p := f s
  match p.1 with
  | none => (none,p.2+1)
  | some (x,u) =>
    let q := g u
    (q.1.map fun z => ((x,z.1),z.2),p.2+q.2+1)

theorem both_ok (h : Sim n f A a) (k : Sim n g B b) :
    Sim n (both f g) (pair A B) (a+b+1) := by
  intro s l
  obtain ⟨e,u,p⟩ := h s l
  cases z : A.get s with
  | none =>
    simp only [both,e,pair,z,bind,Option.bind,Suffix]
    exact ⟨trivial,trivial,by omega⟩
  | some v =>
    rcases v with ⟨x,w⟩
    rw [z] at u
    change w.length ≤ s.length at u
    obtain ⟨j,r,q⟩ := k w (by omega)
    cases d : B.get w with
    | none =>
      simp only [both,e,pair,z,j,d,bind,Option.bind,Option.map_none,Suffix]
      exact ⟨trivial,trivial,by omega⟩
    | some v =>
      rcases v with ⟨y,t⟩
      rw [d] at r
      simp only [both,e,pair,z,j,d,bind,Option.bind,Option.map_some]
      exact ⟨rfl,Nat.le_trans r u,by omega⟩

def convert (f : Reader α) (F : α → Option β × Nat) : Reader β := fun s =>
  let p := f s
  match p.1 with
  | none => (none,p.2+1)
  | some (x,u) =>
    let z := F x
    (z.1.map fun y => (y,u),p.2+z.2+1)

theorem convert_ok {F : α → Option β × Nat} {r : α → Option β} {put : β → α}
    {ok : ∀ y, r (put y)=some y} (h : Sim n f A a)
    (v : ∀ (s t : Stream) x, s.length ≤ n → A.get s = some (x,t) → (F x).1 = r x ∧ (F x).2 ≤ b) :
    Sim n (convert f F) (repack A put r ok) (a+b+1) := by
  intro s l
  obtain ⟨e,u,p⟩ := h s l
  cases z : A.get s with
  | none =>
    simp only [convert,e,repack,z,bind,Option.bind,Suffix]
    exact ⟨trivial,trivial,by omega⟩
  | some a =>
    rcases a with ⟨x,w⟩
    rw [z] at u
    obtain ⟨i,b⟩ := v _ _ _ l z
    cases m : r x with
    | none =>
      simp only [convert,e,repack,z,i,m,bind,Option.bind,Option.map_none,Suffix]
      exact ⟨trivial,trivial,by omega⟩
    | some y =>
      simp only [convert,e,repack,z,i,m,bind,Option.bind,Option.map_some]
      exact ⟨rfl,u,by omega⟩

def signRead (f : Reader Nat) : Reader Int := convert (both (fun s => (flag.get s,1)) f)
  fun v => (some (if v.1 then -(v.2:Int) else v.2),1)

theorem flag_ok (n : Nat) : Sim n (fun s => (flag.get s,1)) flag 1 := by
  rintro (_|⟨x,s⟩) l
  · exact ⟨rfl,trivial,Nat.le_refl _⟩
  exact ⟨rfl,Nat.le_succ _,Nat.le_refl _⟩

theorem sign_ok {f : Reader Nat} {A : Codec Nat} (h : Sim n f A a) :
    Sim n (signRead f) (signed A) (1+a+1+1+1) := by
  unfold signRead signed
  exact convert_ok (b:=1) (a:=1+a+1) (both_ok (flag_ok n) h) (fun _ _ _ _ _ => ⟨rfl,Nat.le_refl _⟩)

end Unified.Rails.Endpoint.SerialRead

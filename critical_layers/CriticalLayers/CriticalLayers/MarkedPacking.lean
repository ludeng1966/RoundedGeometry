import CriticalLayers.RoofFamily

/-! Optimum for the fixed grouping model with an additional fixed
Boolean property at each position. This is a bound on that model only. -/
open Lean.Grind Std RN Wiring
namespace CriticalLayers.Station.Capacity
open FiltrationCode
variable {P Q : Type} {n m : Nat}

def MarkedUniversal (n : Nat) (f : P → Q) (b : P → Bool) :=
  ∀ z : Token n, ∃ e : Fin n → P,
    (∀ i j, e i = e j → i=j) ∧ (∀ i j, f (e i) = f (e j) ↔ z.1.rel i j) ∧
    ∀ i, b (e i) = z.2 i

theorem marked_upper (n : Nat) :
    MarkedUniversal n (fun p : Roof.Position n => p.1.1) Prod.snd := by
  intro z
  obtain ⟨g,inj,e⟩ := upper n z.1
  exact ⟨fun i => (g i,z.2 i),fun i j m => inj i j (Prod.mk.inj m).1,e,fun _ => rfl⟩

def subdeck (A : Deck P m) (p : P → Bool) :
    Deck {x // p x = true} (A.all.filter p).length := by
  let xs := A.all.filter p
  have ok : ∀ x ∈ xs, p x = true := fun _ e => (List.mem_filter.mp e).2
  refine ⟨xs.attachWith _ ok,fun x => (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨A.full x.val,x.property⟩),?_,List.length_attachWith⟩
  have mapped : ((xs.attachWith _ ok).map Subtype.val).Nodup := by
    have eq := List.attachWith_map_val (f:=id) ok
    change (List.map (fun i => id i.val) (xs.attachWith _ ok)).Nodup
    rw [eq,List.map_id]
    exact List.filter_sublist.nodup A.once
  exact (List.pairwise_map.mp mapped).imp fun {_ _} h e => h (congrArg Subtype.val e)

theorem marked_lower (A : Deck P m) (f : P → Q) (b : P → Bool)
    (h : MarkedUniversal n f b) : size n*2 ≤ m := by
  have bound (p : P → Bool) (flag : Bool) (test : ∀ x, b x = flag → p x = true) :
      size n ≤ (A.all.filter p).length := by
    apply lower (subdeck A p) (fun x => f x.val)
    intro a
    obtain ⟨e,inj,rel,ok⟩ := h (a,fun _ => flag)
    exact ⟨fun i => ⟨e i,test _ (ok i)⟩,fun i j k => inj i j (congrArg Subtype.val k),rel⟩
  have lo := bound b true (fun _ e => e)
  have hi := bound (fun x => !(b x)) false (by intro x e; simp [e])
  have eq := (List.filter_append_perm b A.all).length_eq
  rw [List.length_append,A.size] at eq
  omega

end CriticalLayers.Station.Capacity

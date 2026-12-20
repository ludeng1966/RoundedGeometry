import ExpandedRows
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

theorem tower_accept (box : Box f p) (g : Shift f d) (u : ValidPost f (.station j v)) :
    (∃ w ∈ emit f d (.tower j v), Word.Accepts f p w) ↔
      Station (geom f) j v (translate (-d) p) := by
  have h := station_size u
  simp only [emit,List.mem_singleton,exists_eq_left,Word.Accepts,postX,bandZ,Interval.Uses,
    Station,translate,geom_col box.1,show p.z+ -d=p.z-d by omega]
  rw [move_vertical box.1 box.2.2.2 g (by unfold bottom; omega) (by omega) (by omega)]
  change Hit f p.k p.x _ ∧ _ ↔ _
  rw [station_cell box.1 u.1]
  exact ⟨fun m => ⟨box.1,u,m.1.2,m.1.1,m.2⟩,
    fun m => ⟨⟨m.2.2.2.1,m.2.2.1⟩,m.2.2.2.2⟩⟩

theorem fill_accept (box : Box f p) (g : Shift f d) :
    (∃ w ∈ emit f d .fill, Word.Accepts f p w) ↔ Fill (geom f) (translate (-d) p) := by
  simp only [emit,List.mem_singleton,exists_eq_left,Word.Accepts,postX,bandZ,Interval.Uses,
    Fill,Column,translate,geom_col box.1,show p.z+ -d=p.z-d by omega]
  rw [move_vertical box.1 box.2.2.2 g (by unfold bottom; omega) (by unfold H; omega) (by omega)]
  change Hit f p.k p.x _ ∧ _ ↔ _
  rw [station_cell box.1 (by omega),Supported,root_index box.1]
  exact ⟨fun m => ⟨box.1,m.1.2,m.1.1,m.2⟩,fun m => ⟨⟨m.2.2.1,m.2.1⟩,m.2.2.2⟩⟩

theorem pad_accept (box : Box f p) (g : Shift f d) (u : Pad f q r) :
    (∃ w ∈ emit f d (.pad q r), Word.Accepts f p w) ↔
    Decoded f (translate (-d) p) (.pad q r) := by
  have h := pad_span u
  have := h.1.bounds
  simp only [emit,List.mem_singleton,exists_eq_left,Word.Accepts,Decoded,translate,
    show p.z+ -d=p.z-d by omega]
  change _ ∧ Hit f p.k (zInput f p.z) (zOut f (r+d)) ↔ _
  rw [row_hit box.1 box.2.2.2 g (by omega) (by omega)]
  constructor
  · rintro ⟨s,l,e⟩
    obtain ⟨lo,hi⟩ := (live_post_span box.1 l box.2.1 h.1).mp s
    exact ⟨l,e,h.1,lo,hi,by rw [e]; exact h.2⟩
  rintro ⟨l,e,_,lo,hi,_⟩
  exact ⟨(live_post_span box.1 l box.2.1 h.1).mpr ⟨lo,hi⟩,l,e⟩

theorem edge_parts (f : Formula) (d : Int) (b : Bridge) (p : Site) :
    (∃ w ∈ emit f d (.edge b), Word.Accepts f p w) ↔
      (Interval.Uses f p.k p.x (edgeX f b) ∧ ¬ (geom f).holes p.k b p.x) ∧
      Hit f p.k (zInput f p.z) (zOut f (height f b + d)) := by
  have eq : (geom f).holes p.k b p.x ↔
      ∃ y ∈ (rowTests f b).map (mark f), Hit f p.k p.x y := by
    simp only [geom,holes,List.mem_map]
    constructor
    · rintro ⟨t,h,u⟩; exact ⟨_,⟨t,h,rfl⟩,u⟩
    rintro ⟨y,⟨t,h,rfl⟩,u⟩; exact ⟨t,h,u⟩
  rw [eq,← split_accepts]
  simp only [emit,List.mem_map]
  constructor
  · rintro ⟨w,⟨I,m,rfl⟩,a⟩; exact ⟨⟨_,m,a.1⟩,a.2⟩
  rintro ⟨⟨I,m,u⟩,v⟩; exact ⟨_,⟨I,m,rfl⟩,u,v⟩

theorem edge_accept (box : Box f p) (g : Shift f d) (u : ValidBridge f b') :
    (∃ w ∈ emit f d (.edge b'), Word.Accepts f p w) ↔
    Decoded f (translate (-d) p) (.edge b') := by
  rw [edge_parts,row_hit box.1 box.2.2.2 g (edge_span u).1 (edge_span u).2]
  simp only [Decoded,translate,show p.z+ -d=p.z-d by omega]
  constructor
  · rintro ⟨⟨s,n⟩,l,e⟩
    obtain ⟨lo,hi⟩ := (live_edge box.1 l box.2.1 u).mp s
    exact ⟨l,u,lo,hi,e,n⟩
  rintro ⟨l,_,lo,hi,e,n⟩
  exact ⟨⟨(live_edge box.1 l box.2.1 u).mpr ⟨lo,hi⟩,n⟩,l,e⟩

theorem rule_accept (box : Box f p) (g : Shift f d) (u : Issued f plus t') :
    (∃ w ∈ emit f d t', Word.Accepts f p w) ↔ Decoded f (translate (-d) p) t' := by
  cases t' with
  | tower j v => exact tower_accept box g u
  | pad q r => exact pad_accept box g u
  | edge b => exact edge_accept box g u
  | fill => exact fill_accept box g

end Wiring.Frame

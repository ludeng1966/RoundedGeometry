import DecodeWords
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

/-- The initial clipped rank product safety test. The word list is
evaluated on both rounded sums at the same anchor. -/
def Allowed (f : Formula) (ws : List Word) (p : Site) :=
  Box f p ∧ ∃ w ∈ ws, Word.Accepts f p w

theorem target_bounds (h : Target f plus p) :
    Anchor f p.k ∧ farL f ≤ p.x ∧ p.x ≤ xHi f ∧ Band (bottom f) (H f) p.k p.z := by
  rcases h with old | ⟨_,u⟩
  · have a := old.anchor
    have u := x_bounds a
    have := old.bounds
    exact ⟨a,by omega,by omega,this.2.2⟩
  have a := u.1
  have := x_bounds a
  have := ((geom f).lay p.k).bounds (j:=f.n) (by omega)
  have := ((geom f).lay p.k).far
  have := ((geom f).lay p.k).ret
  have := u.2.2.1
  have v := u.2.2.2
  exact ⟨a,by omega,by omega,by unfold Band bottom at *; omega⟩

theorem target_box (g : Shift f d) (a : Target f plus (translate (-d) p)) : Box f p := by
  have s := target_bounds a
  simp only [translate] at s
  have r : bottom f ≤ H f := by unfold bottom H; omega
  refine ⟨s.1,s.2.1,s.2.2.1,safe_z s.1 (row_bounds g (Int.le_refl _) r)
    (row_bounds g r (Int.le_refl _)) ?_⟩
  unfold Band at *; omega

/-- Pointwise equivalence, including the translated copy, endpoint
ownership, isolated row fragments and clipping at the frame boundary. -/
theorem words_exact (f : Formula) (plus : Bool) (g : Shift f d) (p : Site) :
    Allowed f (words f plus d) p ↔ Target f plus (translate (-d) p) := by
  constructor
  · rintro ⟨box,w,m,u⟩
    obtain ⟨t,h,n⟩ := words_iff.mp m
    exact (expand (p:=translate (-d) p) box.1).mpr ⟨t,h,(rule_accept box g h).mp ⟨_,n,u⟩⟩
  intro h
  have box := target_box g h
  obtain ⟨t,u,v⟩ := (expand (p:=translate (-d) p) box.1).mp h
  obtain ⟨w,m,n⟩ := (rule_accept box g u).mpr v
  exact ⟨box,w,words_iff.mpr ⟨t,u,m⟩,n⟩

theorem old_exact (f : Formula) : Allowed f (words f false 0) = Occupied (geom f) := by
  funext p
  apply propext
  rw [words_exact f false (.inl rfl)]
  simp [Target,translate]

theorem new_exact (f : Formula) : Allowed f (words f true 0) = Filled (geom f) := by
  funext p
  apply propext
  rw [words_exact f true (.inl rfl)]
  simp [Target,translate,Filled,Unite]

theorem both_exact (f : Formula) : Allowed f (parallelCopy f) = Doubled (geom f) := by
  funext p
  apply propext
  have eq : Allowed f (parallelCopy f) p ↔
      Allowed f (words f false 0) p ∨ Allowed f (words f true (shift f)) p := by
    simp only [parallelCopy,Allowed,List.mem_append]
    constructor
    · rintro ⟨b,w,m|m,u⟩
      · exact .inl ⟨b,w,m,u⟩
      exact .inr ⟨b,w,m,u⟩
    rintro (⟨b,w,m,u⟩|⟨b,w,m,u⟩)
    · exact ⟨b,w,.inl m,u⟩
    exact ⟨b,w,.inr m,u⟩
  rw [eq,old_exact,words_exact f true (.inr rfl)]
  simp [Target,Doubled,Copy,Filled,Unite]

def start (f : Formula) : Site :=
  ⟨probeK f,-block f (exponent f.n)-(stationM f+mult f (exponent f.n)+1),
    3-phase (probeK f)⟩
def stop (f : Formula) : Site :=
  ⟨probeK f,-block f (exponent f.n)-(stationM f+mult f (exponent f.n)+1),
    H f-3-phase (probeK f)⟩

theorem starting (f : Formula) : start f = entry (geom f) := by
  simp only [start,entry,probe,site,geom_col (first_anchor f).2.1,column,colM,
    root_index (first_anchor f).2.1]
theorem stopping (f : Formula) : stop f = exit (geom f) := by
  simp only [stop,exit,probe,site,geom_col (first_anchor f).2.1,column,colM,
    root_index (first_anchor f).2.1]

variable {E : Site → Site → Prop}

def RankCount (f : Formula) (E : Site → Site → Prop) (ws : List Word) :=
  Count (Allowed f ws) (Walk E (Allowed f ws))

theorem rank_truth (f : Formula) (t : Track E) :
    Walk E (Allowed f (words f false 0)) (start f) (stop f) ↔ Truth f := by
  rw [old_exact,starting,stopping]; exact (decoder f).root_iff t

theorem rank_counts (f : Formula) (t : Track E) :
    ∃ c b, RankCount f E (words f false 0) c ∧ RankCount f E (words f true 0) b ∧
    RankCount f E (parallelCopy f) (c+b) ∧
    ((Truth f ∧ c = b) ∨ (¬ Truth f ∧ c = b+1)) := by
  rw [RankCount,RankCount,RankCount,old_exact,new_exact,both_exact]
  exact (decoder f).all_counts t

theorem rank_parity_read (t : Track E) {n : Nat} (h : RankCount f E (parallelCopy f) n) :
    (Truth f ↔ n%2 = 0) ∧ (¬ Truth f ↔ n%2 = 1) := by
  rw [RankCount,both_exact] at h
  exact (decoder f).parity t h

end Wiring.Frame

import RailBranch

/-! A single control table for all input words. The empty command
runs the real decoder, including the syntax and legality checks. -/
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
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}

def read (w : Word) := (Reader.payload w).prog
def valid (w : Word) := Reader.accepts w && Classify.legal (read w)
def boot (w : Word) :=
  if valid w then invoke (rootJob (read w)) finish else done [false]

theorem valid_read {w : Word} (v : valid w=true) :
    readBits3 w=some (read w) ∧ (read w).Legal := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  exact ⟨by rw [Reader.read_eq,ite_eq_left a];rfl,(Classify.legal_iff _).mp b⟩

theorem accepts_book (s : Book) : valid s.word=true ∧ read s.word=s.obj := by
  have e := s.decoded
  rw [Reader.read_eq] at e
  split at e
  · rename_i h
    have l : read s.word = s.obj := Option.some.inj e
    exact ⟨Bool.and_eq_true_iff.mpr ⟨h,l.symm ▸ (Classify.legal_iff _).mpr s.ok⟩,l⟩
  contradiction

def entry := family (V:=Word) id (fun _ => []) boot

theorem entry_quick : Quick entry := by
  apply family_quick
  intro X E u a _
  have v : Bit E (fun x => valid (u x)) :=
    (Reader.accepts_fast a).and (Reader.payload_fast a).legal
  apply Written.branch v
  · let e := E.restrict (fun x => valid (u x)=true)
    have b (x : {x // valid (u x)=true}) := valid_read x.property
    have p := of_word (a.lift e) (fun x => (b x).1) (fun x => (b x).2)
    apply (Written.invoke (root_fast p (a.lift e) (fun x => (b x).1)) (.const finish)).eq
    intro x;rw [boot,ite_eq_left x.property]
  apply (Written.done (.const [false])).eq
  intro x;rw [boot,x.property];rfl

def control (σ : Bool) : Return.Rule :=
  start entry (Return.table [relay,scanning,joining σ,batching,pending,copying,entering,descending,
    gridding,concluding])

theorem control_quick (σ : Bool) : Quick (control σ) := by
  apply Quick.start entry_quick
  exact Quick.pair relay_quick (Quick.pair scanning_quick (Quick.pair (joining_quick σ)
    (Quick.pair batching_quick (Quick.pair pending_quick (Quick.pair copying_quick
      (Quick.pair entering_quick (Quick.pair descending_quick (Quick.pair gridding_quick
        (Quick.pair concluding_quick impossible_quick)))))))))

theorem start_ok (σ : Bool) (w : Word) : control σ w [] (boot w) :=
  ⟨w,rfl,rfl,rfl⟩

theorem echo_ok (σ : Bool) (w y : Word) : control σ w (echo++y) (done y) :=
  ⟨(w,y),rfl,rfl,rfl⟩

theorem scan_ok (σ : Bool) (w : Word) (a n : Nat) :
    control σ w (callOn scan a n) (scanStep w a n) :=
  ⟨(w,a,n),rfl,rfl,rfl⟩

theorem merge_ok (σ : Bool) (s : Book) (j : Nat) (h : j<lengthY s.obj) (b : Bool) (p q : Cell s) :
    control σ s.word (merge j b (data s p) ++ data s q) (done (data s (combined s σ j b p q))) := by
  simp only [merge,List.append_assoc,List.cons_append,wrap_append,List.nil_append]
  exact ⟨⟨s,j,b,p,q,h⟩,rfl,rfl,rfl⟩

theorem group_ok (σ : Bool) (w pre : Word) (L : List Run) :
    control σ w (group pre L) (batchStep w pre L) :=
  ⟨(w,pre,L),rfl,rfl,rfl⟩

theorem first_ok (σ : Bool) (w : Word) (z : Run) (t y : Word) :
    control σ w (afterFirst z t ++ y) (later z t y) := by
  simp only [afterFirst,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨(w,z,t,y),rfl,rfl,rfl⟩

theorem power_ok (σ : Bool) (s : Book) (m : Nat) (t : Word) (p : Cell s) (l : Border.Short p) :
    control σ s.word (powerUp m t ++ data s p)
      (invoke t (merge 0 false (data s (many s m p)))) := by
  simp only [powerUp,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨⟨s,m,t,p,l⟩,rfl,rfl,rfl⟩

theorem segment_ok (σ : Bool) (s : Book) (a n : Nat) (h : a+n≤H s.obj) :
    control σ s.word (callOn segment a n) (enter s.obj a n) :=
  ⟨⟨s,a,n,h⟩,rfl,rfl,rfl⟩

theorem dive_ok (σ : Bool) (w : Word) (e d : Nat) (S : List Nat) (h : S.Nodup) (a n : Nat) :
    control σ w (callOn (recur e d S) a n) (dive e d S a n) := by
  simp only [callOn,recur,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨⟨w,e,d,S,h,a,n⟩,rfl,rfl,rfl⟩

theorem grid_ok (σ : Bool) (s : Book) (t : Nat) (pre : Word) (a n : Nat) (h : a+n≤H s.obj) :
    control σ s.word (callOn (splitAt t pre) a n) (sectionStep s.obj t pre a n) := by
  simp only [callOn,splitAt,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨(⟨s,a,n,h⟩,t,pre),rfl,rfl,rfl⟩

theorem finish_ok (σ : Bool) (s : Book) (p : Cell s)
    (h : (Border.readResult p).1 < 2^bits s.word) :
    control σ s.word (finish ++ data s p) (done (Border.output (Border.readResult p))) :=
  ⟨⟨s,p,h⟩,rfl,rfl,rfl⟩

end Engine
end Rail
end Uniform

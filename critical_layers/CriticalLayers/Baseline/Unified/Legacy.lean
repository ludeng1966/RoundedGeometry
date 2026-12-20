import Unified.IEEEBridge
import Unified.Canonical
import RN32Proof.ParsedSolver

/-! Common program for the original clipped binary32 predicate,
including the continuous inputs of the rational statement interface. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

def testGate (s : Stmt) (hd : 0 < Dim s) (w : Nat) (i : Fin (Dim s)) : Gate (Dim s) :=
  let r := s.words[w]![i.val-1]!
  ⟨i,⟨0,hd⟩,binary32,r.a,r.b⟩

def row (s : Stmt) (hd : 0 < Dim s) (w : Nat) :=
  ((List.finRange (Dim s)).filter fun i => i.val != 0).map (testGate s hd w)

def program (D : DenQ) (c : Scene s) (hd : 0 < Dim s) : Program (Dim s) :=
  ⟨fun _ => binary32,pinsRatD D c.l,pinsRatD D c.h,(List.range s.words.size).map (row s hd)⟩

theorem finite_cell {l h : Int} {x : K} {i : Int} (ok : sceneBandD D l h)
    (inBox : valQ D l ≤ x ∧ x ≤ valQ D h) (r : AtRankD (wallAxisD dyadicD) i x) :
    Frame.FiniteRank binary32 i := by
  have low := val_order (K:=K) D _ _ ok.1
  have high := val_order (K:=K) D _ _ ok.2.2
  rw [vw] at low high
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD] at r
  rw [Frame.FiniteRank,top32]
  constructor
  · by_cases a : i ≤ -top-1
    · have := (emb_leD (wall_embD (K:=K)) _ _).mpr a
      grind
    omega
  by_cases a : top ≤ i-1
  · have := (emb_leD (wall_embD (K:=K)) _ _).mpr a
    grind
  omega

theorem pass_gate (hd : 0 < Dim s) (w : Nat) (v : Point (Dim s)) (i : Fin (Dim s))
    (ok : Valid s.words[w]![i.val-1]!.a ∧ Valid s.words[w]![i.val-1]!.b) :
    (testGate s hd w i).Pass (Gate.centres K (fun _ => binary32) v) ↔
    (s.words[w]![i.val-1]!).has (plus (q (v i)+q (v ⟨0,hd⟩))) = true := by
  simp only [Gate.Pass,testGate,Gate.centres,addition_exact,Seg.has,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨_,eq⟩,a,b⟩
    exact eq.symm ▸ And.intro a b
  intro h
  refine ⟨_,⟨?_,rfl⟩,h⟩
  unfold Valid at *
  omega

theorem pass_rows (hd : 0 < Dim s) (v : Point (Dim s)) (ok : ValidWordsD s) :
    (∃ w ∈ (List.range s.words.size).map (row s hd),
      ∀ g ∈ w, g.Pass (Gate.centres K (fun _ => binary32) v)) ↔ GuardD s hd v := by
  simp only [List.mem_map,List.mem_range,GuardD]
  constructor
  · rintro ⟨_,⟨w,u,rfl⟩,r⟩
    refine ⟨w,u,fun i a => (pass_gate (K:=K) hd w v i (ok w u i a)).mp (r _ ?_)⟩
    exact List.mem_map.mpr ⟨i,by simp [a],rfl⟩
  rintro ⟨w,u,r⟩
  refine ⟨row s hd w,⟨w,u,rfl⟩,?_⟩
  intro g m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  have a : i.val ≠ 0 := by simpa using h
  exact (pass_gate hd w v i (ok w u i a)).mpr (r i a)

theorem region (hd : 0 < Dim s) (ok : SceneFiniteD D c) (words : ValidWordsD s) :
    (program D c hd).Region (K:=K) = RegionQ D c := by
  funext x
  apply propext
  simp only [Program.Region,program,pinsRatD,tickRatD,rat_valD,pass_rows (K:=K) hd _ words,RegionQ]
  constructor
  · rintro ⟨a,v,r,w⟩
    exact ⟨a,hd,v,fun i => (rank_exact ..).mpr (r i).2,w⟩
  rintro ⟨a,_,v,r,w⟩
  exact ⟨a,v,fun i => ⟨finite_cell (ok i) (a i) (r i),(rank_exact ..).mp (r i)⟩,w⟩

def solve (D : DenQ) (c : Scene s) (hd : 0 < Dim s) :=
  (program D c hd).diagram.solve (pinsRatD D c.p) (pinsRatD D c.b)

theorem answer (complete : CompleteD K) (hd : 0 < Dim s) (ok : SceneFiniteD D c)
    (words : ValidWordsD s) :
    AnswerSpecD (RegionQ (K:=K) D c) (lift D c.p) (lift D c.b) (solve D c hd) := by
  have a := (program D c hd).correct complete hd (pinsRatD D c.p) (pinsRatD D c.b)
  rw [region hd ok words,embed_pinD,embed_pinD] at a
  exact a

theorem agree (complete : CompleteD K) (hd : 0 < Dim s) (ok : SceneFiniteD D c)
    (words : ValidWordsD s) : solve D c hd = cachedSceneD D c := by
  rw [cached_sceneD ok]
  exact (answer complete hd ok words).unique (scene_solverD complete hd ok)

end Legacy
end Unified

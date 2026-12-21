import TapeControl

/-! Linear-time clearing, reversal, and copying of a binary stack.
Each auxiliary stack is empty again on return. -/
namespace Uniform
open Counting

def drain (i : Nat) := Code.loop (more i) (pop i)
def transfer (i j : Nat) := Code.loop (more i)
  (.cond (high i) (push j true) (push j false) ;; pop i)
def duplicate (i j k : Nat) := Code.loop (more i)
  (.cond (high i) (push j true ;; push k true) (push j false ;; push k false) ;; pop i)
def copy (i j k : Nat) := transfer i k ;; duplicate k i j
def send (i j k : Nat) := transfer i k ;; transfer k j

variable {i j k n : Nat} {s t : Bank} {x y z : Word} {b : Bool}

theorem Runs.drain_ok (e : s i = x) :
    Runs (drain i) s (set s i []) (x.length*2+1) := by
  induction x generalizing s with
  | nil =>
    rw [← e,set_self,e]
    exact .exit (by simp [Test.on,more,e])
  | cons a x ih =>
    have g := ih (at_set s i x)
    rw [set_set] at g
    have r := Runs.again (t:=more i) (by simp [Test.on,more,e]) (Runs.pop_ok e) g
    exact r.moreTime (by simp; omega)

theorem Runs.mirror_one (e : s i = b::x) (j : Nat) :
    Runs (.cond (high i) (push j true) (push j false)) s (set s j (b::s j)) 2 := by
  cases b
  · exact .no (by simp [Test.on,high,e]) _ (.push_ok rfl _)
  exact .yes (by simp [Test.on,high,e]) (.push_ok rfl _) _

theorem Runs.mirror_two (e : s i = b::x) (ne : j ≠ k) :
    Runs (.cond (high i) (push j true ;; push k true) (push j false ;; push k false))
      s (set (set s j (b::s j)) k (b::s k)) 3 := by
  have u := Runs.seq (Runs.push_ok (i:=j) (s:=s) rfl b)
    (Runs.push_ok (off_set s (b::s j) (Ne.symm ne)) b)
  cases b
  · exact .no (by simp [Test.on,high,e]) _ u
  exact .yes (by simp [Test.on,high,e]) u _

theorem Runs.transfer_ok (a : i ≠ j) (e : s i = x) (f : s j = y) :
    Runs (transfer i j) s (set (set s i []) j (x.reverse++y)) (x.length*4+1) := by
  induction x generalizing s y with
  | nil =>
    have z : set s i [] = s := e ▸ set_self s i
    rw [z,List.reverse_nil,List.nil_append,← f,set_self]
    exact .exit (by simp [Test.on,more,e])
  | cons b x ih =>
    have u := Runs.seq (Runs.mirror_one e j)
      (Runs.pop_ok ((off_set s (b::s j) a).trans e))
    have v := ih (at_set (set s j (b::s j)) i x)
      ((off_set _ x (Ne.symm a)).trans (at_set ..))
    have r := Runs.again (t:=more i) (by simp [Test.on,more,e]) u v
    rw [set_set,disjoint s _ [] (Ne.symm a),set_set,f] at r
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact r.moreTime (by simp; omega)

theorem Runs.duplicate_ok (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (e : s i = x) (f : s j = y) (g : s k = z) :
    Runs (duplicate i j k) s (set (set (set s i []) j (x.reverse++y)) k (x.reverse++z))
      (x.length*5+1) := by
  induction x generalizing s y z with
  | nil =>
    have l : set s i [] = s := e ▸ set_self s i
    rw [l,List.reverse_nil,List.nil_append,List.nil_append,← f,← g,set_self,set_self]
    exact .exit (by simp [Test.on,more,e])
  | cons h x ih =>
    let q := set (set s j (h::s j)) k (h::s k)
    have l : q i = h::x := by simp [q,a,b,e]
    have u := Runs.seq (Runs.mirror_two e c) (Runs.pop_ok l)
    have v := ih (at_set q i x)
      (show set q i x j = h::s j by simp [q,Ne.symm a,c])
      (show set q i x k = h::s k by simp [q,Ne.symm b])
    have r := Runs.again (t:=more i) (by simp [Test.on,more,e]) u v
    unfold q at r
    rw [set_set,disjoint _ _ [] (Ne.symm b),disjoint s _ [] (Ne.symm a),
      disjoint (set (set s i []) _ _) _ _ (Ne.symm c),set_set,set_set,f,g] at r
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact r.moreTime (by simp; omega)

theorem Runs.copy_ok (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (e : s i = x) (f : s j = y) (g : s k = []) :
    Runs (copy i j k) s (set s j (x++y)) (x.length*9+2) := by
  have u := Runs.transfer_ok b e g
  rw [List.append_nil] at u
  have r := u.seq (Runs.duplicate_ok (Ne.symm b) (Ne.symm c) a (at_set ..)
    (by simp [b] : set (set s i []) k x.reverse i=[])
    (by simp [Ne.symm a,c,f] : set (set s i []) k x.reverse j=y))
  rw [set_set,disjoint s _ [] b,show set s k [] = s from g ▸ set_self s k,set_set,List.reverse_reverse,
    List.append_nil,show set s i x = s from e ▸ set_self s i,List.length_reverse] at r
  exact r.moreTime (by omega)

theorem Runs.send_ok (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (e : s i = x) (f : s j = y) (g : s k = []) :
    Runs (send i j k) s (set (set s i []) j (x++y)) (x.length*8+2) := by
  have u := Runs.transfer_ok b e g
  rw [List.append_nil] at u
  have r := u.seq (Runs.transfer_ok (Ne.symm c) (at_set ..)
    (by simp [Ne.symm a,c,f] : set (set s i []) k x.reverse j=y))
  rw [set_set,disjoint s _ [] b,show set s k [] = s from g ▸ set_self s k,List.reverse_reverse,List.length_reverse] at r
  exact r.moreTime (by omega)

end Uniform

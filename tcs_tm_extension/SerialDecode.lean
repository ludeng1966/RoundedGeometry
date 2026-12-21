import SerialFields

/-! Read the complete stream with a clock. Header comparisons,
creating the three projections and unpacking each row are charged
on the path that calls them. -/
namespace Unified.Rails.Endpoint.SerialRead
open Bits Upper
variable {α β : Type} {A : Codec α} {B : Codec β} {f : Reader α} {g : Reader β}
variable {n m a b : Nat} {s t : Stream}

def listRead (f : Reader α) : Nat → Reader (List α)
  | 0,_ => (none,1)
  | _+1,[] => (none,1)
  | _+1,false::s => (some ([],s),1)
  | k+1,true::s =>
    let p := f s
    match p.1 with
    | none => (none,p.2+1)
    | some (x,t) =>
      let z := listRead f k t
      (z.1.map fun y => (x::y.1,y.2),p.2+z.2+1)

theorem list_read (u : Sim n f A a) (k : Nat) (l : s.length≤n) :
    (listRead f k s).1=rowsGet A k s ∧ Suffix s (rowsGet A k s) ∧
    (listRead f k s).2 ≤ 1+k*(a+1) := by
  induction k generalizing s with
  | zero => exact ⟨rfl,trivial,Nat.le_add_right ..⟩
  | succ k ih =>
    cases s with
    | nil => exact ⟨rfl,trivial,Nat.le_add_right ..⟩
    | cons b s =>
      rw [List.length_cons] at l
      cases b
      · exact ⟨rfl,Nat.le_succ _,Nat.le_add_right ..⟩
      obtain ⟨e,r,g⟩ := u s (by omega)
      cases z : A.get s with
      | none =>
        simp only [listRead,e,z,rowsGet,bind,Option.bind,Suffix,Nat.succ_mul k]
        exact ⟨trivial,trivial,by omega⟩
      | some v =>
        obtain ⟨x,t⟩ := v
        rw [z] at r
        change t.length ≤ s.length at r
        obtain ⟨d,p,h⟩ := ih (s:=t) (by omega)
        cases l : rowsGet A k t with
        | none =>
          simp only [listRead,e,z,d,l,rowsGet,bind,Option.bind,Suffix,Option.map_none,Nat.succ_mul k]
          exact ⟨trivial,trivial,by omega⟩
        | some q =>
          obtain ⟨xs,q⟩ := q
          rw [l] at p
          simp only [listRead,e,z,d,l,rowsGet,bind,Option.bind,Option.map_some,Nat.succ_mul k]
          exact ⟨rfl,Nat.le_trans p (by simp;omega),by omega⟩

def getList (f : Reader α) : Reader (List α) := fun s =>
  let t := listRead f s.length s
  (t.1,t.2+s.length+1)

def listMax (n a : Nat) := 1+n*(a+1)+n+1

theorem sequence_ok (h : Sim n f A a) : Sim n (getList f) (sequence A) (listMax n a) := by
  intro s l
  obtain ⟨e,p,q⟩ := list_read h s.length l
  have t := Nat.mul_le_mul_right (a+1) l
  refine ⟨e,p,?_⟩
  dsimp only [getList,listMax];omega

def getHeader := both runUnary (both (signRead runUnary) (signRead runUnary))
def getPoint (n : Nat) := both (getRat n) (both (getRat n) (getRat n))
def getRow := both (signRead getBin)
  (both (signRead getBin) (both (signRead getBin) (signRead getBin)))
def getPositions (n : Nat) :=
  let x := both (getPoint n) (getPoint n)
  both x x
def getFields (n : Nat) := both getHeader (both (getPositions n) (getList getRow))

def headMax (n : Nat) := 3*n+13
def rowMax (n : Nat) := 4*intMax n+3
def posMax (n : Nat) := 12*ratMax n+11
def fieldsMax (n : Nat) := headMax n+(posMax n+listMax n (rowMax n)+1)+1

theorem field_ok (n : Nat) : Sim n (getFields n) fieldCode (fieldsMax n) := by
  have u := unary_ok n
  have v := sign_ok u
  have r := sign_ok (binary_ok n)
  have q := rat_ok n
  have p := both_ok q (both_ok q q)
  have t := both_ok p p
  have x : Sim n getHeader headerCode (headMax n) := by
    rw [show headMax n = n+1+((1+(n+1)+1+1+1)+(1+(n+1)+1+1+1)+1)+1 by unfold headMax;omega]
    exact both_ok u (both_ok v v)
  have y : Sim n getRow rowCode (rowMax n) := by
    rw [show rowMax n = intMax n+(intMax n+(intMax n+intMax n+1)+1)+1 by unfold rowMax;omega]
    exact both_ok r (both_ok r (both_ok r r))
  have z : Sim n (getPositions n) positionsCode (posMax n) := by
    let a := ratMax n+(ratMax n+ratMax n+1)+1
    rw [show posMax n = (a+a+1)+(a+a+1)+1 by unfold posMax a;omega]
    exact both_ok t t
  exact both_ok x (both_ok z (sequence_ok y))

def decode (s : Stream) : Option Instance × Nat :=
  let r := getFields s.length s
  match r.1 with
  | some ((u,v,ws),[]) =>
    let x := (readFormat u).map fun F => unpack F v ws
    (x,r.2+ws.length+8+s.length)
  | _ => (none,r.2+1+s.length)

def decodeMax (n : Nat) := fieldsMax n+2*n+8

theorem decode_ok (s : Stream) :
    (decode s).1 = readBits3 s ∧ (decode s).2 ≤ decodeMax s.length := by
  obtain ⟨g,_,z⟩ := field_ok s.length s (Nat.le_refl _)
  cases h : fieldCode.get s with
  | none =>
    simp only [decode,g,h,readBits3,bind,Option.bind,decodeMax]
    exact ⟨trivial,by omega⟩
  | some r =>
    obtain ⟨⟨u,v,ws⟩,t⟩ := r
    have len : ws.length < s.length := by
      obtain ⟨a,p,b⟩ := pair_split h
      obtain ⟨q,y,m⟩ := pair_split b
      have i := (Bounds.pair (unary_bound s.length) (Bounds.pair (exp_bound _) (exp_bound _))
        (Nat.le_refl _) p).1
      have j := (Bounds.pair (Bounds.pair (point_bound _) (point_bound _))
        (Bounds.pair (point_bound _) (point_bound _)) i y).1
      have w := Wiring.Phase.Guards.Front.Cost.decoded_rows rowCode q.length (t:=q) (L:=ws) (u:=t) m
      omega
    cases t <;> simp only [decode,g,h,readBits3,bind,Option.bind,decodeMax]
    · exact ⟨by cases readFormat u <;> rfl,by omega⟩
    exact ⟨trivial,by omega⟩

end Unified.Rails.Endpoint.SerialRead

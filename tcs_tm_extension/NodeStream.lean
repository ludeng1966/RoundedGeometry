import NodeGeometry
import TapeFields

/-! Each gate has one opcode and two fixed-width operands. The root is
the last address. The gate count can be recovered from the stream length. -/
open Uniform
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}

def encode (k : Nat) : Node → Word
  | .load j => false :: (digits k j ++ digits k 0)
  | .combine a b => true :: (digits k a ++ digits k b)

def decode (k : Nat) (v : Word) : Node :=
  let l := val (v.tail.take k)
  let u := val (v.tail.drop k)
  if v.headD false then .combine l u else .load l

theorem encode_size (k : Nat) (d : Node) : (encode k d).length = 2*k+1 := by
  cases d <;> simp [encode] <;> omega

theorem decode_ok (h : Node.Safe N i d) (v : N < 2^k) (r : i < 2^k) :
    decode k (encode k d)=d := by
  have l (j b : Nat) : (digits k j ++ digits k b).take k=digits k j := by
    simp
  have u (j b : Nat) : (digits k j ++ digits k b).drop k=digits k b := by
    simp
  cases d with
  | load j =>
    have z : j<2^k := Nat.lt_trans h v
    simp [decode,encode,l,val_digits z]
  | combine a b =>
    have z : a<2^k := Nat.lt_of_le_of_lt h.1 r
    have y : b<2^k := Nat.lt_of_le_of_lt h.2 r
    simp [decode,encode,l,u,val_digits z,val_digits y]

def payload (k : Nat) (T : Table) (i : Nat) := encode k (T[i]?.getD (.load 0))
def write (k : Nat) (T : Table) := fields T.size (payload k T)
def fetch (k : Nat) (v : Word) (i : Nat) := decode k (field v i (2*k+1))
def read (k : Nat) (v : Word) : Root :=
  let n := v.length / (2*k+1)
  ⟨((List.range n).map (fetch k v)).toArray,n⟩

theorem write_size (k : Nat) (T : Table) : (write k T).length=T.size*(2*k+1) :=
  fields_length (fun _ _ => encode_size ..)

theorem fetch_ok (w : Wired N T) (v : N < 2^k) (z : T.size < 2^k) (h : i<T.size) :
    fetch k (write k T) i=T[i] := by
  rw [fetch,write,field_read (q:=payload k T) (fun _ _ => encode_size ..) h,
    payload,Array.getElem?_eq_getElem h,Option.getD_some]
  exact decode_ok (w i h) v (Nat.lt_trans h z)

theorem read_write (w : Wired N T) (v : N < 2^k) (z : T.size < 2^k) :
    read k (write k T)=⟨T,T.size⟩ := by
  simp only [read,write_size,Nat.mul_div_cancel _ (Nat.succ_pos _)]
  congr 1
  apply Array.ext
  · simp
  intro i a b
  simpa using fetch_ok w v z b

end Wiring.Phase.Slices.Graph
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Wiring.Phase.Slices DAG Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Bits.Stream} {σ : Bool}

def circuitStream (s : Bits.Stream) := (circuitBits s).map
  (fun r => Graph.write (s.length+2) r.code)

theorem stream_ok (h : readBits3 s=some I) (ok : I.Legal) :
    ∃ v, circuitStream s=some v ∧ v.length=nodes s I*(2*s.length+5) ∧
      Graph.read (s.length+2) v=circuit I := by
  obtain ⟨z,l⟩ := circuit_bits h ok
  rw [circuitStream,(circuit_read h ok).1,Option.map_some]
  refine ⟨_,rfl,?_,?_⟩
  · rw [Graph.write_size,circuit_size,nodes_eq h ok,show 2*(s.length+2)+1=2*s.length+5 by omega]
  rw [Graph.read_write (circuit_safe I).1 l z,← circuit_last I]

end Wiring.Phase.Guards.Front

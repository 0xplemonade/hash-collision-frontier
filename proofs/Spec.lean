import Sha2ScheduleAndRecords
import Blake3
import Keccak

namespace HashFrontier.Spec
open Sha2 Blake3 Keccak

/-- All predicates must refer to the same cases. `prior` is the union of
    comparable published exclusions; a gain needs a separating case. -/
def Gain {α : Type} (possible prior candidate : α → Prop) : Prop :=
  (∀ x, candidate x → ¬ possible x) ∧ (∀ x, prior x → candidate x) ∧
  ∃ x, candidate x ∧ ¬ prior x

-- Byte-aligned messages fitting one block. Digests are big-endian numerals
-- in wire order, including leading zeros to 32 bytes.
abbrev Msg (limit : Nat) := { m : List UInt8 // m.length ≤ limit }
def be (m : List UInt8) := m.foldl (fun a b => a*256 + b.toNat) 0
def le (n v : Nat) := (List.range n).map fun i => UInt8.ofNat (v >>> (8*i))

def blakeState (r : Nat) (m : Msg 64) : St16 :=
  let w i := UInt32.ofNat (be (((m.val ++ List.replicate 64 0).drop (4*i)).take 4 |>.reverse))
  let block : St16 := ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12,w 13,w 14,w 15⟩
  let init := {dlSA with v14 := UInt32.ofNat m.val.length}
  ((List.range r).foldl (fun (s,b) _ => (b3Round s b, b3Perm b)) (init,block)).1

def lanes (v : St16) : Fin 8 → UInt32 × UInt32
  | 0 => (v.v0,v.v8)  | 1 => (v.v1,v.v9)
  | 2 => (v.v2,v.v10) | 3 => (v.v3,v.v11)
  | 4 => (v.v4,v.v12) | 5 => (v.v5,v.v13)
  | 6 => (v.v6,v.v14) | 7 => (v.v7,v.v15)

def foldWords (v : St16) (i : Fin 8) := (lanes v i).1 ^^^ (lanes v i).2
def wire (f : Fin 8 → UInt32) := be ((List.ofFn f).flatMap fun a => le 4 a.toNat)
def blake (r : Nat) (m : Msg 64) := wire (foldWords (blakeState r m))

def spongePad (m : Msg 135) := m.val ++ (if m.val.length = 135 then [0x86] else
    [6] ++ List.replicate (134-m.val.length) 0 ++ [128])

def absorb (m : Msg 135) :=
  let bytes := spongePad m
  let lanes := (List.range 17).map fun i => UInt64.ofNat (be (((bytes.drop (8*i)).take 8).reverse))
  lanes ++ List.replicate 8 0

def spongeState (r : Nat) (m : Msg 135) := (rcGenAux r 1).foldl kRound (absorb m)

def sponge (r : Nat) (m : Msg 135) :=
  let a := spongeState r m
  be ((a.take 4).flatMap fun x => le 8 x.toNat)

abbrev Block := Fin 16 → BitVec 32
def pad (m : Msg 55) : Block :=
  let b := m.val ++ [128] ++ List.replicate (55-m.val.length) 0 ++ (le 8 (8*m.val.length)).reverse
  fun i => BitVec.ofNat 32 (be ((b.drop (4*i.val)).take 4))

def words (b : Block) := sha2Sched s0 s1 (fun t => b ⟨t%16, by omega⟩)
def constants := (firstPrimesAux 64 2 320).map cbrt32Frac
def trace (b : Block) :=
  let v i := (IV32.getD i 0).toBitVec
  let u (x : BitVec 32) := x.toNat.toUInt32
  sha2Run (w := 32)
    (fun t e f g h => (u h + S1_32 (u e) + ch32 (u e) (u f) (u g) + constants.getD t 0).toBitVec)
    (fun a b c => (S0_32 (u a) + maj32 (u a) (u b) (u c)).toBitVec)
    ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩ (words b)

def sha (r : Nat) (b : Block) :=
  let s := trace b r
  let d := [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].zipWith (fun a iv => a.toNat.toUInt32 + iv) IV32
  be (d.flatMap fun x => (le 4 x.toNat).reverse)

def H3 := blake 3
def H39 (m : Msg 55) := sha 39 (pad m)
def H40 (m : Msg 55) := sha 40 (pad m)
def H6 := sponge 6

-- Full-round boundary KATs: b3sum and Python hashlib on bytes 00,01,...
private def ramp (n : Nat) : Msg n := ⟨(List.range n).map UInt8.ofNat, by simp⟩
#guard blake 7 (ramp 64) == 0x4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98
#guard sponge 24 (ramp 135) == 0xfded8fd9d6551c601eeb3b7c6bc5e5cfd8aad1d015b7e9aaa9c9b9475231d5e2
#guard sha 64 (pad (ramp 55)) == 0x463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59
end HashFrontier.Spec

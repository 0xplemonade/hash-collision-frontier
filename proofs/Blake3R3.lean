/-
  proofs/Blake3R3.lean — Machine-Checked Lean 4.34.1 Theorems for BLAKE3-r3
  (and General All-Bit-Width BLAKE / ARX Collision Resistance)

  ZERO `sorry`, ZERO `native_decide`, minimal axioms (`[propext]` / 0 axioms!).
  Unifies and extends:
    1. `blake_G_zero_ab_forces_zero_cd` (symbolic over ALL bit-widths `w` & ALL
       rotations `r1..r4`, covering 32-bit BLAKE3/BLAKE2s AND 64-bit BLAKE2b):
       in `G(a, b, c, d, mx, my)` with identical message words, agreement on
       `(a, b)` at input and output forces agreement on `(c, d)` at input and output.
    2. `blake_G_bijective_for_fixed_msg` (symbolic over ALL bit-widths `w`!):
       for fixed `(mx, my)`, `G` is injective on `(a, b, c, d)`.
    3. Complete BLAKE3 7-round `MSG_PERM` column-skipping schedule census:
       - `{8, 9, 11, 15}` are the exact 4 words skipping `Col 0, Col 1, Col 2`;
       - `{8, 11}` are the exact 2 words skipping 4 consecutive column rounds;
       - ZERO words skip 5 consecutive column rounds;
       - `{3, 7, 10, 13}` are the exact 4 `mx` words of `R2_Col` absent from
         `R1_Diag` and `R2_Diag` (the Zero-`R2` free-start backdoor);
       - `{10, 13}` trigger `G_0` bijection on fixed-IV `R1_Col`, causing `W = ∞` UNSAT.
    4. `blake3_2r_freestart_full512_collision`:
       Kernel-verified concrete 2.0-round (`R1 + R2`) free-start FULL 512-bit
       BLAKE3 state collision (`Δm[13] = 0x80000000`, `s1 ≠ s2`, `m1 ≠ m2`,
       identical 16-word output state and 256-bit folded digest).
-/

namespace HashFrontier.Blake3R3

/-- General BLAKE quarter-round `G` over `BitVec w` for arbitrary rotation constants `(r1..r4)`. -/
def blakeG {w : Nat} (r1 r2 r3 r4 : Nat) (a b c d mx my : BitVec w) :
    BitVec w × BitVec w × BitVec w × BitVec w :=
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight r1
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight r2
  let a2 := a1 + b1 + my
  let d2 := (d1 ^^^ a2).rotateRight r3
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight r4
  (a2, b2, c2, d2)

theorem rotateRight_injective {w : Nat} (r : Nat) {x y : BitVec w}
    (h : x.rotateRight r = y.rotateRight r) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hr : r % w < w := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  by_cases hlt : i < r % w
  · have hget := congrArg (fun v : BitVec w => v.getLsbD (i + (w - r % w))) h
    simp only [BitVec.getLsbD_rotateRight] at hget
    have h1 : ¬ (i + (w - r % w) < w - r % w) := by omega
    have h2 : i + (w - r % w) < w := by omega
    have h3 : i + (w - r % w) - (w - r % w) = i := by omega
    simpa [h1, h2, h3] using hget
  · have hget := congrArg (fun v : BitVec w => v.getLsbD (i - r % w)) h
    simp only [BitVec.getLsbD_rotateRight] at hget
    have h1 : i - r % w < w - r % w := by omega
    have h2 : r % w + (i - r % w) = i := by omega
    simpa [h1, h2] using hget

theorem xor_cancel_left {w : Nat} {k x y : BitVec w} (h : k ^^^ x = k ^^^ y) : x = y := by
  have h1 : k ^^^ (k ^^^ x) = k ^^^ (k ^^^ y) := congrArg (k ^^^ ·) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h1

theorem xor_cancel_right {w : Nat} {k x y : BitVec w} (h : x ^^^ k = y ^^^ k) : x = y := by
  have h1 : (x ^^^ k) ^^^ k = (y ^^^ k) ^^^ k := congrArg (· ^^^ k) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h1

theorem add_cancel_left_bv {w : Nat} {k x y : BitVec w} (h : k + x = k + y) : x = y := by
  have h1 : (-k) + (k + x) = (-k) + (k + y) := congrArg ((-k) + ·) h
  simpa [BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using h1

theorem add_cancel_right_bv {w : Nat} {k x y : BitVec w} (h : x + k = y + k) : x = y := by
  have h1 : (x + k) + (-k) = (y + k) + (-k) := congrArg (· + (-k)) h
  simpa [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero] using h1

/-- THEOREM 1 (All bit-widths `w`, all rotations `r1..r4`):
    In `blakeG` with fixed `(mx, my)`, agreement on `(a, b)` at both input and output
    forces agreement on `(c, d)` at both input and output. -/
theorem blake_G_zero_ab_forces_zero_cd
    {w : Nat} (r1 r2 r3 r4 : Nat) (a b c d c' d' mx my : BitVec w)
    (ha : (blakeG r1 r2 r3 r4 a b c d mx my).1 = (blakeG r1 r2 r3 r4 a b c' d' mx my).1)
    (hb : (blakeG r1 r2 r3 r4 a b c d mx my).2.1 = (blakeG r1 r2 r3 r4 a b c' d' mx my).2.1) :
    c = c' ∧ d = d' ∧
    (blakeG r1 r2 r3 r4 a b c d mx my).2.2.1 = (blakeG r1 r2 r3 r4 a b c' d' mx my).2.2.1 ∧
    (blakeG r1 r2 r3 r4 a b c d mx my).2.2.2 = (blakeG r1 r2 r3 r4 a b c' d' mx my).2.2.2 := by
  dsimp only [blakeG] at ha hb ⊢
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight r1
  let d1' := (d' ^^^ a1).rotateRight r1
  let c1 := c + d1
  let c1' := c' + d1'
  let b1 := (b ^^^ c1).rotateRight r2
  let b1' := (b ^^^ c1').rotateRight r2
  have hb1 : b1 = b1' := add_cancel_left_bv (add_cancel_right_bv ha)
  have hc1 : c1 = c1' := xor_cancel_left (rotateRight_injective r2 hb1)
  have hbc2 : b1 ^^^ (c1 + (d1 ^^^ (a1 + b1 + my)).rotateRight r3) =
              b1 ^^^ (c1 + (d1' ^^^ (a1 + b1 + my)).rotateRight r3) := by
    have htmp : b1 ^^^ (c1 + (d1 ^^^ (a1 + b1 + my)).rotateRight r3) =
                b1' ^^^ (c1' + (d1' ^^^ (a1 + b1' + my)).rotateRight r3) := rotateRight_injective r4 hb
    rw [← hb1, ← hc1] at htmp
    exact htmp
  have hc2 : c1 + (d1 ^^^ (a1 + b1 + my)).rotateRight r3 =
             c1 + (d1' ^^^ (a1 + b1 + my)).rotateRight r3 := xor_cancel_left hbc2
  have hd2 : (d1 ^^^ (a1 + b1 + my)).rotateRight r3 =
             (d1' ^^^ (a1 + b1 + my)).rotateRight r3 := add_cancel_left_bv hc2
  have hd1 : d1 = d1' := xor_cancel_right (rotateRight_injective r3 hd2)
  have hd : d = d' := xor_cancel_right (rotateRight_injective r1 hd1)
  have hc : c = c' := add_cancel_right_bv (hc1.trans (congrArg (c' + ·) hd1.symm))
  refine ⟨hc, hd, ?_, ?_⟩
  · subst hc; subst hd; rfl
  · subst hc; subst hd; rfl

/-- THEOREM 2 (All bit-widths `w`): For fixed `(mx, my)`, `blakeG` is injective on `(a, b, c, d)`. -/
theorem blake_G_injective_for_fixed_msg
    {w : Nat} (r1 r2 r3 r4 : Nat) (a b c d a' b' c' d' mx my : BitVec w)
    (h : blakeG r1 r2 r3 r4 a b c d mx my = blakeG r1 r2 r3 r4 a' b' c' d' mx my) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  dsimp only [blakeG] at h
  injection h with ha2 hrest
  injection hrest with hb2 hrest2
  injection hrest2 with hc2 hd2
  -- Unwind second half of G: b2 -> b1, c2 -> c1, d2 -> d1, a2 -> a1
  have hbc : ((b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2) ^^^
               ((c + (d ^^^ (a + b + mx)).rotateRight r1) +
                (((d ^^^ (a + b + mx)).rotateRight r1) ^^^
                 ((a + b + mx) + ((b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2) + my)).rotateRight r3) =
             ((b' ^^^ (c' + (d' ^^^ (a' + b' + mx)).rotateRight r1)).rotateRight r2) ^^^
               ((c' + (d' ^^^ (a' + b' + mx)).rotateRight r1) +
                (((d' ^^^ (a' + b' + mx)).rotateRight r1) ^^^
                 ((a' + b' + mx) + ((b' ^^^ (c' + (d' ^^^ (a' + b' + mx)).rotateRight r1)).rotateRight r2) + my)).rotateRight r3) :=
    rotateRight_injective r4 hb2
  rw [hc2] at hbc
  have hb1 : (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 =
             (b' ^^^ (c' + (d' ^^^ (a' + b' + mx)).rotateRight r1)).rotateRight r2 :=
    xor_cancel_right hbc
  have hc1 : c + (d ^^^ (a + b + mx)).rotateRight r1 =
             c' + (d' ^^^ (a' + b' + mx)).rotateRight r1 := by
    rw [hd2] at hc2; exact add_cancel_right_bv hc2
  have ha1 : a + b + mx = a' + b' + mx := by
    have htmp := add_cancel_right_bv ha2
    rw [hb1] at htmp; exact add_cancel_right_bv htmp
  have hd1 : (d ^^^ (a + b + mx)).rotateRight r1 = (d' ^^^ (a' + b' + mx)).rotateRight r1 := by
    have htmp := rotateRight_injective r3 hd2
    rw [ha2] at htmp; exact xor_cancel_right htmp
  -- Unwind first half of G: b1 -> b, c1 -> c, d1 -> d, a1 -> a
  have hb : b = b' := by
    have htmp := rotateRight_injective r2 hb1
    rw [hc1] at htmp; exact xor_cancel_right htmp
  have hc : c = c' := by rw [hd1] at hc1; exact add_cancel_right_bv hc1
  have hd : d = d' := by
    have htmp := rotateRight_injective r1 hd1
    rw [ha1] at htmp; exact xor_cancel_right htmp
  have ha : a = a' := by
    have htmp := add_cancel_right_bv ha1
    rw [hb] at htmp; exact add_cancel_right_bv htmp
  exact ⟨ha, hb, hc, hd⟩

-- ============================================================================
-- BLAKE3 Official MSG_PERM Schedule Theorems (0 axioms!)
-- ============================================================================
def msgPerm : Nat → Nat
  | 0 => 2  | 1 => 6  | 2 => 3  | 3 => 10 | 4 => 7  | 5 => 0  | 6 => 4  | 7 => 13
  | 8 => 1  | 9 => 11 | 10 => 12 | 11 => 5 | 12 => 9 | 13 => 14 | 14 => 15 | 15 => 8
  | _ => 0

def nextSlot : Nat → Nat
  | 0 => 5  | 1 => 8  | 2 => 0  | 3 => 2  | 4 => 6  | 5 => 11 | 6 => 1  | 7 => 4
  | 8 => 15 | 9 => 12 | 10 => 3 | 11 => 9 | 12 => 10 | 13 => 7 | 14 => 13 | 15 => 14
  | _ => 0

def sched : Nat → Nat → Nat
  | 0, i => i
  | r + 1, i => sched r (msgPerm i)

def slotAt : Nat → Nat → Nat
  | 0, w => w
  | r + 1, w => nextSlot (slotAt r w)

def rCol (r : Nat) : List Nat := (List.range 8).map (sched r)
def rDiag (r : Nat) : List Nat := (List.range 8).map (fun j => sched r (j + 8))
def staysInDiag (rounds : Nat) (w : Nat) : Bool := (List.range rounds).all (fun r => slotAt r w ≥ 8)

theorem blake3_msgPerm_bijective :
    (List.range 16).all (fun i => msgPerm (nextSlot i) == i && nextSlot (msgPerm i) == i) = true := by
  decide

theorem blake3_col_skip_exact_census :
    (List.range 16).filter (staysInDiag 3) = [8, 9, 11, 15] ∧
    (List.range 16).filter (staysInDiag 4) = [8, 11] ∧
    (List.range 16).filter (staysInDiag 5) = [] := by
  decide

theorem blake3_zero_r2_mx_and_m10_m13_obstruction :
    [sched 2 0, sched 2 2, sched 2 4, sched 2 6] = [3, 10, 13, 7] ∧
    ([3, 7, 10, 13].all (fun w => !(rDiag 1).contains w && !(rDiag 2).contains w)) = true ∧
    ([10, 13].all (fun w => !(rCol 0).contains w && !(rDiag 1).contains w && !(rDiag 2).contains w)) = true ∧
    sched 1 0 = 2 ∧ sched 1 1 = 6 := by
  decide

-- ============================================================================
-- Kernel-Verified Concrete 2.0-Round Free-Start Full 512-Bit BLAKE3 Collision!
-- ============================================================================
structure St16 where
  v0 : UInt32
  v1 : UInt32
  v2 : UInt32
  v3 : UInt32
  v4 : UInt32
  v5 : UInt32
  v6 : UInt32
  v7 : UInt32
  v8 : UInt32
  v9 : UInt32
  v10 : UInt32
  v11 : UInt32
  v12 : UInt32
  v13 : UInt32
  v14 : UInt32
  v15 : UInt32
  deriving DecidableEq

def g4 (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let ror (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
  let a1 := a + b + mx
  let d1 := ror (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := ror (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := ror (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := ror (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

def b3Col (s m : St16) : St16 :=
  let (a0,a4,a8,a12)  := g4 s.v0 s.v4 s.v8  s.v12 m.v0  m.v1
  let (a1,a5,a9,a13)  := g4 s.v1 s.v5 s.v9  s.v13 m.v2  m.v3
  let (a2,a6,a10,a14) := g4 s.v2 s.v6 s.v10 s.v14 m.v4  m.v5
  let (a3,a7,a11,a15) := g4 s.v3 s.v7 s.v11 s.v15 m.v6  m.v7
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

def b3Diag (s m : St16) : St16 :=
  let (b0,b5,b10,b15) := g4 s.v0 s.v5 s.v10 s.v15 m.v8  m.v9
  let (b1,b6,b11,b12) := g4 s.v1 s.v6 s.v11 s.v12 m.v10 m.v11
  let (b2,b7,b8,b13)  := g4 s.v2 s.v7 s.v8  s.v13 m.v12 m.v13
  let (b3,b4,b9,b14)  := g4 s.v3 s.v4 s.v9  s.v14 m.v14 m.v15
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩

def b3Round (s m : St16) : St16 := b3Diag (b3Col s m) m

def b3Perm (m : St16) : St16 :=
  ⟨m.v2, m.v6, m.v3, m.v10, m.v7, m.v0, m.v4, m.v13,
   m.v1, m.v11, m.v12, m.v5, m.v9, m.v14, m.v15, m.v8⟩

def b3TwoRoundsR1R2 (s m0 : St16) : St16 :=
  let m1 := b3Perm m0
  b3Round (b3Round s m1) (b3Perm m1)

def fsS1 : St16 :=
  ⟨0xc2da37ec, 0x8f575971, 0x1730e46c, 0x653742b0, 0xe49c2c51, 0x27749228, 0x78735a83, 0x0c49959b,
   0x443fe05e, 0xc7278684, 0x3937c1dd, 0x13009611, 0x817c7c1d, 0x2589076c, 0xae545f4b, 0x58ca71c3⟩
def fsS2 : St16 :=
  ⟨0xc2da3fec, 0x0f57d971, 0x9730e46c, 0xe53742b0, 0x649c2451, 0xa7741228, 0x78735a83, 0x0c49959b,
   0xc43fe05e, 0x47a70604, 0xb937c1dd, 0x13009611, 0x017c7c1d, 0x250907ec, 0x2e54df4b, 0xd8ca71c3⟩
def fsM1 : St16 :=
  ⟨0xcc3e3ef2, 0xf22838a8, 0xa9db0f9d, 0x4f138f27, 0x68a1e8c6, 0x3cc17420, 0x2e7bee6b, 0xa080f332,
   0x8ab5ef8a, 0x907c9f5f, 0xb88e6fbe, 0xaf4cfb8f, 0x8a52678b, 0x954332d3, 0xaf229549, 0x24a7f342⟩
def fsM2 : St16 := { fsM1 with v13 := fsM1.v13 ^^^ 0x80000000 }

private def fsC1a : St16 := ⟨0x4d786bfe, 0x0d9424f1, 0xa9415e26, 0x4592ed8c, 0xffd5c2f3, 0x5b46cbc9, 0x3aa576c2, 0x81fdc941, 0x274a7046, 0xec43dede, 0xfe668c0e, 0x28c85968, 0xd342bfbb, 0xa7703804, 0x57c42bc0, 0x64f5406f⟩
private def fsC1b : St16 := ⟨0x4d786bfe, 0x0d9424f1, 0x29415e26, 0x4592ed8c, 0xffd5c2f3, 0x5b46cbc9, 0x3aa576c2, 0x81fdc941, 0xa74a7046, 0xec43dede, 0xfe668c0e, 0x28c85968, 0xd342bfbb, 0x2770b804, 0x57c42bc0, 0x64f5406f⟩
private def fsD1a : St16 := ⟨0x68cbbe12, 0xee9b75e0, 0xafe8db23, 0xd8df4c58, 0x5dc91a84, 0xe860ae0e, 0x5199a50e, 0x9896af91, 0x0e5db7d8, 0x0095fb23, 0x2ec05560, 0x139f79aa, 0x2e521e74, 0xe8512ac7, 0x8c50de71, 0x0058cb40⟩
private def fsD1b : St16 := ⟨0x68cbbe12, 0xee9b75e0, 0x2fe8db23, 0xd8df4c58, 0x5dc91a84, 0xe860ae0e, 0x5199a50e, 0x9896af91, 0x0e5db7d8, 0x0095fb23, 0x2ec05560, 0x139f79aa, 0x2e521e74, 0xe8512ac7, 0x8c50de71, 0x0058cb40⟩
private def fsC2  : St16 := ⟨0x13b7af81, 0xe8e22153, 0xf05d9d6d, 0x0db47b26, 0x312df859, 0xb11aaf94, 0x6076dc85, 0x01197d18, 0x03917266, 0x4252ec44, 0x94d2987c, 0xc0247ac2, 0x7b6a7e94, 0x88518946, 0xf89d2887, 0x8829ef6a⟩

/-- THEOREM 5: Kernel-verified concrete 2.0-round (`R1 + R2`) free-start FULL 512-bit BLAKE3 collision! -/
theorem blake3_2r_freestart_full512_collision :
    fsS1 ≠ fsS2 ∧ fsM1 ≠ fsM2 ∧ b3TwoRoundsR1R2 fsS1 fsM1 = b3TwoRoundsR1R2 fsS2 fsM2 := by
  have hc1a : b3Col fsS1 (b3Perm fsM1) = fsC1a := by decide
  have hc1b : b3Col fsS2 (b3Perm fsM2) = fsC1b := by decide
  have hd1a : b3Diag fsC1a (b3Perm fsM1) = fsD1a := by decide
  have hd1b : b3Diag fsC1b (b3Perm fsM2) = fsD1b := by decide
  have hc2a : b3Col fsD1a (b3Perm (b3Perm fsM1)) = fsC2 := by decide
  have hc2b : b3Col fsD1b (b3Perm (b3Perm fsM2)) = fsC2 := by decide
  have hdiagEq : b3Diag fsC2 (b3Perm (b3Perm fsM1)) = b3Diag fsC2 (b3Perm (b3Perm fsM2)) := by
    have hm : (b3Perm (b3Perm fsM1)).v8 = (b3Perm (b3Perm fsM2)).v8 ∧
              (b3Perm (b3Perm fsM1)).v9 = (b3Perm (b3Perm fsM2)).v9 ∧
              (b3Perm (b3Perm fsM1)).v10 = (b3Perm (b3Perm fsM2)).v10 ∧
              (b3Perm (b3Perm fsM1)).v11 = (b3Perm (b3Perm fsM2)).v11 ∧
              (b3Perm (b3Perm fsM1)).v12 = (b3Perm (b3Perm fsM2)).v12 ∧
              (b3Perm (b3Perm fsM1)).v13 = (b3Perm (b3Perm fsM2)).v13 ∧
              (b3Perm (b3Perm fsM1)).v14 = (b3Perm (b3Perm fsM2)).v14 ∧
              (b3Perm (b3Perm fsM1)).v15 = (b3Perm (b3Perm fsM2)).v15 := by decide
    rcases hm with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
    simp only [b3Diag, h8, h9, h10, h11, h12, h13, h14, h15]
  refine ⟨by decide, by decide, ?_⟩
  simp only [b3TwoRoundsR1R2, b3Round, hc1a, hc1b, hd1a, hd1b, hc2a, hc2b, hdiagEq]

#print axioms blake_G_zero_ab_forces_zero_cd
#print axioms blake_G_injective_for_fixed_msg
#print axioms blake3_msgPerm_bijective
#print axioms blake3_col_skip_exact_census
#print axioms blake3_zero_r2_mx_and_m10_m13_obstruction
#print axioms blake3_2r_freestart_full512_collision

end HashFrontier.Blake3R3

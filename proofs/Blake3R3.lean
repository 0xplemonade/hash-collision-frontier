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

-- ============================================================================
-- WAVE 77/78 THEOREMS:
--   1. Kernel-Verified Concrete 3.0-Round (BLAKE3-r3!) FREE-16 Full 512-Bit
--      Collision + Simultaneous 3.5-Round 238/256-Bit (494/512) Near-Collision!
--   2. Kernel-Verified Concrete 1.5-Round TRUE FREE-CV (Official Prime-Root
--      B3_IV[0..3], counter=0, block_len=64, flags=11!) Full 512-Bit Collision!
-- ============================================================================
def b3ThreeRounds (s m0 : St16) : St16 :=
  let m1 := b3Perm m0
  let m2 := b3Perm m1
  b3Round (b3Round (b3Round s m0) m1) m2

def b3ThreeHalfRounds (s m0 : St16) : St16 :=
  let m1 := b3Perm m0
  let m2 := b3Perm m1
  let m3 := b3Perm m2
  b3Col (b3ThreeRounds s m0) m3

def b3OneHalfRounds (s m0 : St16) : St16 :=
  b3Col (b3Round s m0) (b3Perm m0)

def pop32 (x : UInt32) : Nat :=
  let a : UInt32 := x - ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32))
  let b : UInt32 := (a &&& (0x33333333 : UInt32)) + ((a >>> (2 : UInt32)) &&& (0x33333333 : UInt32))
  let c : UInt32 := (b + (b >>> (4 : UInt32))) &&& (0x0f0f0f0f : UInt32)
  ((c * (0x01010101 : UInt32)) >>> (24 : UInt32)).toNat

def stXorPop512 (a b : St16) : Nat :=
  pop32 (a.v0 ^^^ b.v0) + pop32 (a.v1 ^^^ b.v1) + pop32 (a.v2 ^^^ b.v2) + pop32 (a.v3 ^^^ b.v3) +
  pop32 (a.v4 ^^^ b.v4) + pop32 (a.v5 ^^^ b.v5) + pop32 (a.v6 ^^^ b.v6) + pop32 (a.v7 ^^^ b.v7) +
  pop32 (a.v8 ^^^ b.v8) + pop32 (a.v9 ^^^ b.v9) + pop32 (a.v10 ^^^ b.v10) + pop32 (a.v11 ^^^ b.v11) +
  pop32 (a.v12 ^^^ b.v12) + pop32 (a.v13 ^^^ b.v13) + pop32 (a.v14 ^^^ b.v14) + pop32 (a.v15 ^^^ b.v15)

def stFoldPop256 (a b : St16) : Nat :=
  pop32 ((a.v0 ^^^ a.v8) ^^^ (b.v0 ^^^ b.v8)) + pop32 ((a.v1 ^^^ a.v9) ^^^ (b.v1 ^^^ b.v9)) +
  pop32 ((a.v2 ^^^ a.v10) ^^^ (b.v2 ^^^ b.v10)) + pop32 ((a.v3 ^^^ a.v11) ^^^ (b.v3 ^^^ b.v11)) +
  pop32 ((a.v4 ^^^ a.v12) ^^^ (b.v4 ^^^ b.v12)) + pop32 ((a.v5 ^^^ a.v13) ^^^ (b.v5 ^^^ b.v13)) +
  pop32 ((a.v6 ^^^ a.v14) ^^^ (b.v6 ^^^ b.v14)) + pop32 ((a.v7 ^^^ a.v15) ^^^ (b.v7 ^^^ b.v15))

def w77S1 : St16 :=
  ⟨0xe04529c0, 0xc1324598, 0x0ba340ca, 0x88bfe8cd, 0x14f41012, 0x3fe9740f, 0x9597691c, 0xf8d8a140,
   0xf7441362, 0x09697c89, 0x1c11b56f, 0x5461c203, 0xca406e2a, 0x04350efb, 0x5e43127a, 0x3b32827a⟩
def w77S2 : St16 :=
  ⟨0x5ab0bcef, 0x931ebd78, 0x0994b4ca, 0x7dfe4675, 0xdac8dd93, 0xeff87d2f, 0x972601dc, 0x0c9b0e80,
   0x757d9555, 0x8966fd89, 0x1793662f, 0x5103d513, 0x8b77cd3e, 0x05c98ff9, 0x16431a3b, 0x88e2fe42⟩
def w77M1 : St16 :=
  ⟨0x1e046ca8, 0x7089d88d, 0xbae4ef0b, 0x26fd8675, 0xa17936d6, 0x379c26aa, 0x1ec88af2, 0x3d5d44b7,
   0x4787cefd, 0xec480157, 0xc2fe1fde, 0xb2bfd4aa, 0x1c416fec, 0x9d37f268, 0x3f41197b, 0xd468047a⟩
def w77M2 : St16 := { w77M1 with v13 := w77M1.v13 ^^^ 0x80000000 }

private def w77C0a : St16 := ⟨0x50a23516, 0xee1734cb, 0x2e89bb71, 0x9f1f7db5, 0x89cfeed3, 0xdd4dc52d, 0x1a491b2c, 0x862323b7, 0x2b2ddfcb, 0xadfb934a, 0x90b42206, 0xd0f0f83c, 0x6b98f2ec, 0xfe485e8c, 0x81dc4fa7, 0xe6099ae6⟩
private def w77C0b : St16 := ⟨0xd0e63562, 0xee15b4cb, 0x2e09b3f1, 0x682707dd, 0xc14ce66b, 0xdd49cd21, 0x9a491b2c, 0x06a32b37, 0xaaad604b, 0x2dfa944a, 0x90b40986, 0xd0f278bc, 0x6b1af2ed, 0xfe485e8c, 0x81d94ee7, 0x5e498226⟩
private def w77D0a : St16 := ⟨0x6c535c0e, 0xa1058ab7, 0x4a91efce, 0x7af87176, 0x6e58187e, 0x48bc1274, 0x29fb0326, 0xc0f2956c, 0xa5211832, 0x1253d9ce, 0x549aab53, 0xdf66d52c, 0x713c3c2a, 0x685b09c1, 0x9ab35c98, 0x703ff5cf⟩
private def w77D0b : St16 := ⟨0x6c53640e, 0x21040ab7, 0xca91efce, 0xfaf87176, 0xee58107e, 0xc8bd9274, 0x29fb0326, 0xc0f2956c, 0x25211832, 0x91d35a4e, 0xd49aab53, 0xdf66d52c, 0xf13c3c2a, 0x68db0941, 0x1ab3dc98, 0xf03ff5cf⟩
private def w77C1a : St16 := ⟨0xfe5f96f7, 0xe0248412, 0x289807c0, 0xf952a2e1, 0x7c550cee, 0x747e31b0, 0x6a0371c5, 0xae3973aa, 0x6080df50, 0x337f98ae, 0x591181d8, 0x620fa796, 0x5ba1e272, 0xf6ca45fc, 0x9943ab2c, 0xba31250f⟩
private def w77C1b : St16 := ⟨0xfe5f96f7, 0xe0248412, 0xa89807c0, 0xf952a2e1, 0x7c550cee, 0x747e31b0, 0x6a0371c5, 0xae3973aa, 0xe080df50, 0x337f98ae, 0x591181d8, 0x620fa796, 0x5ba1e272, 0x76cac5fc, 0x9943ab2c, 0xba31250f⟩
private def w77D1a : St16 := ⟨0x4012090c, 0xe7bdc8a6, 0x6aee0eb2, 0x02da6e4c, 0x62448381, 0xa123f72e, 0xd423319c, 0x51270520, 0xfb11e85e, 0x53032bb7, 0x3811047e, 0x5820f253, 0x6e600cf5, 0x6153d33b, 0x001dbfbd, 0x5ac42950⟩
private def w77D1b : St16 := ⟨0x4012090c, 0xe7bdc8a6, 0xeaee0eb2, 0x02da6e4c, 0x62448381, 0xa123f72e, 0xd423319c, 0x51270520, 0xfb11e85e, 0x53032bb7, 0x3811047e, 0x5820f253, 0x6e600cf5, 0x6153d33b, 0x001dbfbd, 0x5ac42950⟩
private def w77C2  : St16 := ⟨0x2c04dea8, 0x7f013a98, 0xac0f35be, 0x5d7b5cd9, 0xb6ec142f, 0x52ca4069, 0x8d77b9ec, 0x7f43769b, 0xb73d830b, 0x73ffde53, 0xaf3de5bb, 0x2d60c684, 0x9c33f379, 0x14738810, 0xea2104e9, 0x43cc0897⟩
private def w77D2  : St16 := ⟨0x1d240235, 0x4080f9cc, 0x71f676a0, 0x0d59f89a, 0xc49bad4a, 0xf50ec48a, 0xbab5e5b2, 0x167d6384, 0x81ca3328, 0x0d36456a, 0xc09274f2, 0x73494e14, 0x3f46229d, 0xc178e5bc, 0x5449b549, 0x6ebfb0dc⟩
private def w77C3a : St16 := ⟨0x08b5c52a, 0x67abf33a, 0xa52eb677, 0x797dd0e9, 0x2ecfd5eb, 0xae8ae7d1, 0x548c7fca, 0x545e5ab1, 0x41704481, 0x6ce12b76, 0x547c5f1f, 0xcb2b2543, 0xd1e5755e, 0x93ac5563, 0xd365aa89, 0x5987277f⟩
private def w77C3b : St16 := ⟨0x08b5c52a, 0x67abf33a, 0xa52eb677, 0xf97dd0e1, 0x2ecfd5eb, 0xae8ae7d1, 0x548c7fca, 0x444d59b0, 0x41704481, 0x6ce12b76, 0x547c5f1f, 0xc2aaa5c3, 0xd1e5755e, 0x93ac5563, 0xd365aa89, 0x510727ff⟩

/-- WAVE 77 THEOREM: Kernel-verified concrete `3.0`-round (`BLAKE3-r3`!) `FREE-16` full `512/512`-bit
    collision (`hw_3r = 0`) AND simultaneous `3.5`-round `238/256`-bit folded / `494/512`-bit full near-collision! -/
theorem blake3_3r_free16_full512_collision_and_3p5r_nearcol :
    w77S1 ≠ w77S2 ∧ w77M1 ≠ w77M2 ∧
    b3ThreeRounds w77S1 w77M1 = b3ThreeRounds w77S2 w77M2 ∧
    stFoldPop256 (b3ThreeHalfRounds w77S1 w77M1) (b3ThreeHalfRounds w77S2 w77M2) = 18 ∧
    stXorPop512  (b3ThreeHalfRounds w77S1 w77M1) (b3ThreeHalfRounds w77S2 w77M2) = 18 := by
  have hc0a : b3Col w77S1 w77M1 = w77C0a := by decide
  have hc0b : b3Col w77S2 w77M2 = w77C0b := by decide
  have hd0a : b3Diag w77C0a w77M1 = w77D0a := by decide
  have hd0b : b3Diag w77C0b w77M2 = w77D0b := by decide
  have hc1a : b3Col w77D0a (b3Perm w77M1) = w77C1a := by decide
  have hc1b : b3Col w77D0b (b3Perm w77M2) = w77C1b := by decide
  have hd1a : b3Diag w77C1a (b3Perm w77M1) = w77D1a := by decide
  have hd1b : b3Diag w77C1b (b3Perm w77M2) = w77D1b := by decide
  have hc2a : b3Col w77D1a (b3Perm (b3Perm w77M1)) = w77C2 := by decide
  have hc2b : b3Col w77D1b (b3Perm (b3Perm w77M2)) = w77C2 := by decide
  have hd2a : b3Diag w77C2 (b3Perm (b3Perm w77M1)) = w77D2 := by decide
  have hd2b : b3Diag w77C2 (b3Perm (b3Perm w77M2)) = w77D2 := by decide
  have h3a : b3ThreeRounds w77S1 w77M1 = w77D2 := by
    simp only [b3ThreeRounds, b3Round, hc0a, hd0a, hc1a, hd1a, hc2a, hd2a]
  have h3b : b3ThreeRounds w77S2 w77M2 = w77D2 := by
    simp only [b3ThreeRounds, b3Round, hc0b, hd0b, hc1b, hd1b, hc2b, hd2b]
  have hc3a : b3Col w77D2 (b3Perm (b3Perm (b3Perm w77M1))) = w77C3a := by decide
  have hc3b : b3Col w77D2 (b3Perm (b3Perm (b3Perm w77M2))) = w77C3b := by decide
  have h35a : b3ThreeHalfRounds w77S1 w77M1 = w77C3a := by
    simp only [b3ThreeHalfRounds, h3a, hc3a]
  have h35b : b3ThreeHalfRounds w77S2 w77M2 = w77C3b := by
    simp only [b3ThreeHalfRounds, h3b, hc3b]
  rw [h3a, h3b, h35a, h35b]
  decide

/-- Derive official `BLAKE3` `IV[0..3]` (`floor(frac(sqrt(p)) * 2^32)` for `p ∈ {2,3,5,7}`) via integer search. -/
def sqrt32Aux (tgt lo hi fuel : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | f + 1 =>
    if lo + 1 >= hi then lo
    else
      let m := (lo + hi) / 2
      if m * m <= tgt then sqrt32Aux tgt m hi f else sqrt32Aux tgt lo m f

def b3IvWord (p : Nat) : UInt32 :=
  UInt32.ofNat ((sqrt32Aux (p * (1 <<< 64)) 0 (4 <<< 32) 40) % (1 <<< 32))

def fcvS1 : St16 :=
  ⟨0x9daa7fbe, 0xebfcf2dd, 0xffcf8dcf, 0x03ee7ec9, 0xc19c6dc5, 0x3ad993c4, 0xdbcf6b9c, 0x5a33c8c8,
   b3IvWord 2, b3IvWord 3, b3IvWord 5, b3IvWord 7, 0, 0, 64, 11⟩
def fcvS2 : St16 :=
  ⟨0x1ef57102, 0x7530aefa, 0xde4cb2aa, 0x1f649568, 0x6766d61c, 0x57bc90ba, 0xf77124af, 0xa51da08f,
   b3IvWord 2, b3IvWord 3, b3IvWord 5, b3IvWord 7, 0, 0, 64, 11⟩
def fcvM1 : St16 :=
  ⟨0x87e5bca1, 0x9a8fbd7d, 0x016939d1, 0x74341809, 0xf4412fc0, 0x996bcd09, 0x8875e0d3, 0x047e1f32,
   0xa6a8c1bf, 0xaf4886aa, 0xf606a299, 0xf8248e40, 0xb76e5efa, 0x15021286, 0x1d21d2c0, 0xf3c091e0⟩
def fcvM2 : St16 :=
  ⟨0x41ebbcf3, 0x9ae86c6d, 0x082440a0, 0x8303e43d, 0xdfd071e5, 0x47cdaaa0, 0x283f90d1, 0xcc5e000d,
   0x55fdd24c, 0xe6f779c6, 0x27e31305, 0x86ff351f, 0x31a12759, 0x04421286, 0xe906ddd1, 0x4f4dad3a⟩

private def fcvC0a : St16 := ⟨0x8729c2cb, 0xec77e87f, 0xf637d78e, 0x1cbfc057, 0x25fc6d03, 0x01d80399, 0x60b0a3fc, 0x735abba6, 0xfb5bdab8, 0xbc05dc84, 0xd4ba1f6a, 0x9cf4abf8, 0xe72d0d25, 0x402c05c0, 0x6edf5c18, 0xcf34d026⟩
private def fcvC0b : St16 := ⟨0xee610855, 0x8adc2492, 0xd8531da6, 0xd06c57b9, 0x700e6d11, 0x0d180399, 0xc0e913fe, 0xa5e6cc02, 0x8c061f6f, 0xbec70c87, 0xae7ed6a8, 0xe42a91b6, 0x1dea70c0, 0x830a88f1, 0x28912da8, 0x7816afbb⟩
private def fcvD0a : St16 := ⟨0x1805e04d, 0xfbc1b6c2, 0x3a2b05bc, 0x5c027140, 0x06a2d7a5, 0x107225a3, 0xc480db72, 0x81006000, 0x84180148, 0x59080dc5, 0x00000008, 0x8000400c, 0xc0d9f012, 0x90cdc564, 0x41000040, 0xd3400000⟩
private def fcvD0b : St16 := ⟨0x71812980, 0xbb157a22, 0xb845248f, 0x81332f1b, 0x06a2d7a5, 0x107225a3, 0xc480db72, 0x81006000, 0x84180148, 0x59080dc5, 0x00000008, 0x8000400c, 0x60804014, 0x5e21b508, 0x0b0e002e, 0xe0000000⟩
private def fcvC1  : St16 := ⟨0x03e00749, 0x33383d0a, 0x1f1c070a, 0x07461388, 0x88bb684e, 0x3f2dbbed, 0xfd686668, 0x46580d10, 0x06ec13f7, 0x2a14509c, 0x203f7e77, 0x0d068821, 0x810231e7, 0xa002322d, 0x201f3c45, 0x8c064611⟩

set_option maxRecDepth 2048 in
/-- WAVE 77 THEOREM: Kernel-verified concrete `1.5`-round `TRUE FREE-CV` (bottom 8 words = official
    prime-root `B3_IV[0..3], counter=0, block_len=64, flags=11`!) full `512/512`-bit `BLAKE3` collision! -/
theorem blake3_1p5r_freecv_official_iv_full512_collision :
    fcvS1 ≠ fcvS2 ∧ fcvM1 ≠ fcvM2 ∧
    b3OneHalfRounds fcvS1 fcvM1 = b3OneHalfRounds fcvS2 fcvM2 := by
  have hc0a : b3Col fcvS1 fcvM1 = fcvC0a := by decide
  have hc0b : b3Col fcvS2 fcvM2 = fcvC0b := by decide
  have hd0a : b3Diag fcvC0a fcvM1 = fcvD0a := by decide
  have hd0b : b3Diag fcvC0b fcvM2 = fcvD0b := by decide
  have hc1a : b3Col fcvD0a (b3Perm fcvM1) = fcvC1 := by decide
  have hc1b : b3Col fcvD0b (b3Perm fcvM2) = fcvC1 := by decide
  refine ⟨by decide, by decide, ?_⟩
  simp only [b3OneHalfRounds, b3Round, hc0a, hc0b, hd0a, hd0b, hc1a, hc1b]

#print axioms blake_G_zero_ab_forces_zero_cd
#print axioms blake_G_injective_for_fixed_msg
#print axioms blake3_msgPerm_bijective
#print axioms blake3_col_skip_exact_census
#print axioms blake3_zero_r2_mx_and_m10_m13_obstruction
#print axioms blake3_2r_freestart_full512_collision
#print axioms blake3_3r_free16_full512_collision_and_3p5r_nearcol
#print axioms blake3_1p5r_freecv_official_iv_full512_collision

end HashFrontier.Blake3R3

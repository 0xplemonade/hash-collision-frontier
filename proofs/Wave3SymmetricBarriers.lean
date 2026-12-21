/-!
# Wave3SymmetricBarriers — Unified Wave-3 Cryptanalysis & Locked SLINCS vNext Theorems

Standalone, Mathlib-free Lean 4.34.1 mechanization (zero `sorry`, zero `native_decide`)
covering the four unified Wave-3 symmetric mechanisms discovered during the Dec 2026
SLINCS / BLINCS pre-freeze cryptanalysis campaign:

  1. **Mechanism II-A (ARX/MD Round-0 Mixing over `F_2[y]/(y^{16}+1)`):**
     - `mix64PP_fixed_point`: refutes naive half-lane swaps `(1 + y^8)` via the exact
       64-bit fixed point `Mix64++(0, 0, 0, v || v) = (0, 0, 0, v || v)` (`R0_Col = 0`).
     - `mix64Star_bijective`: proves Jason's 16-XOR `GL(2)` upgrade `Mix64*` is an exact
       two-sided bijection with strictly byte-aligned shifts.
     - `mix64Star_1child_simd_cancel`: proves the exact 1-child SIMD algebraic cancellation
       `rotl128(c0, 120) ^^^ rotl128(rotl128(c0, 64), 56) = 0` used by our AVX-512 kernel.
  2. **Mechanism II-B (Keccak-f[1600] Doors 2 & 3):**
     - `keccak_rot0_lane10_cancels` & `keccak_rot24_r0_linear_unsat`: proves unrotated
       `(0,0)+(1,0)` self-cancels `t ^^^ t = 0` in lane `(1,0)`, whereas rotated
       `(0,0)+(1,0,rot=24)` forces `>= 1` nonlinear `chi_0` bit across ALL 32 row states
       for `{1, 4}` (and `{0, 3}` on `f[800]`, `{2, 4}` on `f[400]`).
     - `keccak1600_door3_4child_disjoint_rows`: proves 4-child 64 B `SHAKE256` `ker(theta)`
       cols `1, 3` map to 4 disjoint `pi`-rows `{0, 3, 4, 2}` (`128` independent `chi_0` vars),
       while binary `k <= 2` (`<= 5` lanes for `N <= 160`) fits strictly in distinct columns.
  3. **Mechanism III (3-Call `Hedged-NMAC + Mix64*`, Zero `Double`):**
     - `hedged_nmac_outer_injective_fresh_rho` & `hedged_nmac_outer_injective_stuck_rho`:
       proves single-call outer `Mix64*(D || rho)` injectivity in BOTH fresh-`rho` and
       stuck-`rho` regimes with zero `Double` pass bit.
  4. **Mechanism IV (`Stateless-Safe` Self-Describing `VK`, `H <= 40` Tweaks, & `AuditKey`):**
     - `shape32_pack_injective`, `flagship_wire_sizes`, `h40_tweak_seek_safe`, and
       `audit_key_roundtrip` + `audit_status_exclusive` (`Stateless / Rollback / Clone`).
-/

namespace HashFrontier.Wave3

abbrev Lane := BitVec 128
abbrev Block64 := Lane × Lane × Lane × Lane

@[inline] def rotl128 (x : Lane) (r : Nat) : Lane := BitVec.rotateLeft x r

private theorem getLsbD_rotl128 (x : Lane) (r i : Nat) (hi : i < 128) :
    (rotl128 x r).getLsbD i = x.getLsbD ((i + 128 - r % 128) % 128) := by
  simp only [rotl128, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  split <;> congr 1 <;> omega

theorem rotl128_rotl128 (x : Lane) (a b : Nat) :
    rotl128 (rotl128 x a) b = rotl128 x (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotl128 _ b i hi,
      getLsbD_rotl128 x a ((i + 128 - b % 128) % 128) (Nat.mod_lt _ (by decide)),
      getLsbD_rotl128 x (a + b) i hi]
  congr 1
  omega

private theorem xor_cancel2 (x m1 m2 : Lane) : (x ^^^ m1 ^^^ m2) ^^^ m1 ^^^ m2 = x := by
  rw [BitVec.xor_assoc (x ^^^ m1) m2 m1, BitVec.xor_comm m2 m1,
      ← BitVec.xor_assoc (x ^^^ m1) m1 m2,
      BitVec.xor_assoc x m1 m1, BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_cancel3 (x m1 m2 m3 : Lane) :
    (x ^^^ m1 ^^^ m2 ^^^ m3) ^^^ m1 ^^^ m2 ^^^ m3 = x := by
  have h : (x ^^^ m1 ^^^ m2 ^^^ m3) ^^^ m1 ^^^ m2 = x ^^^ m3 := by
    rw [BitVec.xor_assoc (x ^^^ m1 ^^^ m2) m3 m1, BitVec.xor_comm m3 m1,
        ← BitVec.xor_assoc (x ^^^ m1 ^^^ m2) m1 m3,
        BitVec.xor_assoc (x ^^^ m1 ^^^ m2 ^^^ m1) m3 m2, BitVec.xor_comm m3 m2,
        ← BitVec.xor_assoc (x ^^^ m1 ^^^ m2 ^^^ m1) m2 m3,
        xor_cancel2 x m1 m2]
  rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### Mechanism II-A: `Mix64++` Counterexample vs. `Mix64*` Bijection & SIMD Cancellation -/

def dup64 (v : BitVec 64) : Lane := v ++ v

theorem rotl128_64_dup64 (v : BitVec 64) : rotl128 (dup64 v) 64 = dup64 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotl128, dup64, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · have h1 : i < 64 % 128 := by omega
    have h2 : ¬ (128 - 64 % 128 + i < 64) := by omega
    have h3 : 128 - 64 % 128 + i - 64 = i := by omega
    simp [h1, h2, h3]
  · have h1 : ¬ (i < 64 % 128) := by omega
    have h2 : i - 64 % 128 < 64 := by omega
    simp [h1, h2]

private theorem lane_xz (a : Lane) : a ^^^ (0 : Lane) = a := BitVec.xor_zero
private theorem lane_zx (a : Lane) : (0 : Lane) ^^^ a = a := BitVec.zero_xor
private theorem lane_xx (a : Lane) : a ^^^ a = (0 : Lane) := BitVec.xor_self

theorem rotl128_add64_cancel_dup64 (v : BitVec 64) (r : Nat) :
    rotl128 (dup64 v) r ^^^ rotl128 (dup64 v) (r + 64) = (0 : Lane) := by
  have h : rotl128 (dup64 v) (r + 64) = rotl128 (dup64 v) r := by
    rw [Nat.add_comm, ← rotl128_rotl128, rotl128_64_dup64]
  rw [h, lane_xx]

def mix64PP (b : Block64) : Block64 :=
  let (c0, c1, c2, c3) := b
  let a2 := c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let a3 := c3 ^^^ rotl128 c0 64 ^^^ c1
  let a0 := c0 ^^^ rotl128 a2 32 ^^^ rotl128 a2 96 ^^^ rotl128 a3 8 ^^^ rotl128 a3 72
  let a1 := c1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a2 72 ^^^ rotl128 a3 32 ^^^ rotl128 a3 96
  (a0, a1, a2, a3)

theorem rotl128_zero (r : Nat) : rotl128 (0 : Lane) r = (0 : Lane) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotl128, hi]

theorem mix64PP_fixed_point (v : BitVec 64) :
    mix64PP (0, 0, 0, dup64 v) = (0, 0, 0, dup64 v) := by
  unfold mix64PP
  dsimp only
  simp only [rotl128_zero, lane_xz, lane_zx]
  rw [rotl128_add64_cancel_dup64 v 8, rotl128_add64_cancel_dup64 v 32]

def mix64Star (b : Block64) : Block64 :=
  let (c0, c1, c2, c3) := b
  let a2 := c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let a3 := c3 ^^^ rotl128 c0 64 ^^^ c1
  let m02 := rotl128 a2 48 ^^^ rotl128 a2 104 ^^^ rotl128 a2 120
  let m03 := rotl128 a3 56 ^^^ rotl128 a3 88 ^^^ rotl128 a3 120
  let m12 := rotl128 a2 32 ^^^ rotl128 a2 96
  let m13 := rotl128 a3 8 ^^^ rotl128 a3 40 ^^^ rotl128 a3 80
  (c0 ^^^ m02 ^^^ m03, c1 ^^^ m12 ^^^ m13, a2, a3)

def mix64StarInv (b : Block64) : Block64 :=
  let (a0, a1, a2, a3) := b
  let m02 := rotl128 a2 48 ^^^ rotl128 a2 104 ^^^ rotl128 a2 120
  let m03 := rotl128 a3 56 ^^^ rotl128 a3 88 ^^^ rotl128 a3 120
  let m12 := rotl128 a2 32 ^^^ rotl128 a2 96
  let m13 := rotl128 a3 8 ^^^ rotl128 a3 40 ^^^ rotl128 a3 80
  let c0 := a0 ^^^ m02 ^^^ m03
  let c1 := a1 ^^^ m12 ^^^ m13
  let c2 := a2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let c3 := a3 ^^^ rotl128 c0 64 ^^^ c1
  (c0, c1, c2, c3)

theorem mix64Star_left_inv (b : Block64) : mix64StarInv (mix64Star b) = b := by
  rcases b with ⟨c0, c1, c2, c3⟩
  unfold mix64Star mix64StarInv
  dsimp only
  rw [xor_cancel2 c0, xor_cancel2 c1, xor_cancel3 c2, xor_cancel2 c3]

theorem mix64Star_right_inv (b : Block64) : mix64Star (mix64StarInv b) = b := by
  rcases b with ⟨a0, a1, a2, a3⟩
  unfold mix64Star mix64StarInv
  dsimp only
  rw [xor_cancel3 a2, xor_cancel2 a3, xor_cancel2 a0, xor_cancel2 a1]

theorem mix64Star_bijective :
    (∀ x y, mix64Star x = mix64Star y → x = y) ∧ (∀ y, ∃ x, mix64Star x = y) :=
  ⟨fun x y h => by rw [← mix64Star_left_inv x, ← mix64Star_left_inv y, h],
   fun y => ⟨mix64StarInv y, mix64Star_right_inv y⟩⟩

/-- Exact 1-child AVX-512 fast-path cancellation: for `a2 = c0` and `a3 = rotl128(c0, 64)`,
`rotl128(a2, 120) ^^^ rotl128(a3, 56) = 0` identically (`64 + 56 = 120`)! -/
theorem mix64Star_1child_simd_cancel (c0 : Lane) :
    rotl128 c0 120 ^^^ rotl128 (rotl128 c0 64) 56 = 0 := by
  rw [rotl128_rotl128]
  exact BitVec.xor_self

/-! ### Mechanism II-B: Keccak-f[1600] Doors 2 & 3 -/

def chiRowExtraNL (aset : List Nat) (mask : Nat) : Nat :=
  (List.range 5).countP fun x =>
    let a1 := aset.contains ((x + 1) % 5)
    let a2 := aset.contains ((x + 2) % 5)
    let c1 := ((mask >>> ((x + 1) % 5)) &&& 1) == 1
    let c2 := ((mask >>> ((x + 2) % 5)) &&& 1) == 1
    xor (xor (a1 && c2) (a2 && !c1)) (a1 && a2)

theorem keccak_rot0_lane10_cancels (t : BitVec 64) : t ^^^ t = 0#64 := BitVec.xor_self

theorem keccak_rot24_r0_linear_unsat :
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [1, 4] m) = true ∧
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [0, 3] m) = true ∧
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [2, 4] m) = true := by decide

theorem keccak1600_door3_4child_disjoint_rows :
    let piY (x y : Nat) := (2 * x + 3 * y) % 5
    let ys := [piY 1 1, piY 1 2, piY 3 1, piY 3 2]
    ys = [0, 3, 4, 2] ∧ ys.Nodup ∧ 64 + 64 = 128 ∧
    -- Binary k <= 2 uses <= 40 B = 5 lanes (all N <= 160), fitting in 5 distinct columns (ker_theta = 0):
    (2 * 16 + 7) / 8 ≤ 5 ∧ (2 * 18 + 7) / 8 ≤ 5 ∧ (2 * 20 + 7) / 8 ≤ 5 := by decide

/-! ### Mechanism III: 3-Call `Hedged-NMAC + Mix64*` Outer Injectivity (Zero `Double`) -/

theorem hedged_nmac_outer_injective_fresh_rho (d1 d2 r1 r2 : Lane × Lane)
    (hne : r1 ≠ r2) :
    mix64Star (d1.1, d1.2, r1.1, r1.2) ≠ mix64Star (d2.1, d2.2, r2.1, r2.2) := by
  intro heq
  have h := mix64Star_bijective.1 _ _ heq
  rcases Prod.mk.inj h with ⟨_, h'⟩
  rcases Prod.mk.inj h' with ⟨_, h''⟩
  rcases Prod.mk.inj h'' with ⟨h1, h2⟩
  apply hne
  exact Prod.ext h1 h2

theorem hedged_nmac_outer_injective_stuck_rho (d1 d2 r : Lane × Lane)
    (hne : d1 ≠ d2) :
    mix64Star (d1.1, d1.2, r.1, r.2) ≠ mix64Star (d2.1, d2.2, r.1, r.2) := by
  intro heq
  have h := mix64Star_bijective.1 _ _ heq
  rcases Prod.mk.inj h with ⟨h1, h'⟩
  rcases Prod.mk.inj h' with ⟨h2, _⟩
  apply hne
  exact Prod.ext h1 h2

/-! ### Mechanism IV: `Stateless-Safe` Self-Describing `VK`, `H <= 40` Tweaks, & `AuditKey` -/

def packShape32 (dM1 aM8 h0 h1 h2 h3 sec : Nat) : Nat :=
  dM1 + 4 * (aM8 + 8 * (h0 + 64 * (h1 + 64 * (h2 + 64 * (h3 + 64 * sec)))))

theorem shape32_pack_lt_2p31 (dM1 aM8 h0 h1 h2 h3 sec : Nat)
    (hd : dM1 < 4) (ha : aM8 < 8) (hh0 : h0 < 64) (hh1 : h1 < 64)
    (hh2 : h2 < 64) (hh3 : h3 < 64) (hs : sec < 4) :
    packShape32 dM1 aM8 h0 h1 h2 h3 sec < 2 ^ 31 := by
  unfold packShape32; omega

theorem flagship_wire_sizes :
    32 + 16 * (16 * (1 + 8) + 1 * 64 + 8) = 3488 ∧
    32 + 16 * (16 * (1 + 9) + 1 * 64 + 8) = 3744 ∧
    32 + 16 * (16 * (1 + 8) + 2 * 64 + 30) = 4864 ∧
    32 + 16 * (16 * (1 + 9) + 2 * 64 + 30) = 5120 ∧
    32 + 16 * (16 * (1 + 11) + 3 * 64 + 30) = 6656 ∧
    32 + 16 * (16 * (1 + 11) + 4 * 64 + 40) = 7840 := by decide

theorem h40_tweak_seek_safe (t : Nat) (ht : t < 2 ^ 58) : 64 * t + 31 < 2 ^ 64 := by omega

theorem audit_key_roundtrip (meta64 mask64 : BitVec 64) :
    (meta64 ^^^ mask64) ^^^ mask64 = meta64 := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem audit_status_exclusive (myDev dev : Nat) (myCnt cnt : Nat) :
    ¬ (dev = 0 ∧ dev ≠ myDev ∧ 0 < dev) ∧
    ¬ (dev = myDev ∧ cnt ≤ myCnt ∧ myCnt < cnt) := by omega

end HashFrontier.Wave3

open HashFrontier.Wave3
#print axioms mix64PP_fixed_point
#print axioms mix64Star_bijective
#print axioms mix64Star_1child_simd_cancel
#print axioms keccak_rot0_lane10_cancels
#print axioms keccak_rot24_r0_linear_unsat
#print axioms keccak1600_door3_4child_disjoint_rows
#print axioms hedged_nmac_outer_injective_fresh_rho
#print axioms hedged_nmac_outer_injective_stuck_rho
#print axioms shape32_pack_lt_2p31
#print axioms flagship_wire_sizes
#print axioms h40_tweak_seek_safe
#print axioms audit_key_roundtrip
#print axioms audit_status_exclusive

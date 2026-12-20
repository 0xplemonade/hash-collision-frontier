/-!
# Sha256R39M9AdjointAndE8HyperAlgebra — SHA-256 `R = 39` `M9 → BITS9` Adjoint Pruner & `E8-HYPER` `4-HI19` Concentration Algebra

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `admit`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO custom axioms, ZERO `set_option`.
Every public theorem is paired with `#print axioms` strictly within
`{propext, Classical.choice, Quot.sound}`.

Pure mathematical SHA-256 differential algebra ONLY (no cost-ledger, gate-cut, or external cipher code).

## Contents

1. **`M9Adjoint` (12 public theorems):**
   - Exact 3-term carry/borrow invariant `c_w ∈ {0, 1, 2}` for `W12L = KC12 - ch12 - E8L`
     (`w12_carry_invariant_lt3`, `w12_three_term_carry_exact`) and exact equivalence with
     the 2-term decomposition `C12L = KC12 - ch12`, `W12L = C12L - E8L` (`w12_two_term_carry_equiv`).
   - Exact `s1(W17L ^^^ H32) = s1(W17L) ^^^ 0x00205000` differential mask (`s1_flip_bit31_xor_mask`)
     and iff zero-carry necessity at Step-8 bits `{12, 14, 21}` (`w12_zero_carry_necessity_iff`).
   - Exact RREF equivalence of `BITS9` (`s0(W12L) &&& 0x14044aa8 = s1(W16L) &&& 0x14044aa8`,
     output bits `{3, 5, 7, 9, 11, 14, 18, 26, 28}`) and the 6-bit parallel `b9Step` state machine
     (`bits9_rref_equiv`, `bits9_b9_run_iff`).
   - Exact Galois adjointness of `b9RevStep` under the live-mask invariant (`b9_rev_step_adjoint`).
   - Exact `E8L[31]` parameterization of `M9`, iff soundness of early `b = 18` and `b = 26`
     checks (`m9_u31_param_equiv`, `m9_early_b18_b26_soundness`), combined zero-FN soundness
     (`m9_and_bits9_stage6_zero_fn_combined`), and concrete `190324` positive/negative witnesses
     (`m9_bits9_witness_190324_nonvacuous`).

2. **`E8Hyper` (9 public theorems):**
   - Exact 3-chunk carry-transfer factorization over all `2^32` words (`validW11_iff_chunks`,
     `constants_exact`, `chunk0_counts`, `chunk1_counts`, `chunk2_counts_uniform`), yielding
     `64 * 4 * 128 = 32,768` valid states.
   - Exact 16-value universal `kp` characterization (`e8hyper_universal_kp_16_values`),
     100% arithmetic `4-HI19` capture (`e8hyper_arith_4hi19_100pct`),
     exact `24,576 / 32,768 = 3/4` bitwise-`hi4` concentration (`4.000x` vs. `6,144` baseline)
     (`e8hyper_cardinality_and_4x_ratio`), and exact `w ^^^ 0x100#32` involution swapping
     `0x6e1 ↔ 0x7e1` (`e8hyper_bucket_symmetry_involution`).

## Credits

- **Dariia Porechna (`@dariolina`)** — valid Yukon submission
  `ef0e26f8-c821-488c-9326-8eaf0b223028` and SHA-256 Double-Claw / `< 2^80` foundation.
- **Lamb (`@lamb356`)** — SHA-256 `R = 39` `M9`/`BITS9` zero-FN pruning and `E8-HYPER` analysis.
- **CyberAxe (`@Jbenisek`)** — SHA-256 `R = 39` algebraic filter and state-machine architecture.
- **Devon Jonte** — `hash-collision-frontier` pure-kernel Lean 4 framework and comparative
  SHA-256 differential formalization.
- **Li et al. (`ePrint 2026/1120`)** — SHA-256 differential cryptanalysis foundation.
-/

namespace Sha256R39M9AdjointAndE8HyperAlgebra

namespace M9Adjoint

-- ============================================================================
-- Section 0: Pure-Kernel FIPS-180-4 Primitives & `BitVec` Helpers
-- ============================================================================

def S0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def S1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def ch32 (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def maj32 (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def H32 : BitVec 32 := 0x80000000#32
def W12_ZC_MASK : BitVec 32 := 0x00205000#32
def BITS9_MASK : BitVec 32 := 0x14044aa8#32

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_neg_eq_not_add_one {w : Nat} (x : BitVec w) :
    -x = ~~~x + 1#w := by
  rw [BitVec.neg_eq_not_add]

private theorem bv_neg_add {w : Nat} (x y : BitVec w) : -(x + y) = (-x) + (-y) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_neg_neg {w : Nat} (x : BitVec w) : -(-x) = x :=
  BitVec.neg_neg

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : x - y + y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]

private theorem bv_not_xor_left {w : Nat} (x y : BitVec w) : ~~~(x ^^^ y) = (~~~x) ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv_not_xor_right {w : Nat} (x y : BitVec w) : ~~~(x ^^^ y) = x ^^^ (~~~y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv_xor_not_cancel_self {w : Nat} (x : BitVec w) : ~~~(~~~x) = x :=
  BitVec.not_not

private def bv_bit_nat (x : BitVec 32) (b : Nat) : Nat := (x.getLsbD b).toNat

private theorem bv_bit_nat_le_one (x : BitVec 32) (b : Nat) : bv_bit_nat x b ≤ 1 := by
  unfold bv_bit_nat
  cases x.getLsbD b <;> decide

private theorem bv_bit_not_eq (x : BitVec 32) {b : Nat} (hb : b < 32) :
    bv_bit_nat (~~~x) b = 1 - bv_bit_nat x b := by
  unfold bv_bit_nat
  simp only [BitVec.getLsbD_not, hb, decide_true, Bool.true_and]
  cases x.getLsbD b <;> decide

private theorem nat_mod_pow_succ (u b : Nat) :
    u % 2 ^ (b + 1) = u % 2 ^ b + (u / 2 ^ b % 2) * 2 ^ b := by
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have h1 : (u % (2 ^ b * 2)) / 2 ^ b = u / 2 ^ b % 2 := Nat.mod_mul_right_div_self u (2 ^ b) 2
  have h2 : (u % (2 ^ b * 2)) % 2 ^ b = u % 2 ^ b := Nat.mod_mod_of_dvd u ⟨2, rfl⟩
  have hdiv := Nat.div_add_mod (u % (2 ^ b * 2)) (2 ^ b)
  rw [Nat.pow_succ, ← h1, ← h2]
  rw [Nat.mul_comm (u % (2 ^ b * 2) / 2 ^ b) (2 ^ b), Nat.add_comm]
  exact hdiv.symm

private theorem nat_bit_eq_div_mod (n b : Nat) :
    (n.testBit b).toNat = (n / 2 ^ b) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hm : n / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by omega)
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
  | inl h1 => simp [h1]
  | inr h0 =>
    have : n / 2 ^ b % 2 = 0 := by omega
    simp [this]

private theorem nat_div_pow_succ_eq (a b : Nat) :
    a / 2 ^ (b + 1) = (a / 2 ^ b) / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem add_mod_pow_succ_div (x y c b : Nat) :
    (x % 2 ^ (b + 1) + y % 2 ^ (b + 1) + c) / 2 ^ (b + 1) =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (x % 2 ^ b + y % 2 ^ b + c) / 2 ^ b) / 2 := by
  rw [nat_mod_pow_succ x b, nat_mod_pow_succ y b, nat_div_pow_succ_eq]
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsum :
      x % 2 ^ b + x / 2 ^ b % 2 * 2 ^ b + (y % 2 ^ b + y / 2 ^ b % 2 * 2 ^ b) + c =
      (x % 2 ^ b + y % 2 ^ b + c) + (x / 2 ^ b % 2 + y / 2 ^ b % 2) * 2 ^ b := by
    rw [Nat.add_mul]; omega
  rw [hsum, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem add3_mod_pow_succ_div (x y z c b : Nat) :
    (x % 2 ^ (b + 1) + y % 2 ^ (b + 1) + z % 2 ^ (b + 1) + c) / 2 ^ (b + 1) =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (z / 2 ^ b) % 2 +
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) / 2 ^ b) / 2 := by
  rw [nat_mod_pow_succ x b, nat_mod_pow_succ y b, nat_mod_pow_succ z b, nat_div_pow_succ_eq]
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsum :
      x % 2 ^ b + x / 2 ^ b % 2 * 2 ^ b +
      (y % 2 ^ b + y / 2 ^ b % 2 * 2 ^ b) +
      (z % 2 ^ b + z / 2 ^ b % 2 * 2 ^ b) + c =
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) +
      (x / 2 ^ b % 2 + y / 2 ^ b % 2 + z / 2 ^ b % 2) * 2 ^ b := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  rw [hsum, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem add_div_pow_mod2 (x y z c b : Nat) :
    ((x + y + z + c) / 2 ^ b) % 2 =
    ((x / 2 ^ b) % 2 + (y / 2 ^ b) % 2 + (z / 2 ^ b) % 2 +
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) / 2 ^ b) % 2 := by
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hsplit :
      x + y + z + c =
      (x % 2 ^ b + y % 2 ^ b + z % 2 ^ b + c) +
      (x / 2 ^ b + y / 2 ^ b + z / 2 ^ b) * 2 ^ b := by
    have hx := Nat.div_add_mod x (2 ^ b)
    have hy := Nat.div_add_mod y (2 ^ b)
    have hz := Nat.div_add_mod z (2 ^ b)
    rw [Nat.mul_comm] at hx hy hz
    rw [Nat.add_mul, Nat.add_mul]
    omega
  rw [hsplit, Nat.add_mul_div_right _ _ hpow]
  omega

private theorem bv_xor_eq_add_of_disjoint {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    x ^^^ y = x + y := by
  have hadd_le : ∀ m (p q : Nat), (∀ i < m, (p.testBit i && q.testBit i) = false) →
      p % 2 ^ m + q % 2 ^ m < 2 ^ m := by
    intro m; induction m with
    | zero => intro p q _; simp [Nat.mod_one]
    | succ m ihm =>
      intro p q hd
      have hprev := ihm p q (fun i hi => hd i (by omega))
      have hbm := hd m (by omega)
      rw [nat_mod_pow_succ p m, nat_mod_pow_succ q m]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hbm
      have hp := Nat.mod_lt (p / 2 ^ m) (by omega : 0 < 2)
      have hq := Nat.mod_lt (q / 2 ^ m) (by omega : 0 < 2)
      have hm_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      by_cases h1 : p / 2 ^ m % 2 = 1
      · have h2 : q / 2 ^ m % 2 = 0 := by simp [h1] at hbm; omega
        rw [h1, h2]; omega
      · have h10 : p / 2 ^ m % 2 = 0 := by omega
        rw [h10]
        by_cases h2 : q / 2 ^ m % 2 = 1
        · rw [h2]; omega
        · have h20 : q / 2 ^ m % 2 = 0 := by omega
          rw [h20]; omega
  have hnat : ∀ n (a b : Nat), (∀ i < n, (a.testBit i && b.testBit i) = false) →
      (a ^^^ b) % 2 ^ n = (a + b) % 2 ^ n := by
    intro n; induction n with
    | zero => intro a b _; simp [Nat.mod_one]
    | succ n ih =>
      intro a b hdisj
      have hlo := ih a b (fun i hi => hdisj i (by omega))
      have hcarry : (a % 2 ^ n + b % 2 ^ n) / 2 ^ n = 0 :=
        Nat.div_eq_of_lt (hadd_le n a b (fun i hi => hdisj i (by omega)))
      rw [nat_mod_pow_succ (a ^^^ b) n, hlo, nat_mod_pow_succ (a + b) n]
      have hdiv_xor : (a ^^^ b) / 2 ^ n % 2 = ((a / 2 ^ n) % 2 + (b / 2 ^ n) % 2) % 2 := by
        rw [← nat_bit_eq_div_mod (a ^^^ b) n, Nat.testBit_xor,
            Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have ha := Nat.mod_lt (a / 2 ^ n) (by omega : 0 < 2)
        have hb := Nat.mod_lt (b / 2 ^ n) (by omega : 0 < 2)
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with ha1 | ha0 <;>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with hb1 | hb0 <;> simp_all
      have hdiv_add : (a + b) / 2 ^ n % 2 = ((a / 2 ^ n) % 2 + (b / 2 ^ n) % 2) % 2 := by
        have hs := add_div_pow_mod2 a b 0 0 n
        simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, hcarry] at hs
        exact hs
      rw [hdiv_xor, hdiv_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  have h1 := hnat w x.toNat y.toNat (fun i hi => by
    have hbit := congrArg (fun v : BitVec w => v.getLsbD i) h
    change (x.toNat.testBit i && y.toNat.testBit i) = false
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD] using hbit)
  rwa [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)] at h1

private theorem bv_add_eq_xor_add_mul_and {w : Nat} (x y : BitVec w) :
    x + y = (x ^^^ y) + 2#w * (x &&& y) := by
  have hfull : ∀ s a b : Nat, a + b ≤ s → a + b = (a ^^^ b) + 2 * (a &&& b) := by
    intro s; induction s with
    | zero =>
      intro a b hle
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    | succ s ih =>
      intro a b hle
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have hih := ih (a / 2) (b / 2) (by omega)
        have hxm : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
          have h := Nat.testBit_xor a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          have hx : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hx with h3 | h3
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
        have ham : (a &&& b) % 2 = (a % 2) * (b % 2) := by
          have h := Nat.testBit_and a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          have hn : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hn with h3 | h3
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3] at h; cases h
          · rw [h1, h2, h3]
        have hxd : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
              Nat.testBit_div_two, Nat.testBit_div_two]
        have had : (a &&& b) / 2 = a / 2 &&& b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and,
              Nat.testBit_div_two, Nat.testBit_div_two]
        have ha_sp := Nat.div_add_mod a 2
        have hb_sp := Nat.div_add_mod b 2
        have hx_sp := Nat.div_add_mod (a ^^^ b) 2
        have hn_sp := Nat.div_add_mod (a &&& b) 2
        have hbits : a % 2 + b % 2 = (a % 2 + b % 2) % 2 + 2 * ((a % 2) * (b % 2)) := by
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
        omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_and,
             BitVec.toNat_ofNat]
  have hf := hfull (x.toNat + y.toNat) x.toNat y.toNat (Nat.le_refl _)
  cases w with
  | zero => simp [Nat.mod_one]
  | succ k =>
    cases k with
    | zero =>
      have hx : x.toNat = 0 ∨ x.toNat = 1 := by have := x.isLt; omega
      have hy : y.toNat = 0 ∨ y.toNat = 1 := by have := y.isLt; omega
      have : (2 ^ 1 : Nat) = 2 := rfl
      rw [this]
      rcases hx with hx0 | hx0 <;> rcases hy with hy0 | hy0 <;>
        (rw [hx0, hy0]; decide)
    | succ m =>
      have h2lt : 2 < 2 ^ (m + 2) := by
        have : 4 ≤ 2 ^ (m + 2) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ m + 2 by omega)
          simpa using this
        omega
      rw [Nat.mod_eq_of_lt h2lt]
      have hstep :
          ((x.toNat ^^^ y.toNat) + 2 * (x.toNat &&& y.toNat) % 2 ^ (m + 2)) % 2 ^ (m + 2) =
          ((x.toNat ^^^ y.toNat) + 2 * (x.toNat &&& y.toNat)) % 2 ^ (m + 2) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hstep, ← hf]

-- ============================================================================
-- Part A: Zero-FN `M3`/`M4` `M9 -> BITS9` Algebraic Pruner Laws
-- ============================================================================

/-- 3-term Stage-5 carry sequence for `W12L = KC12 - ch12 - E8L`
    (`KC12 + ~~~ch12 + ~~~E8L + 2`, initialized with `c_w 0 = 2`). -/
def w12Carry3 (kc ch e8 : BitVec 32) : Nat → Nat
  | 0 => 2
  | b + 1 =>
    (bv_bit_nat kc b + (1 - bv_bit_nat ch b) + (1 - bv_bit_nat e8 b) + w12Carry3 kc ch e8 b) / 2

def w12Sum3 (kc ch e8 : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat kc b + (1 - bv_bit_nat ch b) + (1 - bv_bit_nat e8 b) + w12Carry3 kc ch e8 b

/-- 2-term carry sequence for `C12L = KC12 - ch12` (initialized with `1`). -/
def c12Carry (kc ch : BitVec 32) : Nat → Nat
  | 0 => 1
  | b + 1 =>
    (bv_bit_nat kc b + (1 - bv_bit_nat ch b) + c12Carry kc ch b) / 2

def c12Sum (kc ch : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat kc b + (1 - bv_bit_nat ch b) + c12Carry kc ch b

/-- 2-term Stage-6 carry sequence for `W12L = C12L - E8L` (initialized with `1`). -/
def w12Carry2 (c12 e8 : BitVec 32) : Nat → Nat
  | 0 => 1
  | b + 1 =>
    (bv_bit_nat c12 b + (1 - bv_bit_nat e8 b) + w12Carry2 c12 e8 b) / 2

def w12Sum2 (c12 e8 : BitVec 32) (b : Nat) : Nat :=
  bv_bit_nat c12 b + (1 - bv_bit_nat e8 b) + w12Carry2 c12 e8 b

/-- **A1: 3-Term Carry Invariant `c_w ∈ {0, 1, 2}`:**
    Across every bit step `b`, the carry state of `KC12 - ch12 - E8L` stays
    strictly bounded by `2` (`w12Carry3 ∈ {0, 1, 2}`), validating the 3-state
    carry representation across the forward and reverse passes. -/
theorem w12_carry_invariant_lt3 (kc ch e8 : BitVec 32) (b : Nat) :
    w12Carry3 kc ch e8 b ≤ 2 := by
  induction b with
  | zero => unfold w12Carry3; omega
  | succ b ih =>
    unfold w12Carry3
    have h1 := bv_bit_nat_le_one kc b
    have h2 := bv_bit_nat_le_one ch b
    have h3 := bv_bit_nat_le_one e8 b
    omega

private theorem w12Carry3_closed (kc ch e8 : BitVec 32) {b : Nat} (hb : b ≤ 32) :
    w12Carry3 kc ch e8 b =
    (kc.toNat % 2 ^ b + (~~~ch).toNat % 2 ^ b + (~~~e8).toNat % 2 ^ b + 2) / 2 ^ b := by
  induction b with
  | zero => simp [w12Carry3, Nat.mod_one]
  | succ b ih =>
    have hlt : b < 32 := by omega
    rw [w12Carry3, ih (by omega), add3_mod_pow_succ_div]
    have hk : bv_bit_nat kc b = (kc.toNat / 2 ^ b) % 2 := nat_bit_eq_div_mod kc.toNat b
    have hc : 1 - bv_bit_nat ch b = ((~~~ch).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq ch hlt]
      exact nat_bit_eq_div_mod (~~~ch).toNat b
    have he : 1 - bv_bit_nat e8 b = ((~~~e8).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq e8 hlt]
      exact nat_bit_eq_div_mod (~~~e8).toNat b
    rw [hk, hc, he]

private theorem w12_sub_eq_add_not_two (kc ch e8 : BitVec 32) :
    kc - ch - e8 = kc + (~~~ch) + (~~~e8) + 2#32 := by
  rw [bv_sub_eq, bv_sub_eq, bv_neg_eq_not_add_one ch, bv_neg_eq_not_add_one e8]
  have h1 : (kc + (~~~ch + 1#32)) + (~~~e8 + 1#32) = kc + (~~~ch) + (~~~e8) + (1#32 + 1#32) := by
    ac_rfl
  rw [h1]
  rfl

/-- **A2: Exact 3-Term Bit-Step Equivalence for `W12L = KC12 - ch12 - E8L`:**
    For every bit `b < 32`, `w12Sum3 kc ch e8 b % 2` equals the exact FIPS
    32-bit difference bit `(KC12 - ch12 - E8L)[b]`, and
    `w12Sum3 = W12L[b] + 2 * w12Carry3 (b + 1)`. -/
theorem w12_three_term_carry_exact (kc ch e8 : BitVec 32) {b : Nat} (hb : b < 32) :
    bv_bit_nat (kc - ch - e8) b = w12Sum3 kc ch e8 b % 2 ∧
    w12Sum3 kc ch e8 b = bv_bit_nat (kc - ch - e8) b + 2 * w12Carry3 kc ch e8 (b + 1) := by
  have hbit : bv_bit_nat (kc - ch - e8) b = w12Sum3 kc ch e8 b % 2 := by
    rw [w12_sub_eq_add_not_two]
    unfold bv_bit_nat w12Sum3
    have hpow : 2 ^ b ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    have htoNat : (kc + (~~~ch) + (~~~e8) + 2#32).toNat =
        (kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
    have hdiv_mod :
        ((kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) % 2 ^ 32 / 2 ^ b) % 2 =
        ((kc.toNat + (~~~ch).toNat + (~~~e8).toNat + 2) / 2 ^ b) % 2 := by
      have heq : 2 ^ 32 = 2 ^ b * 2 ^ (32 - b) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - b) := by
        have hpos : 32 - b = (32 - b - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - b - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change ((kc + (~~~ch) + (~~~e8) + 2#32).toNat.testBit b).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod, add_div_pow_mod2]
    rw [w12Carry3_closed kc ch e8 (by omega)]
    have hk : bv_bit_nat kc b = (kc.toNat / 2 ^ b) % 2 := nat_bit_eq_div_mod kc.toNat b
    have hc : 1 - bv_bit_nat ch b = ((~~~ch).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq ch hb]; exact nat_bit_eq_div_mod (~~~ch).toNat b
    have he : 1 - bv_bit_nat e8 b = ((~~~e8).toNat / 2 ^ b) % 2 := by
      rw [← bv_bit_not_eq e8 hb]; exact nat_bit_eq_div_mod (~~~e8).toNat b
    rw [← hk, ← hc, ← he]
  refine ⟨hbit, ?_⟩
  rw [hbit]
  unfold w12Carry3 w12Sum3
  omega

/-- **A3: Stage-5 / Stage-6 Carry Decomposition Equivalence:**
    Stage-5's 3-term carry `c_w ∈ {0, 1, 2}` equals the exact sum of the
    `C12L = KC12 - ch12` carry (`∈ {0, 1}`) and Stage-6's `W12L = C12L - E8L`
    carry (`∈ {0, 1}`), and both yield the identical bit `W12L[b]` for every
    `b < 32`. -/
theorem w12_two_term_carry_equiv (kc ch e8 : BitVec 32) {b : Nat} (hb : b < 32) :
    c12Carry kc ch b ≤ 1 ∧
    w12Carry2 (kc - ch) e8 b ≤ 1 ∧
    w12Carry3 kc ch e8 b = c12Carry kc ch b + w12Carry2 (kc - ch) e8 b ∧
    w12Sum3 kc ch e8 b % 2 = w12Sum2 (kc - ch) e8 b % 2 := by
  have hc12_le : ∀ n, c12Carry kc ch n ≤ 1 := by
    intro n; induction n with
    | zero => unfold c12Carry; omega
    | succ n ih =>
      unfold c12Carry
      have h1 := bv_bit_nat_le_one kc n
      have h2 := bv_bit_nat_le_one ch n
      omega
  have hw2_le : ∀ n, w12Carry2 (kc - ch) e8 n ≤ 1 := by
    intro n; induction n with
    | zero => unfold w12Carry2; omega
    | succ n ih =>
      unfold w12Carry2
      have h1 := bv_bit_nat_le_one (kc - ch) n
      have h2 := bv_bit_nat_le_one e8 n
      omega
  have hc12_bit : ∀ n < 32, bv_bit_nat (kc - ch) n = c12Sum kc ch n % 2 := by
    intro n hn
    have hclosed : ∀ m ≤ 32, c12Carry kc ch m =
        (kc.toNat % 2 ^ m + (~~~ch).toNat % 2 ^ m + 1) / 2 ^ m := by
      intro m hm; induction m with
      | zero => simp [c12Carry, Nat.mod_one]
      | succ m ih =>
        have hlt : m < 32 := by omega
        rw [c12Carry, ih (by omega)]
        have h := add3_mod_pow_succ_div kc.toNat (~~~ch).toNat 0 1 m
        simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at h
        rw [h]
        have hk : bv_bit_nat kc m = (kc.toNat / 2 ^ m) % 2 := nat_bit_eq_div_mod kc.toNat m
        have hc : 1 - bv_bit_nat ch m = ((~~~ch).toNat / 2 ^ m) % 2 := by
          rw [← bv_bit_not_eq ch hlt]; exact nat_bit_eq_div_mod (~~~ch).toNat m
        rw [hk, hc]
    have hsub : kc - ch = kc + (~~~ch) + 1#32 := by
      rw [bv_sub_eq, bv_neg_eq_not_add_one ch, BitVec.add_assoc]
    rw [hsub]
    unfold bv_bit_nat c12Sum
    have htoNat : (kc + (~~~ch) + 1#32).toNat = (kc.toNat + (~~~ch).toNat + 1) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
    have hdiv_mod :
        ((kc.toNat + (~~~ch).toNat + 1) % 2 ^ 32 / 2 ^ n) % 2 =
        ((kc.toNat + (~~~ch).toNat + 1) / 2 ^ n) % 2 := by
      have heq : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - n) := by
        have hpos : 32 - n = (32 - n - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - n - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change ((kc + (~~~ch) + 1#32).toNat.testBit n).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod]
    have hsplit := add_div_pow_mod2 kc.toNat (~~~ch).toNat 0 1 n
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at hsplit
    rw [hsplit, hclosed n (by omega)]
    have hk : bv_bit_nat kc n = (kc.toNat / 2 ^ n) % 2 := nat_bit_eq_div_mod kc.toNat n
    have hc : 1 - bv_bit_nat ch n = ((~~~ch).toNat / 2 ^ n) % 2 := by
      rw [← bv_bit_not_eq ch hn]; exact nat_bit_eq_div_mod (~~~ch).toNat n
    rw [← hk, ← hc]
  have hw2_bit : ∀ n < 32, bv_bit_nat (kc - ch - e8) n = w12Sum2 (kc - ch) e8 n % 2 := by
    intro n hn
    have hclosed : ∀ m ≤ 32, w12Carry2 (kc - ch) e8 m =
        ((kc - ch).toNat % 2 ^ m + (~~~e8).toNat % 2 ^ m + 1) / 2 ^ m := by
      intro m hm; induction m with
      | zero => simp [w12Carry2, Nat.mod_one]
      | succ m ih =>
        have hlt : m < 32 := by omega
        rw [w12Carry2, ih (by omega)]
        have h := add3_mod_pow_succ_div (kc - ch).toNat (~~~e8).toNat 0 1 m
        simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at h
        rw [h]
        have hk : bv_bit_nat (kc - ch) m = ((kc - ch).toNat / 2 ^ m) % 2 :=
          nat_bit_eq_div_mod (kc - ch).toNat m
        have he : 1 - bv_bit_nat e8 m = ((~~~e8).toNat / 2 ^ m) % 2 := by
          rw [← bv_bit_not_eq e8 hlt]; exact nat_bit_eq_div_mod (~~~e8).toNat m
        rw [hk, he]
    have hsub : kc - ch - e8 = (kc - ch) + (~~~e8) + 1#32 := by
      rw [bv_sub_eq, bv_neg_eq_not_add_one e8, BitVec.add_assoc]
    rw [hsub]
    unfold bv_bit_nat w12Sum2
    have htoNat : ((kc - ch) + (~~~e8) + 1#32).toNat =
        ((kc - ch).toNat + (~~~e8).toNat + 1) % 2 ^ 32 := by
      simp [BitVec.toNat_add]
      omega
    have hdiv_mod :
        (((kc - ch).toNat + (~~~e8).toNat + 1) % 2 ^ 32 / 2 ^ n) % 2 =
        (((kc - ch).toNat + (~~~e8).toNat + 1) / 2 ^ n) % 2 := by
      have heq : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [heq, Nat.mod_mul_right_div_self]
      have hdvd : 2 ∣ 2 ^ (32 - n) := by
        have hpos : 32 - n = (32 - n - 1) + 1 := by omega
        rw [hpos, Nat.pow_succ]
        exact ⟨2 ^ (32 - n - 1), by omega⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    change (((kc - ch) + (~~~e8) + 1#32).toNat.testBit n).toNat = _
    rw [nat_bit_eq_div_mod, htoNat, hdiv_mod]
    have hsplit := add_div_pow_mod2 (kc - ch).toNat (~~~e8).toNat 0 1 n
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div] at hsplit
    rw [hsplit, hclosed n (by omega)]
    have hk : bv_bit_nat (kc - ch) n = ((kc - ch).toNat / 2 ^ n) % 2 :=
      nat_bit_eq_div_mod (kc - ch).toNat n
    have he : 1 - bv_bit_nat e8 n = ((~~~e8).toNat / 2 ^ n) % 2 := by
      rw [← bv_bit_not_eq e8 hn]; exact nat_bit_eq_div_mod (~~~e8).toNat n
    rw [← hk, ← he]
  have hcarry_eq : ∀ n ≤ 32, w12Carry3 kc ch e8 n = c12Carry kc ch n + w12Carry2 (kc - ch) e8 n := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < 32 := by omega
      have hcs_le : c12Sum kc ch n = bv_bit_nat (kc - ch) n + 2 * c12Carry kc ch (n + 1) := by
        rw [hc12_bit n hlt]; unfold c12Carry c12Sum; omega
      have hsum_eq : w12Sum3 kc ch e8 n =
          2 * c12Carry kc ch (n + 1) + w12Sum2 (kc - ch) e8 n := by
        unfold w12Sum3 w12Sum2
        rw [ih (by omega)]
        have : bv_bit_nat kc n + (1 - bv_bit_nat ch n) + c12Carry kc ch n = c12Sum kc ch n := rfl
        omega
      change w12Sum3 kc ch e8 n / 2 = c12Carry kc ch (n + 1) + w12Carry2 (kc - ch) e8 (n + 1)
      rw [hsum_eq]
      unfold w12Carry2 w12Sum2
      omega
  refine ⟨hc12_le b, hw2_le b, hcarry_eq b (by omega), ?_⟩
  rw [← (w12_three_term_carry_exact kc ch e8 hb).1, hw2_bit b hb]

/-- **A4: `s1` Bit-31 Differential Mask Identity:**
    Flipping bit 31 of `W17L` flips exactly bits `{12, 14, 21}` (`0x00205000`)
    in `s1(W17L)`. -/
theorem s1_flip_bit31_xor_mask (w17 : BitVec 32) :
    s1 (w17 ^^^ H32) = s1 w17 ^^^ W12_ZC_MASK := by
  have hlin : s1 (w17 ^^^ H32) = s1 w17 ^^^ s1 H32 := by
    have hlin_b : ∀ (a1 a2 b1 b2 c1 c2 : Bool),
        (((a1 ^^ a2) ^^ (b1 ^^ b2)) ^^ (c1 ^^ c2)) = (((a1 ^^ b1) ^^ c1) ^^ ((a2 ^^ b2) ^^ c2)) := by
      intro a1 a2 b1 b2 c1 c2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [s1, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight,
               hi, decide_true, Bool.true_and]
    split <;> split <;> exact hlin_b _ _ _ _ _ _
  rw [hlin]
  have hs1H : s1 H32 = W12_ZC_MASK := by decide
  rw [hs1H]

private theorem xor_sub_mask12_14_21_toNat (x : BitVec 32) :
    let m := W12_ZC_MASK
    let d12 : Int := if x.getLsbD 12 then -(2 ^ 12 : Int) else (2 ^ 12 : Int)
    let d14 : Int := if x.getLsbD 14 then -(2 ^ 14 : Int) else (2 ^ 14 : Int)
    let d21 : Int := if x.getLsbD 21 then -(2 ^ 21 : Int) else (2 ^ 21 : Int)
    (x ^^^ m) - x = BitVec.ofInt 32 (d12 + d14 + d21) := by
  intro m d12 d14 d21
  have hstep : ∀ (y : BitVec 32) (k : Nat), k < 31 →
      (y ^^^ (1#32 <<< k)) - y =
      BitVec.ofInt 32 (if y.getLsbD k then -(2 ^ k : Int) else (2 ^ k : Int)) := by
    intro y k hk
    have hpow_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hmask_toNat : (1#32 <<< k).toNat = 2 ^ k := by
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hpow_lt, Nat.shiftLeft_eq]
    cases hb : y.getLsbD k with
    | false =>
      have hy_xor : (y ^^^ (1#32 <<< k)) = y + (1#32 <<< k) := by
        apply BitVec.eq_of_toNat_eq
        have hdisj : y &&& (1#32 <<< k) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
            BitVec.getLsbD_zero]
          by_cases hik : i = k
          · subst hik; simpa [hi, BitVec.getLsbD] using hb
          · by_cases hlt : i < k
            · simp [hi, hlt]
            · have hne : i - k ≠ 0 := by omega
              simp [hi, hlt, hne]
        have hadd := bv_xor_eq_add_of_disjoint y (1#32 <<< k) hdisj
        exact congrArg BitVec.toNat hadd
      rw [hy_xor]
      rw [show y + 1#32 <<< k - y = 1#32 <<< k + y - y by rw [BitVec.add_comm]]
      rw [bv_add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      rw [hmask_toNat]
      simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
      have hcast : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by simp
      rw [hcast]
      have hle_int : (0 : Int) ≤ (2 ^ k : Int) := by
        exact_mod_cast (Nat.zero_le (2 ^ k))
      have hlt_int : (2 ^ k : Int) < (2 ^ 32 : Int) := by
        exact_mod_cast hpow_lt
      rw [Int.emod_eq_of_lt hle_int hlt_int]
      exact (Int.toNat_natCast (2 ^ k)).symm
    | true =>
      have hy_xor : y = (y ^^^ (1#32 <<< k)) + (1#32 <<< k) := by
        have hdisj : (y ^^^ (1#32 <<< k)) &&& (1#32 <<< k) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_one, BitVec.getLsbD_zero]
          by_cases hik : i = k
          · subst hik; simpa [hi, BitVec.getLsbD] using hb
          · by_cases hlt : i < k
            · simp [hi, hlt]
            · have hne : i - k ≠ 0 := by omega
              simp [hi, hlt, hne]
        have hadd := bv_xor_eq_add_of_disjoint (y ^^^ (1#32 <<< k)) (1#32 <<< k) hdisj
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at hadd
        exact hadd
      have hsub : (y ^^^ (1#32 <<< k)) - y = -(1#32 <<< k) := by
        have h1 : (y ^^^ (1#32 <<< k)) - ((y ^^^ (1#32 <<< k)) + (1#32 <<< k)) = -(1#32 <<< k) := by
          rw [bv_sub_eq, bv_neg_add, ← BitVec.add_assoc, bv_add_neg_self, BitVec.zero_add]
        conv => lhs; rhs; rw [hy_xor]
        exact h1
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, hmask_toNat]
      simp only [ite_true, BitVec.toNat_ofInt]
      have hcast : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by simp
      have hmod : (-(2 ^ k : Int)) % (2 ^ 32 : Int) = ((2 ^ 32 - 2 ^ k : Nat) : Int) := by
        have hlt_int : (2 ^ k : Int) < (2 ^ 32 : Int) := by exact_mod_cast hpow_lt
        have hpos_int : (0 : Int) < (2 ^ k : Int) := by exact_mod_cast Nat.pow_pos (by omega : 0 < 2) (n := k)
        have hsub_eq : (-(2 ^ k : Int)) = ((2 ^ 32 - 2 ^ k : Nat) : Int) + (-1) * (2 ^ 32 : Int) := by
          have : ((2 ^ 32 - 2 ^ k : Nat) : Int) = (2 ^ 32 : Int) - (2 ^ k : Int) := by
            rw [Int.ofNat_sub (Nat.le_of_lt hpow_lt)]; simp
          rw [this]; omega
        rw [hsub_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hcast, hmod, Int.toNat_natCast]
      rw [Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 2 ^ 32) (Nat.pow_pos (by omega : 0 < 2) (n := k)))]
  have hm_decomp : m = (1#32 <<< 12) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21) := by decide
  let x1 := x ^^^ (1#32 <<< 12)
  let x2 := x1 ^^^ (1#32 <<< 14)
  let x3 := x2 ^^^ (1#32 <<< 21)
  have hx3 : x ^^^ m = x3 := by
    change x ^^^ m = (x ^^^ (1#32 <<< 12)) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21)
    rw [hm_decomp]; ac_rfl
  have htel : x3 - x = (x3 - x2) + (x2 - x1) + (x1 - x) := by
    rw [bv_sub_eq, bv_sub_eq, bv_sub_eq, bv_sub_eq]
    rw [BitVec.add_assoc x3 (-x2) (x2 + -x1), ← BitVec.add_assoc (-x2) x2 (-x1),
        bv_neg_add_self, BitVec.zero_add, BitVec.add_assoc x3 (-x1) (x1 + -x),
        ← BitVec.add_assoc (-x1) x1 (-x), bv_neg_add_self, BitVec.zero_add]
  have hb14 : x1.getLsbD 14 = x.getLsbD 14 := by simp [x1]
  have hb21 : x2.getLsbD 21 = x.getLsbD 21 := by simp [x2, x1]
  rw [hx3, htel, hstep x2 21 (by omega), hstep x1 14 (by omega), hstep x 12 (by omega)]
  rw [hb14, hb21]
  rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 1
  omega

/-- **A5: Exact Zero-Carry Necessity at `{12, 14, 21}` (`xW12 = 0x00205000`):**
    Given `W17R = W17L ^^^ H32`, `dW12 = -(s1 W17R - s1 W17L)`, and
    `W12R = W12L + dW12`, the target XOR difference `W12L ^^^ W12R = 0x00205000`
    holds **if and only if** `W12L` matches `w12_zc_val = (~~~(s1 W17L)) &&& 0x00205000`
    on all three bits `{12, 14, 21}`. -/
theorem w12_zero_carry_necessity_iff (w12L w17L : BitVec 32) :
    let dW12 := -(s1 (w17L ^^^ H32) - s1 w17L)
    let w12R := w12L + dW12
    (w12L ^^^ w12R = W12_ZC_MASK) ↔
    (w12L &&& W12_ZC_MASK = (~~~(s1 w17L)) &&& W12_ZC_MASK) := by
  intro dW12 w12R
  have hdW12_eq : dW12 =
      BitVec.ofInt 32
        ((if (s1 w17L).getLsbD 12 then (2 ^ 12 : Int) else -(2 ^ 12 : Int)) +
         (if (s1 w17L).getLsbD 14 then (2 ^ 14 : Int) else -(2 ^ 14 : Int)) +
         (if (s1 w17L).getLsbD 21 then (2 ^ 21 : Int) else -(2 ^ 21 : Int))) := by
    change -(s1 (w17L ^^^ H32) - s1 w17L) = _
    rw [s1_flip_bit31_xor_mask w17L, xor_sub_mask12_14_21_toNat (s1 w17L), ← BitVec.ofInt_neg]
    congr 1
    cases (s1 w17L).getLsbD 12 <;>
    cases (s1 w17L).getLsbD 14 <;>
    cases (s1 w17L).getLsbD 21 <;> decide
  have hiff_eq : (w12L ^^^ w12R = W12_ZC_MASK) ↔ (w12R = w12L ^^^ W12_ZC_MASK) := by
    constructor
    · intro h; rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · intro h; rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hiff_eq]
  have hsub_iff : (w12R = w12L ^^^ W12_ZC_MASK) ↔ (dW12 = (w12L ^^^ W12_ZC_MASK) - w12L) := by
    constructor
    · intro h
      have h1 := congrArg (fun v => v - w12L) h
      dsimp only [w12R] at h1
      rw [BitVec.add_comm, bv_add_sub_cancel] at h1
      exact h1
    · intro h
      dsimp only [w12R]
      rw [h, BitVec.add_comm, bv_sub_add_cancel]
  rw [hsub_iff, hdW12_eq, xor_sub_mask12_14_21_toNat w12L]
  have hmask_iff :
      (w12L &&& W12_ZC_MASK = (~~~(s1 w17L)) &&& W12_ZC_MASK) ↔
      (w12L.getLsbD 12 = !(s1 w17L).getLsbD 12 ∧
       w12L.getLsbD 14 = !(s1 w17L).getLsbD 14 ∧
       w12L.getLsbD 21 = !(s1 w17L).getLsbD 21) := by
    constructor
    · intro h
      have hb12 := congrArg (fun v : BitVec 32 => v.getLsbD 12) h
      have hb14 := congrArg (fun v : BitVec 32 => v.getLsbD 14) h
      have hb21 := congrArg (fun v : BitVec 32 => v.getLsbD 21) h
      exact ⟨by simpa [W12_ZC_MASK] using hb12,
             by simpa [W12_ZC_MASK] using hb14,
             by simpa [W12_ZC_MASK] using hb21⟩
    · rintro ⟨h12, h14, h21⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases c12 : i = 12
      · subst c12; simpa [W12_ZC_MASK] using h12
      · by_cases c14 : i = 14
        · subst c14; simpa [W12_ZC_MASK] using h14
        · by_cases c21 : i = 21
          · subst c21; simpa [W12_ZC_MASK] using h21
          · have hzero : W12_ZC_MASK.getLsbD i = false := by
              have : ∀ j : Fin 32, j.val ≠ 12 → j.val ≠ 14 → j.val ≠ 21 →
                  W12_ZC_MASK.getLsbD j.val = false := by decide
              exact this ⟨i, hi⟩ c12 c14 c21
            simp [hzero]
  rw [hmask_iff]
  have hofInt_eq_iff : ∀ (a b : Int),
      (-2 ^ 31 : Int) ≤ a → a < (2 ^ 31 : Int) →
      (-2 ^ 31 : Int) ≤ b → b < (2 ^ 31 : Int) →
      (BitVec.ofInt 32 a = BitVec.ofInt 32 b ↔ a = b) := by
    intro a b ha1 ha2 hb1 hb2
    constructor
    · intro h
      have htn := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_def, Int.bmod_def] at htn
      omega
    · intro h; rw [h]
  rw [hofInt_eq_iff]
  · have hsign : ∀ (s w : Bool), (if s then (1 : Int) else -1) = (if w then -1 else 1) ↔ (w = !s) := by
      intro s w; cases s <;> cases w <;> decide
    have huniq : ∀ (a1 b1 a2 b2 a3 b3 : Bool),
        (((if a1 then (2 ^ 12 : Int) else -(2 ^ 12 : Int)) +
          (if a2 then (2 ^ 14 : Int) else -(2 ^ 14 : Int)) +
          (if a3 then (2 ^ 21 : Int) else -(2 ^ 21 : Int))) =
         ((if b1 then -(2 ^ 12 : Int) else (2 ^ 12 : Int)) +
          (if b2 then -(2 ^ 14 : Int) else (2 ^ 14 : Int)) +
          (if b3 then -(2 ^ 21 : Int) else (2 ^ 21 : Int)))) ↔
        (b1 = !a1 ∧ b2 = !a2 ∧ b3 = !a3) := by
      intro a1 b1 a2 b2 a3 b3
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
        (simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false,
                    and_self, and_false, false_and, true_and, and_true]; try decide)
    exact huniq _ _ _ _ _ _
  all_goals
    split <;> split <;> split <;> omega

/-- The 9 RREF target bits `T[0..8]` computed by `compute_b9_targets` in
    `s8_14_closer_m9opt`. -/
structure B9Targets where
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
  t4 : Bool
  t5 : Bool
  t6 : Bool
  t7 : Bool
  t8 : Bool

def computeB9Targets (s1W16L w12Zc : BitVec 32) : B9Targets :=
  let z12 := w12Zc.getLsbD 12
  let z14 := w12Zc.getLsbD 14
  let z21 := w12Zc.getLsbD 21
  let j3  := s1W16L.getLsbD 3
  let j5  := s1W16L.getLsbD 5
  let j7  := s1W16L.getLsbD 7
  let j9  := s1W16L.getLsbD 9
  let j11 := s1W16L.getLsbD 11
  let j14 := s1W16L.getLsbD 14
  let j18 := s1W16L.getLsbD 18
  let j26 := s1W16L.getLsbD 26
  let j28 := s1W16L.getLsbD 28
  { t0 := j3 ^^ j7 ^^ j18 ^^ z14
    t1 := j3 ^^ z21
    t2 := j7 ^^ z14
    t3 := j11 ^^ j26 ^^ z12 ^^ z14
    t4 := j11 ^^ z14
    t5 := j14 ^^ z21
    t6 := j28 ^^ z14
    t7 := j5 ^^ z12
    t8 := j9 ^^ z12 }

/-- Conjunction of the 9 disjoint-chain RREF parity equations on `W12L`. -/
def b9RrefHolds (w12 : BitVec 32) (T : B9Targets) : Bool :=
  ((w12.getLsbD 4  ^^ w12.getLsbD 6)  == T.t0) &&
  ((w12.getLsbD 6  ^^ w12.getLsbD 10) == T.t1) &&
  ((w12.getLsbD 10 ^^ w12.getLsbD 25) == T.t2) &&
  ((w12.getLsbD 1  ^^ w12.getLsbD 18) == T.t3) &&
  ((w12.getLsbD 18 ^^ w12.getLsbD 29) == T.t4) &&
  ((w12.getLsbD 0  ^^ w12.getLsbD 17) == T.t5) &&
  ((w12.getLsbD 3  ^^ w12.getLsbD 31) == T.t6) &&
  ((w12.getLsbD 8  ^^ w12.getLsbD 23) == T.t7) &&
  ((w12.getLsbD 16 ^^ w12.getLsbD 27) == T.t8)

private theorem bx_eq_iff {a b : Bool} : (a ^^ b = false) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bx_cancel_r (a b : Bool) : a ^^ b ^^ b = a := by
  cases a <;> cases b <;> rfl

private theorem bx_eq_move (a b c : Bool) : (a ^^ b = c) ↔ (a = c ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- **A6: Exact `BITS9` RREF Logical Equivalence (0-FN Guarantee):**
    Assuming the three fixed zero-carry bits `w12[12] = zc[12]`,
    `w12[14] = zc[14]`, `w12[21] = zc[21]`, the 6 disjoint RREF parity chains
    in `s8_14_closer_m9opt` (`T[0..8]`) are **100% logically equivalent** to the
    original FIPS `BITS9` system `s0(W12L) &&& 0x14044aa8 = s1(W16L) &&& 0x14044aa8`. -/
theorem bits9_rref_equiv (w12 s1W16L w12Zc : BitVec 32)
    (hz12 : w12.getLsbD 12 = w12Zc.getLsbD 12)
    (hz14 : w12.getLsbD 14 = w12Zc.getLsbD 14)
    (hz21 : w12.getLsbD 21 = w12Zc.getLsbD 21) :
    (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK) ↔
    b9RrefHolds w12 (computeB9Targets s1W16L w12Zc) = true := by
  have hfips : (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK) ↔
      (((w12.getLsbD 10 ^^ w12.getLsbD 21 ^^ w12.getLsbD 6)  = s1W16L.getLsbD 3) ∧
       ((w12.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8)  = s1W16L.getLsbD 5) ∧
       ((w12.getLsbD 14 ^^ w12.getLsbD 25 ^^ w12.getLsbD 10) = s1W16L.getLsbD 7) ∧
       ((w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12.getLsbD 12) = s1W16L.getLsbD 9) ∧
       ((w12.getLsbD 18 ^^ w12.getLsbD 29 ^^ w12.getLsbD 14) = s1W16L.getLsbD 11) ∧
       ((w12.getLsbD 21 ^^ w12.getLsbD 0  ^^ w12.getLsbD 17) = s1W16L.getLsbD 14) ∧
       ((w12.getLsbD 25 ^^ w12.getLsbD 4  ^^ w12.getLsbD 21) = s1W16L.getLsbD 18) ∧
       ((w12.getLsbD 1  ^^ w12.getLsbD 12 ^^ w12.getLsbD 29) = s1W16L.getLsbD 26) ∧
       ((w12.getLsbD 3  ^^ w12.getLsbD 14 ^^ w12.getLsbD 31) = s1W16L.getLsbD 28)) := by
    constructor
    · intro h
      have g (b : Nat) := congrArg (fun v : BitVec 32 => v.getLsbD b) h
      exact ⟨by simpa [s0, BITS9_MASK] using g 3,
             by simpa [s0, BITS9_MASK] using g 5,
             by simpa [s0, BITS9_MASK] using g 7,
             by simpa [s0, BITS9_MASK] using g 9,
             by simpa [s0, BITS9_MASK] using g 11,
             by simpa [s0, BITS9_MASK] using g 14,
             by simpa [s0, BITS9_MASK] using g 18,
             by simpa [s0, BITS9_MASK] using g 26,
             by simpa [s0, BITS9_MASK] using g 28⟩
    · rintro ⟨e3, e5, e7, e9, e11, e14, e18, e26, e28⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases c3 : i = 3
      · subst c3; simpa [s0, BITS9_MASK] using e3
      · by_cases c5 : i = 5
        · subst c5; simpa [s0, BITS9_MASK] using e5
        · by_cases c7 : i = 7
          · subst c7; simpa [s0, BITS9_MASK] using e7
          · by_cases c9 : i = 9
            · subst c9; simpa [s0, BITS9_MASK] using e9
            · by_cases c11 : i = 11
              · subst c11; simpa [s0, BITS9_MASK] using e11
              · by_cases c14 : i = 14
                · subst c14; simpa [s0, BITS9_MASK] using e14
                · by_cases c18 : i = 18
                  · subst c18; simpa [s0, BITS9_MASK] using e18
                  · by_cases c26 : i = 26
                    · subst c26; simpa [s0, BITS9_MASK] using e26
                    · by_cases c28 : i = 28
                      · subst c28; simpa [s0, BITS9_MASK] using e28
                      · have hzero : BITS9_MASK.getLsbD i = false := by
                          have hall : (List.range 32).all (fun j =>
                              (j == 3 || j == 5 || j == 7 || j == 9 || j == 11 ||
                               j == 14 || j == 18 || j == 26 || j == 28) ||
                              !(0x14044aa8#32 : BitVec 32).getLsbD j) = true := by decide
                          rw [List.all_eq_true] at hall
                          have hm := hall i (List.mem_range.mpr hi)
                          unfold BITS9_MASK
                          simpa [c3, c5, c7, c9, c11, c14, c18, c26, c28] using hm
                        simp [hzero]
  rw [hfips, hz12, hz14, hz21]
  unfold b9RrefHolds computeB9Targets
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hpair : ∀ (a b z j : Bool), ((a ^^ z ^^ b) = j) ↔ ((a ^^ b) = (j ^^ z)) := by
    intro a b z j; cases a <;> cases b <;> cases z <;> cases j <;> decide
  have hpair1 : ∀ (a b z j : Bool), ((z ^^ a ^^ b) = j) ↔ ((a ^^ b) = (j ^^ z)) := by
    intro a b z j; cases a <;> cases b <;> cases z <;> cases j <;> decide
  have hchainA : ∀ (w4 w6 w10 w25 z14 z21 j3 j7 j18 : Bool),
      (((w10 ^^ z21 ^^ w6) = j3) ∧ ((z14 ^^ w25 ^^ w10) = j7) ∧ ((w25 ^^ w4 ^^ z21) = j18)) ↔
      (((w4 ^^ w6) = (j3 ^^ j7 ^^ j18 ^^ z14)) ∧ ((w6 ^^ w10) = (j3 ^^ z21)) ∧ ((w10 ^^ w25) = (j7 ^^ z14))) := by
    intro w4 w6 w10 w25 z14 z21 j3 j7 j18
    constructor
    · rintro ⟨h3, h7, h18⟩
      refine ⟨?_, ?_, ?_⟩
      · have hsum : (w4 ^^ w6) =
            ((w10 ^^ z21 ^^ w6) ^^ (z14 ^^ w25 ^^ w10) ^^ (w25 ^^ w4 ^^ z21) ^^ z14) := by
          cases w4 <;> cases w6 <;> cases w10 <;> cases w25 <;> cases z14 <;> cases z21 <;> rfl
        rw [hsum, h3, h7, h18]
      · rw [← h3]; cases w6 <;> cases w10 <;> cases z21 <;> rfl
      · rw [← h7]; cases w10 <;> cases w25 <;> cases z14 <;> rfl
    · rintro ⟨ht0, ht1, ht2⟩
      refine ⟨?_, ?_, ?_⟩
      · have : (w10 ^^ z21 ^^ w6) = ((w6 ^^ w10) ^^ z21) := by
          cases w6 <;> cases w10 <;> cases z21 <;> rfl
        rw [this, ht1]; cases j3 <;> cases z21 <;> rfl
      · have : (z14 ^^ w25 ^^ w10) = ((w10 ^^ w25) ^^ z14) := by
          cases w10 <;> cases w25 <;> cases z14 <;> rfl
        rw [this, ht2]; cases j7 <;> cases z14 <;> rfl
      · have hsum : (w25 ^^ w4 ^^ z21) =
            ((w4 ^^ w6) ^^ (w6 ^^ w10) ^^ (w10 ^^ w25) ^^ z21) := by
          cases w4 <;> cases w6 <;> cases w10 <;> cases w25 <;> cases z21 <;> rfl
        rw [hsum, ht0, ht1, ht2]
        cases j3 <;> cases j7 <;> cases j18 <;> cases z14 <;> cases z21 <;> rfl
  have hchainB : ∀ (w1 w18 w29 z12 z14 j11 j26 : Bool),
      (((w18 ^^ w29 ^^ z14) = j11) ∧ ((w1 ^^ z12 ^^ w29) = j26)) ↔
      (((w1 ^^ w18) = (j11 ^^ j26 ^^ z12 ^^ z14)) ∧ ((w18 ^^ w29) = (j11 ^^ z14))) := by
    intro w1 w18 w29 z12 z14 j11 j26
    constructor
    · rintro ⟨h11, h26⟩
      refine ⟨?_, ?_⟩
      · have hsum : (w1 ^^ w18) =
            ((w18 ^^ w29 ^^ z14) ^^ (w1 ^^ z12 ^^ w29) ^^ z12 ^^ z14) := by
          cases w1 <;> cases w18 <;> cases w29 <;> cases z12 <;> cases z14 <;> rfl
        rw [hsum, h11, h26]
      · rw [← h11]; cases w18 <;> cases w29 <;> cases z14 <;> rfl
    · rintro ⟨ht3, ht4⟩
      refine ⟨?_, ?_⟩
      · rw [ht4]; cases j11 <;> cases z14 <;> rfl
      · have hsum : (w1 ^^ z12 ^^ w29) =
            ((w1 ^^ w18) ^^ (w18 ^^ w29) ^^ z12) := by
          cases w1 <;> cases w18 <;> cases w29 <;> cases z12 <;> rfl
        rw [hsum, ht3, ht4]
        cases j11 <;> cases j26 <;> cases z12 <;> cases z14 <;> rfl
  have hC := hpair1 (w12.getLsbD 0) (w12.getLsbD 17) (w12Zc.getLsbD 21) (s1W16L.getLsbD 14)
  have hD := hpair  (w12.getLsbD 3) (w12.getLsbD 31) (w12Zc.getLsbD 14) (s1W16L.getLsbD 28)
  have hE : ((w12Zc.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8) = s1W16L.getLsbD 5) ↔
            ((w12.getLsbD 8 ^^ w12.getLsbD 23) = (s1W16L.getLsbD 5 ^^ w12Zc.getLsbD 12)) := by
    have hr : (w12Zc.getLsbD 12 ^^ w12.getLsbD 23 ^^ w12.getLsbD 8) =
              (w12Zc.getLsbD 12 ^^ w12.getLsbD 8 ^^ w12.getLsbD 23) := by
      cases w12Zc.getLsbD 12 <;> cases w12.getLsbD 23 <;> cases w12.getLsbD 8 <;> rfl
    rw [hr]
    exact hpair1 _ _ _ _
  have hF := hpair (w12.getLsbD 16) (w12.getLsbD 27) (w12Zc.getLsbD 12) (s1W16L.getLsbD 9)
  have hF' : ((w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12Zc.getLsbD 12) = s1W16L.getLsbD 9) ↔
             ((w12.getLsbD 16 ^^ w12.getLsbD 27) = (s1W16L.getLsbD 9 ^^ w12Zc.getLsbD 12)) := by
    have hr : (w12.getLsbD 16 ^^ w12.getLsbD 27 ^^ w12Zc.getLsbD 12) =
              (w12.getLsbD 16 ^^ w12Zc.getLsbD 12 ^^ w12.getLsbD 27) := by
      cases w12.getLsbD 16 <;> cases w12.getLsbD 27 <;> cases w12Zc.getLsbD 12 <;> rfl
    rw [hr]; exact hF
  have hA := hchainA (w12.getLsbD 4) (w12.getLsbD 6) (w12.getLsbD 10) (w12.getLsbD 25)
                     (w12Zc.getLsbD 14) (w12Zc.getLsbD 21)
                     (s1W16L.getLsbD 3) (s1W16L.getLsbD 7) (s1W16L.getLsbD 18)
  have hB := hchainB (w12.getLsbD 1) (w12.getLsbD 18) (w12.getLsbD 29)
                     (w12Zc.getLsbD 12) (w12Zc.getLsbD 14)
                     (s1W16L.getLsbD 11) (s1W16L.getLsbD 26)
  constructor
  · rintro ⟨e3, e5, e7, e9, e11, e14, e18, e26, e28⟩
    have ⟨t0, t1, t2⟩ := hA.mp ⟨e3, e7, e18⟩
    have ⟨t3, t4⟩ := hB.mp ⟨e11, e26⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, hC.mp e14⟩, hD.mp e28⟩, hE.mp e5⟩, hF'.mp e9⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩
    have ⟨e3, e7, e18⟩ := hA.mpr ⟨t0, t1, t2⟩
    have ⟨e11, e26⟩ := hB.mpr ⟨t3, t4⟩
    exact ⟨e3, hE.mpr t7, e7, hF'.mpr t8, e11, hC.mpr t5, e18, e26, hD.mpr t6⟩

-- Exact 6-bit parallel `BITS9` state machine (`b9_step` & `b9_rev_step`)
def b9M0 (k : Fin 6) : BitVec 64 :=
  match k.val with
  | 0 => 0x5555555555555555#64
  | 1 => 0x3333333333333333#64
  | 2 => 0x0f0f0f0f0f0f0f0f#64
  | 3 => 0x00ff00ff00ff00ff#64
  | 4 => 0x0000ffff0000ffff#64
  | _ => 0x00000000ffffffff#64

def b9Open (m : BitVec 64) (k : Fin 6) (w : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if w then m <<< s else m

def b9Upd (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  let ok := if (w ^^ tEq) then (m >>> s) &&& b9M0 k else m &&& b9M0 k
  if w then ok <<< s else ok

def b9Close (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if (w ^^ tEq) then (m >>> s) &&& b9M0 k else m &&& b9M0 k

def b9Step (m : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets) : BitVec 64 :=
  match b with
  | 0  => b9Open  m 2 w
  | 1  => b9Open  m 1 w
  | 3  => b9Open  m 3 w
  | 4  => b9Open  m 0 w
  | 6  => b9Upd   m 0 w T.t0
  | 8  => b9Open  m 4 w
  | 10 => b9Upd   m 0 w T.t1
  | 16 => b9Open  m 5 w
  | 17 => b9Close m 2 w T.t5
  | 18 => b9Upd   m 1 w T.t3
  | 23 => b9Close m 4 w T.t7
  | 25 => b9Close m 0 w T.t2
  | 27 => b9Close m 5 w T.t8
  | 29 => b9Close m 1 w T.t4
  | 31 => b9Close m 3 w T.t6
  | _  => m

def b9RevOpen (m : BitVec 64) (k : Fin 6) (w : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if w then (m >>> s) &&& b9M0 k else m &&& b9M0 k

def b9RevUpd (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  let ok := if w then (m >>> s) &&& b9M0 k else m &&& b9M0 k
  if (w ^^ tEq) then ok <<< s else ok

def b9RevClose (m : BitVec 64) (k : Fin 6) (w tEq : Bool) : BitVec 64 :=
  let s := 1 <<< k.val
  if (w ^^ tEq) then m <<< s else m

def b9RevStep (m : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets) : BitVec 64 :=
  match b with
  | 0  => b9RevOpen  m 2 w
  | 1  => b9RevOpen  m 1 w
  | 3  => b9RevOpen  m 3 w
  | 4  => b9RevOpen  m 0 w
  | 6  => b9RevUpd   m 0 w T.t0
  | 8  => b9RevOpen  m 4 w
  | 10 => b9RevUpd   m 0 w T.t1
  | 16 => b9RevOpen  m 5 w
  | 17 => b9RevClose m 2 w T.t5
  | 18 => b9RevUpd   m 1 w T.t3
  | 23 => b9RevClose m 4 w T.t7
  | 25 => b9RevClose m 0 w T.t2
  | 27 => b9RevClose m 5 w T.t8
  | 29 => b9RevClose m 1 w T.t4
  | 31 => b9RevClose m 3 w T.t6
  | _  => m

def b9RunAux (w12 : BitVec 32) (T : B9Targets) (b : Nat) (m : BitVec 64) : BitVec 64 :=
  match b with
  | 0 => m
  | n + 1 => b9Step (b9RunAux w12 T n m) n (w12.getLsbD n) T

def b9Run (w12 : BitVec 32) (T : B9Targets) : BitVec 64 :=
  b9RunAux w12 T 32 1#64

private def slotMask (p a0 a1 a2 a3 a4 a5 : Bool) : BitVec 64 :=
  if p then 1#64 <<< (a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat)
  else 0#64

private def slotIdx (a0 a1 a2 a3 a4 a5 : Bool) : Nat :=
  a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat

private theorem slotIdx_lt (a0 a1 a2 a3 a4 a5 : Bool) :
    slotIdx a0 a1 a2 a3 a4 a5 < 64 := by
  unfold slotIdx
  have h0 : a0.toNat ≤ 1 := by cases a0 <;> decide
  have h1 : a1.toNat ≤ 1 := by cases a1 <;> decide
  have h2 : a2.toNat ≤ 1 := by cases a2 <;> decide
  have h3 : a3.toNat ≤ 1 := by cases a3 <;> decide
  have h4 : a4.toNat ≤ 1 := by cases a4 <;> decide
  have h5 : a5.toNat ≤ 1 := by cases a5 <;> decide
  omega

private theorem slotIdx_testBit (a0 a1 a2 a3 a4 a5 : Bool) (k : Fin 6) :
    (slotIdx a0 a1 a2 a3 a4 a5).testBit k.val =
      (match k.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5) := by
  unfold slotIdx
  have h0 : a0.toNat < 2 := by cases a0 <;> decide
  have h1 : a1.toNat < 2 := by cases a1 <;> decide
  have h2 : a2.toNat < 2 := by cases a2 <;> decide
  have h3 : a3.toNat < 2 := by cases a3 <;> decide
  have h4 : a4.toNat < 2 := by cases a4 <;> decide
  have h5 : a5.toNat < 2 := by cases a5 <;> decide
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.testBit_eq_decide_div_mod_eq]
  · cases a0 <;> simp <;> omega
  · cases a1 <;> simp <;> omega
  · cases a2 <;> simp <;> omega
  · cases a3 <;> simp <;> omega
  · cases a4 <;> simp <;> omega
  · cases a5 <;> simp <;> omega

private theorem add_pow2_lt64 (k : Fin 6) (i : Nat) (hi : i < 64) (ht : i.testBit k.val = false) :
    1 <<< k.val + i < 64 := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht
  have hm : (i / 2 ^ k.val) % 2 = 0 := by
    have : (i / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [decide_eq_false_iff_not] at ht
    omega
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.pow_succ, Nat.pow_zero] at hm ⊢; omega)

private theorem add_pow2_testBit_true (k : Fin 6) (i : Nat) (ht : i.testBit k.val = false) :
    (1 <<< k.val + i).testBit k.val = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht ⊢
  have hm : (i / 2 ^ k.val) % 2 = 0 := by
    have : (i / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [decide_eq_false_iff_not] at ht
    omega
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, show 1 <<< 0 = 1 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 1 = 2 by decide, show 1 <<< 1 = 2 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 2 = 4 by decide, show 1 <<< 2 = 4 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 3 = 8 by decide, show 1 <<< 3 = 8 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 4 = 16 by decide, show 1 <<< 4 = 16 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 5 = 32 by decide, show 1 <<< 5 = 32 by decide] at hm ⊢; simp; omega

private theorem sub_pow2_testBit_false (k : Fin 6) (i : Nat) (ht : i.testBit k.val = true) :
    (i - 1 <<< k.val).testBit k.val = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht ⊢
  have hm : (i / 2 ^ k.val) % 2 = 1 := by simpa using ht
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, show 1 <<< 0 = 1 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 1 = 2 by decide, show 1 <<< 1 = 2 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 2 = 4 by decide, show 1 <<< 2 = 4 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 3 = 8 by decide, show 1 <<< 3 = 8 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 4 = 16 by decide, show 1 <<< 4 = 16 by decide] at hm ⊢; simp; omega
  · simp only [show 2 ^ 5 = 32 by decide, show 1 <<< 5 = 32 by decide] at hm ⊢; simp; omega

private theorem testBit_rep_mul (w a : Nat) (ha : a < 2 ^ w) (i : Nat) (hi : i < 2 * w) :
    (a * (2 ^ w + 1)).testBit i = a.testBit (i % w) := by
  have hpow : 0 < 2 ^ w := Nat.pow_pos (by omega)
  have hsum : a * (2 ^ w + 1) = a + a * 2 ^ w := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hsum]
  by_cases hlt : i < w
  · rw [Nat.mod_eq_of_lt hlt]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ i + (a * 2 ^ (w - i)) := by
      rw [hsplit, show a * (2 ^ i * 2 ^ (w - i)) = (a * 2 ^ (w - i)) * 2 ^ i by
            rw [Nat.mul_left_comm, Nat.mul_comm]]
      exact Nat.add_mul_div_right a (a * 2 ^ (w - i)) (Nat.pow_pos (by omega))
    have heven : 2 ∣ 2 ^ (w - i) := by
      have : w - i = (w - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (w - i - 1), by omega⟩
    obtain ⟨q, hq⟩ := heven
    rw [hdiv, hq, show a * (2 * q) = 2 * (a * q) by rw [Nat.mul_left_comm], Nat.add_mul_mod_self_left]
  · have hge : w ≤ i := by omega
    have hmod : i % w = i - w := by
      have : i = (i - w) + w := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ (i - w) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right a a hpow, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem testBit_pow_pred (w i : Nat) (hi : i < w) :
    (2 ^ w - 1).testBit i = true := by
  have hp : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hsp : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
  have hge2 : 2 ≤ 2 ^ (w - i) := by
    have : 1 ≤ w - i := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) this
    simpa using this
  have heven : 2 ∣ 2 ^ (w - i) := by
    have : w - i = (w - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (w - i - 1), by omega⟩
  obtain ⟨q, hq⟩ := heven
  have hqpos : 1 ≤ q := by omega
  have hval : 2 ^ w - 1 = (2 ^ i - 1) + (2 * q - 1) * 2 ^ i := by
    have : 2 ^ w = 2 ^ i + (2 * q - 1) * 2 ^ i := by
      rw [hsp, hq, Nat.mul_comm (2 ^ i), show 2 * q * 2 ^ i = (1 + (2 * q - 1)) * 2 ^ i by congr 1; omega,
          Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hval,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i),
      Nat.zero_add]
  have : (2 * q - 1) % 2 = 1 := by omega
  simp [this]

private theorem b9M0_getLsbD (k : Fin 6) (i : Nat) (hi : i < 64) :
    (b9M0 k).getLsbD i = !(i.testBit k.val) := by
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · change (0x5555555555555555 : Nat).testBit i = !(i.testBit 0)
    rw [show (0x5555555555555555 : Nat) = 0x55555555 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x55555555 : Nat) = 0x5555 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x5555 : Nat) = 0x55 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x55 : Nat) = 0x5 * (2 ^ 4 + 1) by decide,
        testBit_rep_mul 4 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x5 : Nat) = 1 * (2 ^ 2 + 1) by decide,
        testBit_rep_mul 2 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),
               Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
               Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt2 : i % 2 < 2 := Nat.mod_lt _ (by omega)
    have h01 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases h01 with h0 | h0 <;> simp [h0]
  · change (0x3333333333333333 : Nat).testBit i = !(i.testBit 1)
    rw [show (0x3333333333333333 : Nat) = 0x33333333 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x33333333 : Nat) = 0x3333 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x3333 : Nat) = 0x33 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x33 : Nat) = 3 * (2 ^ 4 + 1) by decide,
        testBit_rep_mul 4 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
               Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hm4 with h | h | h | h
    · have ht1 : i.testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 0 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 0 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 1 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
    · have ht1 : i.testBit 1 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 1 : Nat) = 2 by rfl]
        have : (i / 2) % 2 = 1 := by omega
        rw [this]; rfl
      rw [h, ht1]; decide
  · change (0x0f0f0f0f0f0f0f0f : Nat).testBit i = !(i.testBit 2)
    rw [show (0x0f0f0f0f0f0f0f0f : Nat) = 0x0f0f0f0f * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x0f0f0f0f : Nat) = 0x0f0f * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega)),
        show (0x0f0f : Nat) = 15 * (2 ^ 8 + 1) by decide,
        testBit_rep_mul 8 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
               Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    by_cases h4 : i % 8 < 4
    · rw [testBit_pow_pred 4 (i % 8) h4, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 4) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (15 : Nat).testBit (i % 8) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 4 ≤ i % 8 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 4) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x00ff00ff00ff00ff : Nat).testBit i = !(i.testBit 3)
    rw [show (0x00ff00ff00ff00ff : Nat) = 0x00ff00ff * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi,
        show (0x00ff00ff : Nat) = 255 * (2 ^ 16 + 1) by decide,
        testBit_rep_mul 16 _ (by decide) _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)]
    by_cases h8 : i % 16 < 8
    · rw [testBit_pow_pred 8 (i % 16) h8, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 8) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (255 : Nat).testBit (i % 16) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ i % 16 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 8) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x0000ffff0000ffff : Nat).testBit i = !(i.testBit 4)
    rw [show (0x0000ffff0000ffff : Nat) = 65535 * (2 ^ 32 + 1) by decide,
        testBit_rep_mul 32 _ (by decide) i hi]
    by_cases h16 : i % 32 < 16
    · rw [testBit_pow_pred 16 (i % 32) h16, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 16) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (65535 : Nat).testBit (i % 32) = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ i % 32 by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 16) % 2 = 1 := by omega
      rw [this]; decide
  · change (0x00000000ffffffff : Nat).testBit i = !(i.testBit 5)
    by_cases h32 : i < 32
    · rw [testBit_pow_pred 32 i h32, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 32) % 2 = 0 := by omega
      rw [this]; decide
    · have ht : (4294967295 : Nat).testBit i = false := by
        apply Nat.testBit_lt_two_pow; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 32 ≤ i by omega); omega
      rw [ht, Nat.testBit_eq_decide_div_mod_eq]
      have : (i / 32) % 2 = 1 := by omega
      rw [this]; decide

private theorem b9Open_slot2 (p a0 a1 a3 a4 a5 w : Bool) :
    b9Open (slotMask p a0 a1 false a3 a4 a5) 2 w = slotMask p a0 a1 w a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot1 (p a0 a2 a3 a4 a5 w : Bool) :
    b9Open (slotMask p a0 false a2 a3 a4 a5) 1 w = slotMask p a0 w a2 a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot3 (p a0 a1 a2 a4 a5 w : Bool) :
    b9Open (slotMask p a0 a1 a2 false a4 a5) 3 w = slotMask p a0 a1 a2 w a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; change _ + (1 <<< 3) = _; rw [show 1 <<< 3 = 8 by decide]; omega)

private theorem b9Open_slot0 (p a1 a2 a3 a4 a5 w : Bool) :
    b9Open (slotMask p false a1 a2 a3 a4 a5) 0 w = slotMask p w a1 a2 a3 a4 a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Open_slot4 (p a0 a1 a2 a3 a5 w : Bool) :
    b9Open (slotMask p a0 a1 a2 a3 false a5) 4 w = slotMask p a0 a1 a2 a3 w a5 := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; change _ + (1 <<< 4) = _; rw [show 1 <<< 4 = 16 by decide]; omega)

private theorem b9Open_slot5 (p a0 a1 a2 a3 a4 w : Bool) :
    b9Open (slotMask p a0 a1 a2 a3 a4 false) 5 w = slotMask p a0 a1 a2 a3 a4 w := by
  cases p <;> cases w <;> simp [b9Open, slotMask, ← BitVec.shiftLeft_add] <;>
    (congr 1; try omega)

private theorem b9Close_bit (p : Bool) (idx : Nat) (hidx : idx < 64) (k : Fin 6)
    (w tEq : Bool) :
    let ak := idx.testBit k.val
    let base := idx - ak.toNat * (1 <<< k.val)
    b9Close (if p then 1#64 <<< idx else 0#64) k w tEq =
      if (p && (ak == (w ^^ tEq))) then 1#64 <<< base else 0#64 := by
  intro ak base
  cases p with
  | false => unfold b9Close; cases (w ^^ tEq) <;> simp
  | true =>
    have hidx_eq : idx = base + ak.toNat * (1 <<< k.val) := by
      cases hak : ak with
      | false => simp [base, hak]
      | true =>
        have hle : 1 <<< k.val ≤ idx := by
          have ht := hak
          rw [show ak = idx.testBit k.val from rfl, Nat.testBit_eq_decide_div_mod_eq] at ht
          have hm : (idx / 2 ^ k.val) % 2 = 1 := by simpa using ht
          rcases k with ⟨kv, hk⟩
          have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [Nat.pow_succ, Nat.pow_zero] at hm ⊢; omega)
        simp only [base, hak, Bool.toNat_true, Nat.one_mul]; omega
    have hbase_lt : base < 64 := by omega
    have htb_base : base.testBit k.val = false := by
      cases hak : ak with
      | false => simp [base, hak, ak]
      | true =>
        simp only [base, hak, Bool.toNat_true, Nat.one_mul]
        exact sub_pow2_testBit_false k idx hak
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [b9Close, ite_true, Bool.true_and]
    cases hwt : (w ^^ tEq) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_and, b9M0_getLsbD k i hi,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      cases hak : ak with
      | false =>
        simp only [beq_self_eq_true, ite_true,
                   BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        have heq : idx = base := by simp [base, hak]
        rw [heq]
        by_cases hib : i = base
        · subst hib; simp [hi, htb_base]
        · have hne : ¬(i < base) → i - base ≠ 0 := by omega
          by_cases hlt : i < base
          · simp [hi, hlt]
          · simp [hi, hlt, hne hlt]
      | true =>
        simp only [beq_iff_eq, Bool.true_eq_false, ite_false, BitVec.getLsbD_zero]
        by_cases hii : i = idx
        · subst hii
          have : i.testBit k.val = true := hak
          simp [this]
        · have hne : ¬(i < idx) → i - idx ≠ 0 := by omega
          by_cases hlt : i < idx
          · simp [hi, hlt]
          · simp [hi, hlt, hne hlt]
    | true =>
      simp only [ite_true, BitVec.getLsbD_and, b9M0_getLsbD k i hi,
                 BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      cases hak : ak with
      | true =>
        simp only [beq_self_eq_true, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        have heq : idx = base + (1 <<< k.val) := by
          simp only [hak, Bool.toNat_true, Nat.one_mul] at hidx_eq; exact hidx_eq
        by_cases hib : i = base
        · subst hib
          have heq1 : 1 <<< k.val + base = idx := by omega
          simp [hi, heq1, htb_base, hidx]
        · by_cases hlt1 : 1 <<< k.val + i < 64
          · by_cases hltb : i < base
            · have : 1 <<< k.val + i < idx := by omega
              simp [hi, hlt1, hltb, this]
            · have hsub1 : i - base ≠ 0 := by omega
              have hsub2 : 1 <<< k.val + i - idx ≠ 0 := by omega
              have hnotlt : ¬(1 <<< k.val + i < idx) := by omega
              simp [hi, hlt1, hltb, hnotlt, hsub1, hsub2]
          · have hltb : ¬(i < base) := by omega
            have hsub1 : i - base ≠ 0 := by omega
            simp [hi, hlt1, hltb, hsub1]
      | false =>
        simp only [beq_iff_eq, Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
        cases hti : i.testBit k.val with
        | true => simp
        | false =>
          have hadd_tb := add_pow2_testBit_true k i hti
          have hne : 1 <<< k.val + i ≠ idx := by
            intro heq
            have ht_idx : idx.testBit k.val = false := hak
            rw [← heq, hadd_tb] at ht_idx
            contradiction
          by_cases hlt1 : 1 <<< k.val + i < idx
          · simp [hlt1]
          · have hsub : 1 <<< k.val + i - idx ≠ 0 := by omega
            simp [hlt1, hsub]

private theorem b9Close_slot (p a0 a1 a2 a3 a4 a5 w tEq : Bool) (k : Fin 6) :
    match k.val with
    | 0 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 0 w tEq = slotMask (p && (a0 == (w ^^ tEq))) false a1 a2 a3 a4 a5
    | 1 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 1 w tEq = slotMask (p && (a1 == (w ^^ tEq))) a0 false a2 a3 a4 a5
    | 2 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 2 w tEq = slotMask (p && (a2 == (w ^^ tEq))) a0 a1 false a3 a4 a5
    | 3 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 3 w tEq = slotMask (p && (a3 == (w ^^ tEq))) a0 a1 a2 false a4 a5
    | 4 => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 4 w tEq = slotMask (p && (a4 == (w ^^ tEq))) a0 a1 a2 a3 false a5
    | _ => b9Close (slotMask p a0 a1 a2 a3 a4 a5) 5 w tEq = slotMask (p && (a5 == (w ^^ tEq))) a0 a1 a2 a3 a4 false := by
  have h := b9Close_bit p (slotIdx a0 a1 a2 a3 a4 a5) (slotIdx_lt a0 a1 a2 a3 a4 a5) k w tEq
  have htb := slotIdx_testBit a0 a1 a2 a3 a4 a5 k
  dsimp only at h
  rw [htb] at h
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨0, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a0 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨1, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a1 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨2, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a2 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨3, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a3 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨4, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a4 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)
  · change b9Close (slotMask p a0 a1 a2 a3 a4 a5) ⟨5, hk⟩ w tEq = _
    unfold slotMask; rw [show a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat + 16 * a4.toNat + 32 * a5.toNat = slotIdx a0 a1 a2 a3 a4 a5 from rfl, h]
    cases a5 <;> simp [slotIdx, Bool.toNat] <;> (try congr 1; try congr 1; try omega)

private theorem b9Close_slot0 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 0 w tEq = slotMask (p && (a0 == (w ^^ tEq))) false a1 a2 a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 0
private theorem b9Close_slot1 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 1 w tEq = slotMask (p && (a1 == (w ^^ tEq))) a0 false a2 a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 1
private theorem b9Close_slot2 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 2 w tEq = slotMask (p && (a2 == (w ^^ tEq))) a0 a1 false a3 a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 2
private theorem b9Close_slot3 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 3 w tEq = slotMask (p && (a3 == (w ^^ tEq))) a0 a1 a2 false a4 a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 3
private theorem b9Close_slot4 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 4 w tEq = slotMask (p && (a4 == (w ^^ tEq))) a0 a1 a2 a3 false a5 :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 4
private theorem b9Close_slot5 (p a0 a1 a2 a3 a4 a5 w tEq : Bool) :
    b9Close (slotMask p a0 a1 a2 a3 a4 a5) 5 w tEq = slotMask (p && (a5 == (w ^^ tEq))) a0 a1 a2 a3 a4 false :=
  b9Close_slot p a0 a1 a2 a3 a4 a5 w tEq 5

private theorem b9Upd_eq_open_close (m : BitVec 64) (k : Fin 6) (w tEq : Bool) :
    b9Upd m k w tEq = b9Open (b9Close m k w tEq) k w := rfl

/-- **A7: Exact 6-Bit (`uint64_t`) `b9Run` State-Machine Equivalence:**
    Running the 32-step `b9Step` bit-parallel mask from `1#64` on `W12L` yields
    `1#64` if all 9 `BITS9` RREF equations hold, and `0#64` otherwise — hence
    `b9Run w12 T ≠ 0#64` is **100% logically equivalent** to the FIPS `BITS9`
    constraint. -/
theorem bits9_b9_run_iff (w12 s1W16L w12Zc : BitVec 32)
    (hz12 : w12.getLsbD 12 = w12Zc.getLsbD 12)
    (hz14 : w12.getLsbD 14 = w12Zc.getLsbD 14)
    (hz21 : w12.getLsbD 21 = w12Zc.getLsbD 21) :
    let T := computeB9Targets s1W16L w12Zc
    b9Run w12 T = (if b9RrefHolds w12 T then 1#64 else 0#64) ∧
    (b9Run w12 T ≠ 0#64 ↔ (s0 w12 &&& BITS9_MASK = s1W16L &&& BITS9_MASK)) := by
  intro T
  have hrun : b9Run w12 T = (if b9RrefHolds w12 T then 1#64 else 0#64) := by
    have hinit : (1#64 : BitVec 64) = slotMask true false false false false false false := rfl
    unfold b9Run
    simp only [b9RunAux, b9Step, hinit]
    rw [b9Open_slot2, b9Open_slot1, b9Open_slot3, b9Open_slot0]
    rw [show b9Upd (slotMask true (w12.getLsbD 4) (w12.getLsbD 1) (w12.getLsbD 0) (w12.getLsbD 3) false false) 0 (w12.getLsbD 6) T.t0 =
          b9Open (b9Close (slotMask true (w12.getLsbD 4) (w12.getLsbD 1) (w12.getLsbD 0) (w12.getLsbD 3) false false) 0 (w12.getLsbD 6) T.t0) 0 (w12.getLsbD 6) from rfl]
    rw [b9Close_slot0, b9Open_slot0, b9Open_slot4]
    rw [show ∀ q, b9Upd q 0 (w12.getLsbD 10) T.t1 = b9Open (b9Close q 0 (w12.getLsbD 10) T.t1) 0 (w12.getLsbD 10) from fun _ => rfl]
    rw [b9Close_slot0, b9Open_slot0, b9Open_slot5, b9Close_slot2]
    rw [show ∀ q, b9Upd q 1 (w12.getLsbD 18) T.t3 = b9Open (b9Close q 1 (w12.getLsbD 18) T.t3) 1 (w12.getLsbD 18) from fun _ => rfl]
    rw [b9Close_slot1, b9Open_slot1]
    rw [b9Close_slot4, b9Close_slot0, b9Close_slot5, b9Close_slot1, b9Close_slot3]
    unfold slotMask b9RrefHolds
    simp only [Bool.true_and, Bool.and_assoc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
               BitVec.shiftLeft_zero, ite_true]
    have hbeq : ∀ x y t : Bool, (x == (y ^^ t)) = ((x ^^ y) == t) := by
      intro x y t; cases x <;> cases y <;> cases t <;> rfl
    have hcond :
        ((w12.getLsbD 4 == (w12.getLsbD 6 ^^ T.t0)) &&
         ((w12.getLsbD 6 == (w12.getLsbD 10 ^^ T.t1)) &&
          ((w12.getLsbD 0 == (w12.getLsbD 17 ^^ T.t5)) &&
           ((w12.getLsbD 1 == (w12.getLsbD 18 ^^ T.t3)) &&
            ((w12.getLsbD 8 == (w12.getLsbD 23 ^^ T.t7)) &&
             ((w12.getLsbD 10 == (w12.getLsbD 25 ^^ T.t2)) &&
              ((w12.getLsbD 16 == (w12.getLsbD 27 ^^ T.t8)) &&
               ((w12.getLsbD 18 == (w12.getLsbD 29 ^^ T.t4)) &&
                (w12.getLsbD 3 == (w12.getLsbD 31 ^^ T.t6)))))))))) =
        (((w12.getLsbD 4 ^^ w12.getLsbD 6) == T.t0) &&
         (((w12.getLsbD 6 ^^ w12.getLsbD 10) == T.t1) &&
          (((w12.getLsbD 10 ^^ w12.getLsbD 25) == T.t2) &&
           (((w12.getLsbD 1 ^^ w12.getLsbD 18) == T.t3) &&
            (((w12.getLsbD 18 ^^ w12.getLsbD 29) == T.t4) &&
             (((w12.getLsbD 0 ^^ w12.getLsbD 17) == T.t5) &&
              (((w12.getLsbD 3 ^^ w12.getLsbD 31) == T.t6) &&
               (((w12.getLsbD 8 ^^ w12.getLsbD 23) == T.t7) &&
                ((w12.getLsbD 16 ^^ w12.getLsbD 27) == T.t8))))))))) := by
      simp only [hbeq]; ac_rfl
    rw [hcond]
  refine ⟨hrun, ?_⟩
  rw [hrun, bits9_rref_equiv w12 s1W16L w12Zc hz12 hz14 hz21]
  cases b9RrefHolds w12 T <;> decide

private theorem b9_nonzero_and_iff {m r : BitVec 64} :
    (m &&& r ≠ 0#64) ↔ ∃ i : Nat, i < 64 ∧ m.getLsbD i = true ∧ r.getLsbD i = true := by
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hall
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : m.getLsbD i <;> cases hr : r.getLsbD i <;> simp
    exact absurd ⟨i, hi, hm, hr⟩ hall
  · rintro ⟨i, hi, hm, hr⟩ hzero
    have := congrArg (fun v : BitVec 64 => v.getLsbD i) hzero
    simp [hm, hr] at this

/-- **A8: Exact Adjointness of `b9RevOpen`, `b9RevUpd`, and `b9RevClose`:**
    Under the live-mask invariant (every open slot `k` starts with `m &&& b9M0 k = m`,
    and every closed slot `k` ends with `r &&& b9M0 k = r`, both maintained
    throughout the forward and reverse passes), `b9RevStep` is the exact
    Boolean inner-product adjoint of `b9Step`. -/
theorem b9_rev_step_adjoint (m r : BitVec 64) (b : Nat) (w : Bool) (T : B9Targets)
    (hmOpen : match b with
      | 0 => m &&& b9M0 2 = m | 1 => m &&& b9M0 1 = m | 3 => m &&& b9M0 3 = m
      | 4 => m &&& b9M0 0 = m | 8 => m &&& b9M0 4 = m | 16 => m &&& b9M0 5 = m
      | _ => True)
    (hrClose : match b with
      | 17 => r &&& b9M0 2 = r | 23 => r &&& b9M0 4 = r | 25 => r &&& b9M0 0 = r
      | 27 => r &&& b9M0 5 = r | 29 => r &&& b9M0 1 = r | 31 => r &&& b9M0 3 = r
      | _ => True) :
    (b9Step m b w T &&& r ≠ 0#64) ↔ (m &&& b9RevStep r b w T ≠ 0#64) := by
  have open_adj : ∀ (m' r' : BitVec 64) (k : Fin 6), m' &&& b9M0 k = m' →
      (((b9Open m' k w) &&& r' ≠ 0#64) ↔ (m' &&& (b9RevOpen r' k w) ≠ 0#64)) := by
    intro m' r' k hm
    have htest_m : ∀ i, i < 64 → m'.getLsbD i = true → i.testBit k.val = false := by
      intro i hi hmi
      have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hm
      simp only [BitVec.getLsbD_and, b9M0_getLsbD k i hi, hmi, Bool.true_and] at h
      cases ht : i.testBit k.val with
      | false => rfl
      | true => rw [ht] at h; cases h
    have hadd_lt : ∀ i, i < 64 → i.testBit k.val = false → 1 <<< k.val + i < 64 :=
      fun i hi hti => add_pow2_lt64 k i hi hti
    rw [b9_nonzero_and_iff, b9_nonzero_and_iff]
    cases w with
    | false =>
      simp only [b9Open, b9RevOpen, Bool.false_eq_true, ite_false, BitVec.getLsbD_and,
                 Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, hmi, hri⟩
        exact ⟨i, hi, hmi, hri, by rw [b9M0_getLsbD k i hi, htest_m i hi hmi]; rfl⟩
      · rintro ⟨i, hi, hmi, hri, _⟩
        exact ⟨i, hi, hmi, hri⟩
    | true =>
      simp only [b9Open, b9RevOpen, ite_true, BitVec.getLsbD_and,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Bool.and_eq_true]
      constructor
      · rintro ⟨j, hj, hmj, hrj⟩
        have hle : 1 <<< k.val ≤ j := by
          apply Classical.byContradiction; intro hlt
          simp [show j < 1 <<< k.val by omega] at hmj
        have hnotlt : ¬ (j < 1 <<< k.val) := by omega
        have hmj' : m'.getLsbD (j - 1 <<< k.val) = true := by
          simpa [hj, hnotlt] using hmj
        have hsub_lt : j - 1 <<< k.val < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hadd_eq : 1 <<< k.val + (j - 1 <<< k.val) = j := by omega
        refine ⟨j - 1 <<< k.val, hsub_lt, hmj', ?_, ?_⟩
        · simp [hj, hadd_eq, hrj]
        · rw [b9M0_getLsbD k _ hsub_lt, htest_m _ hsub_lt hmj']; rfl
      · rintro ⟨i, hi, hmi, hri, hmk⟩
        rw [b9M0_getLsbD k i hi] at hmk
        have hti : i.testBit k.val = false := by cases ht : i.testBit k.val <;> simp_all
        have hj : 1 <<< k.val + i < 64 := hadd_lt i hi hti
        have hri' : r'.getLsbD (1 <<< k.val + i) = true := by
          simpa [hj] using hri
        have hnotlt : ¬ (1 <<< k.val + i < 1 <<< k.val) := by omega
        have hsub : 1 <<< k.val + i - 1 <<< k.val = i := by omega
        exact ⟨1 <<< k.val + i, hj, by simpa [hj, hnotlt, hsub] using hmi, hri'⟩
  have close_adj : ∀ (m' r' : BitVec 64) (k : Fin 6) (tEq : Bool), r' &&& b9M0 k = r' →
      (((b9Close m' k w tEq) &&& r' ≠ 0#64) ↔ (m' &&& (b9RevClose r' k w tEq) ≠ 0#64)) := by
    intro m' r' k tEq hr
    have htest_r : ∀ i, i < 64 → r'.getLsbD i = true → i.testBit k.val = false := by
      intro i hi hri
      have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hr
      simp only [BitVec.getLsbD_and, b9M0_getLsbD k i hi, hri, Bool.true_and] at h
      cases ht : i.testBit k.val with
      | false => rfl
      | true => rw [ht] at h; cases h
    have hadd_lt : ∀ i, i < 64 → i.testBit k.val = false → 1 <<< k.val + i < 64 :=
      fun i hi hti => add_pow2_lt64 k i hi hti
    rw [b9_nonzero_and_iff, b9_nonzero_and_iff]
    cases hwt : (w ^^ tEq) with
    | false =>
      simp only [b9Close, b9RevClose, hwt, Bool.false_eq_true, ite_false, BitVec.getLsbD_and,
                 Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, ⟨hmi, _⟩, hri⟩
        exact ⟨i, hi, hmi, hri⟩
      · rintro ⟨i, hi, hmi, hri⟩
        exact ⟨i, hi, ⟨hmi, by rw [b9M0_getLsbD k i hi, htest_r i hi hri]; rfl⟩, hri⟩
    | true =>
      simp only [b9Close, b9RevClose, hwt, ite_true, BitVec.getLsbD_and,
                 BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Bool.and_eq_true]
      constructor
      · rintro ⟨i, hi, ⟨hmi, hmk⟩, hri⟩
        rw [b9M0_getLsbD k i hi] at hmk
        have hti : i.testBit k.val = false := by cases ht : i.testBit k.val <;> simp_all
        have hj : 1 <<< k.val + i < 64 := hadd_lt i hi hti
        have hmi' : m'.getLsbD (1 <<< k.val + i) = true := by simpa [hj] using hmi
        have hnotlt : ¬ (1 <<< k.val + i < 1 <<< k.val) := by omega
        have hsub : 1 <<< k.val + i - 1 <<< k.val = i := by omega
        exact ⟨1 <<< k.val + i, hj, hmi', by simpa [hj, hnotlt, hsub] using hri⟩
      · rintro ⟨j, hj, hmj, hrj⟩
        have hle : 1 <<< k.val ≤ j := by
          apply Classical.byContradiction; intro hlt
          simp [show j < 1 <<< k.val by omega] at hrj
        have hnotlt : ¬ (j < 1 <<< k.val) := by omega
        have hrj' : r'.getLsbD (j - 1 <<< k.val) = true := by
          simpa [hj, hnotlt] using hrj
        have hsub_lt : j - 1 <<< k.val < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hadd_eq : 1 <<< k.val + (j - 1 <<< k.val) = j := by omega
        refine ⟨j - 1 <<< k.val, hsub_lt, ⟨?_, ?_⟩, hrj'⟩
        · simp [hj, hadd_eq, hmj]
        · rw [b9M0_getLsbD k _ hsub_lt, htest_r _ hsub_lt hrj']; rfl
  have upd_adj : ∀ (k : Fin 6) (tEq : Bool),
      ((b9Upd m k w tEq) &&& r ≠ 0#64) ↔ (m &&& (b9RevUpd r k w tEq) ≠ 0#64) := by
    intro k tEq
    have hclose_m : b9Close m k w tEq &&& b9M0 k = b9Close m k w tEq := by
      unfold b9Close
      cases (w ^^ tEq) <;> simp [BitVec.and_assoc, BitVec.and_self]
    have hopen_r : b9RevOpen r k w &&& b9M0 k = b9RevOpen r k w := by
      unfold b9RevOpen
      cases w <;> simp [BitVec.and_assoc, BitVec.and_self]
    exact (open_adj (b9Close m k w tEq) r k hclose_m).trans
          (close_adj m (b9RevOpen r k w) k tEq hopen_r)
  match b with
  | 0  => exact open_adj m r 2 hmOpen
  | 1  => exact open_adj m r 1 hmOpen
  | 3  => exact open_adj m r 3 hmOpen
  | 4  => exact open_adj m r 0 hmOpen
  | 6  => exact upd_adj 0 T.t0
  | 8  => exact open_adj m r 4 hmOpen
  | 10 => exact upd_adj 0 T.t1
  | 16 => exact open_adj m r 5 hmOpen
  | 17 => exact close_adj m r 2 T.t5 hrClose
  | 18 => exact upd_adj 1 T.t3
  | 23 => exact close_adj m r 4 T.t7 hrClose
  | 25 => exact close_adj m r 0 T.t2 hrClose
  | 27 => exact close_adj m r 5 T.t8 hrClose
  | 29 => exact close_adj m r 1 T.t4 hrClose
  | 31 => exact close_adj m r 3 T.t6 hrClose
  | 2 | 5 | 7 | 9 | 11 | 12 | 13 | 14 | 15 | 19 | 20 | 21 | 22 | 24 | 26 | 28 | 30 | _ + 32 =>
    exact Iff.rfl

/-- **A9: Exact `u = E8L[31]` Parameterization of `M9` (`S1(E8L)[6, 20, 25]`):**
    Sharing `u = E8L[31]` across the three `S1(E8L)` taps reduces `M9` to the
    three parity equations checked in `run_s5_m4_fwd` (letting `b = 0..16` be
    computed once for both `u ∈ {0, 1}`). -/
theorem m9_u31_param_equiv (e8 : BitVec 32) (r0 r1 r2 : Bool) :
    ((S1 e8).getLsbD 6 = r0 ∧ (S1 e8).getLsbD 20 = r1 ∧ (S1 e8).getLsbD 25 = r2) ↔
    (∃ u : Bool, e8.getLsbD 31 = u ∧
      (e8.getLsbD 12 ^^ e8.getLsbD 17) = (r0 ^^ u) ∧
      (e8.getLsbD 13 ^^ e8.getLsbD 26) = (r1 ^^ u) ∧
      (e8.getLsbD 4  ^^ e8.getLsbD 18) = (r2 ^^ u)) := by
  have h0 : ∀ a b u r : Bool, ((a ^^ b ^^ u) = r) ↔ ((a ^^ b) = (r ^^ u)) := by
    intro a b u r; cases a <;> cases b <;> cases u <;> cases r <;> decide
  have h1 : ∀ a u b r : Bool, ((a ^^ u ^^ b) = r) ↔ ((b ^^ a) = (r ^^ u)) := by
    intro a u b r; cases a <;> cases u <;> cases b <;> cases r <;> decide
  have h2 : ∀ u a b r : Bool, ((u ^^ a ^^ b) = r) ↔ ((a ^^ b) = (r ^^ u)) := by
    intro u a b r; cases u <;> cases a <;> cases b <;> cases r <;> decide
  simp only [S1, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight]
  constructor
  · rintro ⟨e0, e1, e2⟩
    exact ⟨e8.getLsbD 31, rfl, (h0 _ _ _ _).mp e0, (h1 _ _ _ _).mp e1, (h2 _ _ _ _).mp e2⟩
  · rintro ⟨u, hu, p0, p1, p2⟩
    subst hu
    exact ⟨(h0 _ _ _ _).mpr p0, (h1 _ _ _ _).mpr p1, (h2 _ _ _ _).mpr p2⟩

/-- **A10: Exact Zero-FN Soundness of Early `M9` Checks at `b = 18` and `b = 26`:**
    Eliminating `u = E8L[31]` yields the exact incremental `dfs_el8` checks at
    `b = 18` and `b = 26`; together with the `b = 31` check on bit 6, they are
    **100% logically equivalent** to the full 3-bit `M9` condition. -/
theorem m9_early_b18_b26_soundness (e8 : BitVec 32) (r0 r1 r2 : Bool) :
    ((S1 e8).getLsbD 6 = r0 ∧ (S1 e8).getLsbD 20 = r1 ∧ (S1 e8).getLsbD 25 = r2) ↔
    ((e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) = (r0 ^^ r2) ∧
     (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) = (r0 ^^ r1) ∧
     (e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 31) = r0) := by
  rw [m9_u31_param_equiv]
  have hp : ∀ x y u r : Bool, ((x ^^ y) = (r ^^ u)) ↔ ((x ^^ y ^^ u) = r) := by
    intro x y u r; cases x <;> cases y <;> cases u <;> cases r <;> decide
  have hx : ∀ (p q u rA rB : Bool), p = (rA ^^ u) → ((q = (rB ^^ u)) ↔ ((p ^^ q) = (rA ^^ rB))) := by
    intro p q u rA rB h; subst h; cases q <;> cases u <;> cases rA <;> cases rB <;> decide
  constructor
  · rintro ⟨u, hu, p0, p1, p2⟩
    subst hu
    refine ⟨?_, ?_, (hp _ _ _ _).mp p0⟩
    · have h := (hx _ _ _ _ _ p0).mp p2
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 4 ^^ e8.getLsbD 18)) =
                (e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) by
            cases e8.getLsbD 4 <;> cases e8.getLsbD 12 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 18 <;> rfl] at h
    · have h := (hx _ _ _ _ _ p0).mp p1
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 13 ^^ e8.getLsbD 26)) =
                (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) by
            cases e8.getLsbD 12 <;> cases e8.getLsbD 13 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 26 <;> rfl] at h
  · rintro ⟨c18, c26, c31⟩
    have p0 : (e8.getLsbD 12 ^^ e8.getLsbD 17) = (r0 ^^ e8.getLsbD 31) := (hp _ _ _ _).mpr c31
    refine ⟨e8.getLsbD 31, rfl, p0, ?_, ?_⟩
    · apply (hx _ _ _ _ _ p0).mpr
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 13 ^^ e8.getLsbD 26)) =
                (e8.getLsbD 12 ^^ e8.getLsbD 13 ^^ e8.getLsbD 17 ^^ e8.getLsbD 26) by
            cases e8.getLsbD 12 <;> cases e8.getLsbD 13 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 26 <;> rfl]
    · apply (hx _ _ _ _ _ p0).mpr
      rwa [show ((e8.getLsbD 12 ^^ e8.getLsbD 17) ^^ (e8.getLsbD 4 ^^ e8.getLsbD 18)) =
                (e8.getLsbD 4 ^^ e8.getLsbD 12 ^^ e8.getLsbD 17 ^^ e8.getLsbD 18) by
            cases e8.getLsbD 4 <;> cases e8.getLsbD 12 <;> cases e8.getLsbD 17 <;> cases e8.getLsbD 18 <;> rfl]

/-- **A11: End-to-End Stage-6 Zero-FN Pruner Soundness Theorem:**
    Every valid `(W12L, W16L, W17L, E8L)` solution satisfying the FIPS zero-carry
    Step-8 condition, `BITS9`, and `M9` passes every single pruning gate in
    `s8_14_closer_m9opt` (`w12_zc{12,14,21}`, `b9RrefHolds`, `b9Run ≠ 0#64`,
    and incremental `M9` at `b = 18, 26, 31`). -/
theorem m9_and_bits9_stage6_zero_fn_combined
    (w12L w16L w17L e8L : BitVec 32) (r0 r1 r2 : Bool)
    (hzc : w12L ^^^ (w12L + (-(s1 (w17L ^^^ H32) - s1 w17L))) = W12_ZC_MASK)
    (hb9 : s0 w12L &&& BITS9_MASK = s1 w16L &&& BITS9_MASK)
    (hm9 : (S1 e8L).getLsbD 6 = r0 ∧ (S1 e8L).getLsbD 20 = r1 ∧ (S1 e8L).getLsbD 25 = r2) :
    let w12Zc := (~~~(s1 w17L)) &&& W12_ZC_MASK
    let T := computeB9Targets (s1 w16L) w12Zc
    (w12L.getLsbD 12 = w12Zc.getLsbD 12 ∧
     w12L.getLsbD 14 = w12Zc.getLsbD 14 ∧
     w12L.getLsbD 21 = w12Zc.getLsbD 21) ∧
    b9RrefHolds w12L T = true ∧
    b9Run w12L T = 1#64 ∧
    (e8L.getLsbD 4 ^^ e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 18) = (r0 ^^ r2) ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 13 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 26) = (r0 ^^ r1) ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 31) = r0 := by
  intro w12Zc T
  have hm := (w12_zero_carry_necessity_iff w12L w17L).mp hzc
  have hz12 : w12L.getLsbD 12 = w12Zc.getLsbD 12 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 12) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hz14 : w12L.getLsbD 14 = w12Zc.getLsbD 14 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 14) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hz21 : w12L.getLsbD 21 = w12Zc.getLsbD 21 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 21) hm
    simpa [w12Zc, W12_ZC_MASK] using this
  have hrref : b9RrefHolds w12L T = true :=
    (bits9_rref_equiv w12L (s1 w16L) w12Zc hz12 hz14 hz21).mp hb9
  have hrun : b9Run w12L T = 1#64 := by
    have h := (bits9_b9_run_iff w12L (s1 w16L) w12Zc hz12 hz14 hz21).1
    change b9Run w12L T = (if b9RrefHolds w12L T then 1#64 else 0#64) at h
    rw [hrref] at h; exact h
  have hm9e := (m9_early_b18_b26_soundness e8L r0 r1 r2).mp hm9
  exact ⟨⟨hz12, hz14, hz21⟩, hrref, hrun, hm9e.1, hm9e.2.1, hm9e.2.2⟩

/-- **A12: Concrete Non-Vacuous Witness on Canonical `190324` (`win001`):**
    Verifies the exact `190324` words (`KC12`, `ch12L`, `E8L`, `W12L`, `W16L`,
    `W17L`, `s1_e8_req = 3`) satisfy every Part-A law, AND shows single-bit
    perturbations fail `b9Run` (`= 0#64`) and `M9` (`b = 18`). -/
theorem m9_bits9_witness_190324_nonvacuous :
    let kc12  := 0x381f1698#32
    let ch12L := 0xf2c7b304#32
    let e8L   := 0x3024f156#32
    let w12L  := 0x1532723e#32
    let w16L  := 0x51b403db#32
    let w17L  := 0x4034517d#32
    let dW12  := -(s1 (w17L ^^^ H32) - s1 w17L)
    let w12Zc := (~~~(s1 w17L)) &&& W12_ZC_MASK
    let T     := computeB9Targets (s1 w16L) w12Zc
    kc12 - ch12L - e8L = w12L ∧
    dW12 = 0xffdfb000#32 ∧
    w12Zc = 0x00205000#32 ∧
    w12L ^^^ (w12L + dW12) = W12_ZC_MASK ∧
    s0 w12L &&& BITS9_MASK = s1 w16L &&& BITS9_MASK ∧
    b9Run w12L T = 1#64 ∧
    ((S1 e8L).getLsbD 6 = true ∧ (S1 e8L).getLsbD 20 = true ∧ (S1 e8L).getLsbD 25 = false) ∧
    (e8L.getLsbD 4 ^^ e8L.getLsbD 12 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 18) = true ∧
    (e8L.getLsbD 12 ^^ e8L.getLsbD 13 ^^ e8L.getLsbD 17 ^^ e8L.getLsbD 26) = false ∧
    b9Run (w12L ^^^ 1#32) T = 0#64 ∧
    ((e8L ^^^ (1#32 <<< 18)).getLsbD 4 ^^ (e8L ^^^ (1#32 <<< 18)).getLsbD 12 ^^
     (e8L ^^^ (1#32 <<< 18)).getLsbD 17 ^^ (e8L ^^^ (1#32 <<< 18)).getLsbD 18) = false := by
  intro kc12 ch12L e8L w12L w16L w17L dW12 w12Zc T
  have hb9_pos : b9Run w12L T = 1#64 := by
    have h := (bits9_b9_run_iff w12L (s1 w16L) w12Zc (by decide) (by decide) (by decide)).1
    change b9Run w12L T = (if b9RrefHolds w12L T then 1#64 else 0#64) at h
    have hr : b9RrefHolds w12L T = true := by decide
    rw [hr] at h; exact h
  have hb9_neg : b9Run (w12L ^^^ 1#32) T = 0#64 := by
    have h := (bits9_b9_run_iff (w12L ^^^ 1#32) (s1 w16L) w12Zc (by decide) (by decide) (by decide)).1
    change b9Run (w12L ^^^ 1#32) T = (if b9RrefHolds (w12L ^^^ 1#32) T then 1#64 else 0#64) at h
    have hr : b9RrefHolds (w12L ^^^ 1#32) T = false := by decide
    rw [hr] at h; exact h
  exact ⟨by decide, by decide, by decide, by decide, by decide, hb9_pos,
         ⟨by decide, by decide, by decide⟩, by decide, by decide, hb9_neg, by decide⟩

-- Axiom audit (`M9Adjoint`)
#print axioms w12_carry_invariant_lt3
#print axioms w12_three_term_carry_exact
#print axioms w12_two_term_carry_equiv
#print axioms s1_flip_bit31_xor_mask
#print axioms w12_zero_carry_necessity_iff
#print axioms bits9_rref_equiv
#print axioms bits9_b9_run_iff
#print axioms b9_rev_step_adjoint
#print axioms m9_u31_param_equiv
#print axioms m9_early_b18_b26_soundness
#print axioms m9_and_bits9_stage6_zero_fn_combined
#print axioms m9_bits9_witness_190324_nonvacuous

end M9Adjoint

section Shared

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def ch32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def allBelowPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allBelowPow2 d lo p && allBelowPow2 d (lo + 2 ^ d) p

private theorem allBelowPow2_spec : ∀ d lo p, allBelowPow2 d lo p = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, p, h, k, hlo, hhi => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, p, h, k, hlo, hhi => by
    simp only [allBelowPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : k < lo + 2 ^ d
    · exact allBelowPow2_spec d lo p h.1 k hlo hmid
    · exact allBelowPow2_spec d (lo + 2 ^ d) p h.2 k (by omega) (by omega)

def countBelowPow2 : Nat → Nat → (Nat → Bool) → Nat
  | 0, lo, p => if p lo then 1 else 0
  | d + 1, lo, p => countBelowPow2 d lo p + countBelowPow2 d (lo + 2 ^ d) p

private theorem nat_testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

end Shared

-- ============================================================================
-- SECTION 1: Exact 86c0f3e0 E8-HYPER (E8-SUPER #2 Front End) 4-HI19 Concentration
--            & 0x6e1 / 0x7e1 1-Bit Bucket Symmetry (100% Pure Nat, Zero Int!)
-- ============================================================================

section E8Hyper

def A4  : BitVec 32 := 0xd614219a#32
def A5  : BitVec 32 := 0x1fea9e05#32
def A6  : BitVec 32 := 0xd736b916#32
def A7  : BitVec 32 := 0xf0b4f3e8#32
def E8  : BitVec 32 := 0xd2b083b0#32
def E9  : BitVec 32 := 0xb2d3f140#32
def E10 : BitVec 32 := 0x78c59f89#32
def E11 : BitVec 32 := 0xd1bddb6a#32
def dW11 : BitVec 32 := 0xebfbcaa8#32

def xm_w11  : BitVec 32 := 0x14044aa8#32
def zc_ones : BitVec 32 := 0x14044000#32
def xE9     : BitVec 32 := 0x1117e040#32
def e7_fix  : BitVec 32 := 0x0012c000#32

def K10 : BitVec 32 := 0x243185be#32
def K11 : BitVec 32 := 0x550c7dc3#32

def C_W11    : BitVec 32 := E11 - A7 - S1 E10 - ch32 E10 E9 E8 - K11
def E7_BASE  : BitVec 32 := A7 - S0 A6 - maj32 A6 A5 A4
def C_E6_BASE : BitVec 32 := A6 - S0 A5
def CA3_BASE : BitVec 32 := C_W11 - E7_BASE
def C_KP_BASE : BitVec 32 := E10 - A6 - S1 E9 - K10
def C_DELTA  : BitVec 32 := C_KP_BASE - C_E6_BASE

theorem constants_exact :
    C_W11 = 0x23070e1e#32 ∧
    E7_BASE = 0x71deee26#32 ∧
    CA3_BASE = 0xb1281ff8#32 ∧
    C_DELTA = 0x80ab3e67#32 :=
  ⟨rfl, rfl, rfl, rfl⟩

def ValidW11 (w : BitVec 32) : Bool :=
  ((w &&& xm_w11) == zc_ones) && (((C_W11 - w) &&& xE9) == e7_fix)

def kpOf (w : BitVec 32) : BitVec 32 :=
  C_DELTA + maj32 A5 A4 (CA3_BASE - w) - ch32 E9 E8 (C_W11 - w)

def hi4Mask (kp : BitVec 32) : BitVec 32 :=
  (kp >>> 11) &&& 0x7e7ff#32

def hi19Of (kp : BitVec 32) : BitVec 32 :=
  (kp >>> 11) &&& 0x7ffff#32

def k11Of (kp : BitVec 32) : BitVec 32 :=
  kp &&& 0x7ff#32

-- Fast Nat bitwise helpers (100% native Nat ops, zero Int!):
-- Note: maj(A, B, X) = (A & B) ^ ((A ^ B) & X), ch(E, F, X) = (E & F) ^ ((~E) & X)!
-- Precomputing the fixed masks (A&B), (A^B), (E&F), (~E) turns maj/ch into 1 AND + 1 XOR!
--   Chunk 0: A5=0xe05, A4=0x19a -> A5&A4=0x000, A5^A4=0xf9f; E9=0x140, E8=0x3b0 -> E9&E8=0x100, ~E9&0xfff=0xebf
--   Chunk 1: A5=0x2a9, A4=0x142 -> A5&A4=0x000, A5^A4=0x3eb; E9=0x13f, E8=0x308 -> E9&E8=0x108, ~E9&0x3ff=0x2c0
--   Chunk 2: A5=0x07f, A4=0x358 -> A5&A4=0x058, A5^A4=0x327; E9=0x2cb, E8=0x34a -> E9&E8=0x24a, ~E9&0x3ff=0x134
private def majN (a b c : Nat) : Nat :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

private def chN (x y z : Nat) (mask : Nat) : Nat :=
  (x &&& y) ^^^ ((mask ^^^ x) &&& z)

-- Pure-GMP fixed-width bitwise ops (ZERO Nat.bitwise in kernel decide, ONE 15-line universal proof!):
def andNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, m, x => (if m % 2 == 1 then x % 2 else 0) + 2 * andNat d (m / 2) (x / 2)

def xorNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => (if a % 2 == b % 2 then 0 else 1) + 2 * xorNat d (a / 2) (b / 2)

def xorAndNat : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | d + 1, c, m, x =>
    (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) +
    2 * xorAndNat d (c / 2) (m / 2) (x / 2)

def reducePow2 {α : Type} : Nat → Nat → (Nat → α) → (α → α → α) → α
  | 0, lo, f, _ => f lo
  | d + 1, lo, f, op => op (reducePow2 d lo f op) (reducePow2 d (lo + 2 ^ d) f op)

-- Parameterize exact solutions to `(w0 &&& 0xaa8) == 0` via 7 free bits {0,1,2,4,6,8,10} (128 states):
def packW0 (u : Nat) : Nat :=
  (u % 2^3) + (((u / 2^3) % 2^1) + (((u / 2^4) % 2^1) + (((u / 2^5) % 2^1) + ((u / 2^6) % 2^1) * 2^2) * 2^2) * 2^2) * 2^4

def unpackW0 (w0 : Nat) : Nat :=
  (w0 % 2^3) + (((w0 / 2^4) % 2^1) + (((w0 / 2^6) % 2^1) + (((w0 / 2^8) % 2^1) + ((w0 / 2^10) % 2^1) * 2^1) * 2^1) * 2^1) * 2^3

-- Parameterize exact solutions to `(w1 &&& 0x044) == 0x044` via 8 free bits (256 states):
def packW1 (u : Nat) : Nat :=
  (u % 2^2) + (1 + (((u / 2^2) % 2^3) + (1 + ((u / 2^5) % 2^3) * 2^1) * 2^3) * 2^1) * 2^2

def unpackW1 (w1 : Nat) : Nat :=
  (w1 % 2^2) + (((w1 / 2^3) % 2^3) + ((w1 / 2^7) % 2^3) * 2^3) * 2^2

-- Parameterize exact solutions to `(w2 &&& 0x050) == 0x050` via 8 free bits (256 states):
def packW2 (u : Nat) : Nat :=
  (u % 2^4) + (1 + (((u / 2^4) % 2^1) + (1 + ((u / 2^5) % 2^3) * 2^1) * 2^1) * 2^1) * 2^4

def unpackW2 (w2 : Nat) : Nat :=
  (w2 % 2^4) + (((w2 / 2^5) % 2^1) + ((w2 / 2^7) % 2^3) * 2^1) * 2^4

-- Chunk 0 (bits 0..11, offset +4096 so pure Nat never underflows!):
def valid0Nat (w0 : Nat) : Bool :=
  (andNat 12 0xaa8 w0 == 0) && (andNat 12 0x040 ((0xe1e + 4096 - w0) % 4096) == 0)

def kp0Shift (w0 : Nat) : Nat :=
  4096 + 0xe67 + andNat 12 0xf9f ((0xff8 + 4096 - w0) % 4096) -
    xorAndNat 12 0x100 0xebf ((0xe1e + 4096 - w0) % 4096)

def brE7_12 (w0 : Nat) : Nat := if 0xe1e < w0 then 1 else 0
def brA3_12 (w0 : Nat) : Nat := if 0xff8 < w0 then 1 else 0

-- Chunk 1 (bits 12..21, offset +1024 so pure Nat never underflows!):
def valid1Nat (w1 : Nat) : Bool :=
  (andNat 10 0x044 w1 == 0x044) && (andNat 10 0x17e ((0x070 + 1024 - w1) % 1024) == 0x12c)

def brE7_22 (w1 : Nat) : Nat := if 0x070 < w1 then 1 else 0
def brA3_22 (w1 : Nat) : Nat := if 0x281 < w1 then 1 else 0

def kp1Shift (w1 : Nat) : Nat :=
  1024 + 0x2b3 + andNat 10 0x3eb ((0x281 + 1024 - w1) % 1024) -
    xorAndNat 10 0x108 0x2c0 ((0x070 + 1024 - w1) % 1024)

-- Chunk 2 (bits 22..31, pure Nat mod 1024!):
def valid2Nat (w2 : Nat) : Bool :=
  (andNat 10 0x050 w2 == 0x050) && (andNat 10 0x044 ((0x08c + 1024 - w2 - 1) % 1024) == 0)

def kp2Val (ba22 : Nat) (w2 : Nat) : Nat :=
  (1024 + 0x202 + xorAndNat 10 0x058 0x327 ((0x2c4 + 1024 - w2 - ba22) % 1024) + ba22 -
    xorAndNat 10 0x24a 0x134 ((0x08c + 1024 - w2 - 1) % 1024)) % 1024

-- Pure-Nat equivalence of the simplified masked forms to general majN / chN:
private theorem majN_simp (a b x : Nat) : majN a b x = (a &&& b) ^^^ ((a ^^^ b) &&& x) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [majN, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> rfl

-- Ultra-fast pure-GMP checks over the 128 + 256 + 256 = 640 mask-valid chunk states!
def check0 (u : Nat) : Bool :=
  let w0 := packW0 u
  if !valid0Nat w0 then true
  else
    let k0 := kp0Shift w0
    let w0f := xorNat 12 w0 0x100
    (brE7_12 w0 == 0) && (brA3_12 w0 == 0) &&
    ((k0 == 4096 + 0xee1) || (k0 == 4096 + 0xfe1)) &&
    valid0Nat w0f &&
    (kp0Shift w0f == (if k0 == 4096 + 0xee1 then 4096 + 0xfe1 else 4096 + 0xee1))

def check1 (u : Nat) : Bool :=
  let w1 := packW1 u
  if !valid1Nat w1 then true
  else
    let raw := kp1Shift w1
    let ba := brA3_22 w1
    (brE7_22 w1 == 1) &&
    (raw == (if ba == 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024))

def isGoodKp2 (v : Nat) : Bool :=
  v == 1 || v == 2 || v == 3 || v == 4 ||
  v == 0x201 || v == 0x202 || v == 0x203 || v == 0x204

def check2 (u : Nat) : Bool :=
  let w2 := packW2 u
  if !valid2Nat w2 then true
  else isGoodKp2 (kp2Val 0 w2) && isGoodKp2 (kp2Val 1 w2)

private theorem chunk0_all_ok : allBelowPow2 7 0 check0 = true := rfl
private theorem chunk1_all_ok : allBelowPow2 8 0 check1 = true := rfl
private theorem chunk2_all_ok : allBelowPow2 8 0 check2 = true := rfl

-- Balanced depth-7/8 single-pass exact state & bucket counters (128 + 256 + 256 = 640 evals!):
def add3 (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def add8 (a b : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1,
   a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2.1 + b.2.2.2.2.2.1,
   a.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 + b.2.2.2.2.2.2.2)

def oneKp2 (v : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  if v == 1 then (1, 0, 0, 0, 0, 0, 0, 0)
  else if v == 2 then (0, 1, 0, 0, 0, 0, 0, 0)
  else if v == 3 then (0, 0, 1, 0, 0, 0, 0, 0)
  else if v == 4 then (0, 0, 0, 1, 0, 0, 0, 0)
  else if v == 0x201 then (0, 0, 0, 0, 1, 0, 0, 0)
  else if v == 0x202 then (0, 0, 0, 0, 0, 1, 0, 0)
  else if v == 0x203 then (0, 0, 0, 0, 0, 0, 1, 0)
  else if v == 0x204 then (0, 0, 0, 0, 0, 0, 0, 1)
  else (0, 0, 0, 0, 0, 0, 0, 0)

def stats0 : Nat × Nat × Nat :=
  reducePow2 7 0 (fun u =>
    let w0 := packW0 u
    if !valid0Nat w0 then (0, 0, 0)
    else let k0 := kp0Shift w0
         (1, if k0 == 4096 + 0xee1 then 1 else 0, if k0 == 4096 + 0xfe1 then 1 else 0))
    add3

def stats1 : Nat × Nat × Nat :=
  reducePow2 8 0 (fun u =>
    let w1 := packW1 u
    if !valid1Nat w1 then (0, 0, 0)
    else if brA3_22 w1 == 0 then (1, 1, 0) else (1, 0, 1))
    add3

def stats2 : Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) ×
                   (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  reducePow2 8 0 (fun u =>
    let w2 := packW2 u
    if !valid2Nat w2 then (0, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0))
    else (1, oneKp2 (kp2Val 0 w2), oneKp2 (kp2Val 1 w2)))
    (fun a b => (a.1 + b.1, add8 a.2.1 b.2.1, add8 a.2.2 b.2.2))

theorem chunk0_counts : stats0 = (64, 32, 32) := rfl

theorem chunk1_counts : stats1 = (4, 2, 2) := rfl

theorem chunk2_counts_uniform :
    stats2 = (128, (16, 16, 16, 16, 16, 16, 16, 16), (16, 16, 16, 16, 16, 16, 16, 16)) := rfl

-- Exact O(1)-kernel inductive bridges (TWO 18-line lemmas cover ALL masks and XORs!):
private theorem nat_testBit_lt_of_ge (x n i : Nat) (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem slice_add_lt (lo hi s t : Nat) (hlo : lo < 2 ^ s) (hhi : hi < 2 ^ t) :
    lo + hi * 2 ^ s < 2 ^ (s + t) := by
  have h1 : hi + 1 ≤ 2 ^ t := hhi
  have h2 : (hi + 1) * 2 ^ s ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) h1
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm t s] at h2
  omega

private theorem mod_lt_pow2 (x w s : Nat) (hw : w ≤ s) : x % 2 ^ w < 2 ^ s :=
  Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.pow_pos (by omega))) (Nat.pow_le_pow_right (by omega) hw)

private theorem bit_of_slice_add (lo hi s : Nat) (hlo : lo < 2 ^ s) (k : Nat) :
    (lo + hi * 2 ^ s).testBit k = if k < s then lo.testBit k else hi.testBit (k - s) := by
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  by_cases hk : k < s
  · simp only [hk, ↓reduceIte]
    have hmod : (lo + hi * 2 ^ s) % 2 ^ s = lo := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    have htb := Nat.testBit_mod_two_pow (lo + hi * 2 ^ s) s k
    rw [hmod, show decide (k < s) = true by simp [hk], Bool.true_and] at htb
    exact htb.symm
  · simp only [hk, ↓reduceIte]
    have hdiv : (lo + hi * 2 ^ s) / 2 ^ s = hi := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have htb : ((lo + hi * 2 ^ s) / 2 ^ s).testBit (k - s) = (lo + hi * 2 ^ s).testBit (k - s + s) :=
      Nat.testBit_div_two_pow (lo + hi * 2 ^ s) (k - s)
    rw [hdiv, show k - s + s = k by omega] at htb
    exact htb.symm

private theorem bit_of_const_add (c hi s : Nat) (hc : c < 2 ^ s) (k : Nat) :
    (c + hi * 2 ^ s).testBit k = if k < s then c.testBit k else hi.testBit (k - s) :=
  bit_of_slice_add c hi s hc k

private theorem bit_of_mod_add (x w hi s : Nat) (hw : w ≤ s) (k : Nat) :
    (x % 2 ^ w + hi * 2 ^ s).testBit k =
      if k < s then (decide (k < w) && x.testBit k) else hi.testBit (k - s) := by
  rw [bit_of_slice_add _ _ _ (mod_lt_pow2 x w s hw), Nat.testBit_mod_two_pow]

private theorem andNat_lt : ∀ d m x, andNat d m x < 2 ^ d
  | 0, _, _ => by simp [andNat]
  | d + 1, m, x => by
    have ih := andNat_lt d (m / 2) (x / 2)
    simp only [andNat, Nat.pow_succ]; split <;> omega

private theorem xorNat_lt : ∀ d a b, xorNat d a b < 2 ^ d
  | 0, _, _ => by simp [xorNat]
  | d + 1, a, b => by
    have ih := xorNat_lt d (a / 2) (b / 2)
    simp only [xorNat, Nat.pow_succ]; split <;> omega

private theorem andNat_eq : ∀ d m x, m < 2 ^ d → andNat d m x = m &&& x
  | 0, m, x, hm => by
    have : m = 0 := by omega
    subst this; simp [andNat]
  | d + 1, m, x, hm => by
    have hm' : m / 2 < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
    rw [andNat, andNat_eq d (m / 2) (x / 2) hm']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_and, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hm2 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> simp [h1, h2]
    | succ j =>
      have hlo : (if m % 2 == 1 then x % 2 else 0) < 2 ^ 1 := by split <;> omega
      have h := bit_of_slice_add (if m % 2 == 1 then x % 2 else 0) (m / 2 &&& x / 2) 1 hlo (j + 1)
      have h1 : ((if m % 2 == 1 then x % 2 else 0) + 2 * (m / 2 &&& x / 2)).testBit (j + 1) =
          (m / 2 &&& x / 2).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_and, Nat.testBit_and,
          show m / 2 = m / 2 ^ 1 by rfl, show x / 2 = x / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xorNat_eq : ∀ d a b, a < 2 ^ d → b < 2 ^ d → xorNat d a b = a ^^^ b
  | 0, a, b, ha, hb => by
    have h1 : a = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1; subst h2; simp [xorNat]
  | d + 1, a, b, ha, hb => by
    have ha' : a / 2 < 2 ^ d := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [Nat.pow_succ] at hb; omega
    rw [xorNat, xorNat_eq d (a / 2) (b / 2) ha' hb']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]
    | succ j =>
      have hlo : (if a % 2 == b % 2 then 0 else 1) < 2 ^ 1 := by split <;> omega
      have h := bit_of_slice_add (if a % 2 == b % 2 then 0 else 1) (a / 2 ^^^ b / 2) 1 hlo (j + 1)
      have h1 : ((if a % 2 == b % 2 then 0 else 1) + 2 * (a / 2 ^^^ b / 2)).testBit (j + 1) =
          (a / 2 ^^^ b / 2).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_xor, Nat.testBit_xor,
          show a / 2 = a / 2 ^ 1 by rfl, show b / 2 = b / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem xorAndNat_eq : ∀ d c m x, c < 2 ^ d → m < 2 ^ d → xorAndNat d c m x = c ^^^ (m &&& x)
  | 0, c, m, x, hc, hm => by
    have h1 : c = 0 := by omega
    have h2 : m = 0 := by omega
    subst h1; subst h2; simp [xorAndNat]
  | d + 1, c, m, x, hc, hm => by
    have hc' : c / 2 < 2 ^ d := by rw [Nat.pow_succ] at hc; omega
    have hm' : m / 2 < 2 ^ d := by rw [Nat.pow_succ] at hm; omega
    rw [xorAndNat, xorAndNat_eq d (c / 2) (m / 2) (x / 2) hc' hm']
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_and, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2]
      simp only [Nat.pow_zero, Nat.div_one]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc2 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hx2 with h3 | h3 <;> simp [h1, h2, h3]
    | succ j =>
      have hlo : (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) < 2 ^ 1 := by
        split <;> (split <;> omega)
      have h := bit_of_slice_add (if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) (c / 2 ^^^ (m / 2 &&& x / 2)) 1 hlo (j + 1)
      have h1 : ((if c % 2 == (if m % 2 == 1 then x % 2 else 0) then 0 else 1) + 2 * (c / 2 ^^^ (m / 2 &&& x / 2))).testBit (j + 1) =
          (c / 2 ^^^ (m / 2 &&& x / 2)).testBit j := by
        simpa only [Nat.pow_one, Nat.mul_comm _ 2, show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] using h
      rw [h1, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
          show c / 2 = c / 2 ^ 1 by rfl, show m / 2 = m / 2 ^ 1 by rfl, show x / 2 = x / 2 ^ 1 by rfl,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_and_lt_pow2 (a b d : Nat) (ha : a < 2 ^ d) : a &&& b < 2 ^ d := by
  rw [← andNat_eq d a b ha]; exact andNat_lt d a b

private theorem nat_xor_lt_pow2 (a b d : Nat) (ha : a < 2 ^ d) (hb : b < 2 ^ d) : a ^^^ b < 2 ^ d := by
  rw [← xorNat_eq d a b ha hb]; exact xorNat_lt d a b

private theorem valid0Nat_iff (w0 : Nat) :
    valid0Nat w0 = true ↔
      w0 &&& 0xaa8 = 0 ∧ ((0xe1e + 4096 - w0) % 4096) &&& 0x040 = 0 := by
  rw [valid0Nat, andNat_eq 12 0xaa8 _ (by decide), andNat_eq 12 0x040 _ (by decide),
      Nat.and_comm 0xaa8, Nat.and_comm 0x040]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem valid1Nat_iff (w1 : Nat) :
    valid1Nat w1 = true ↔
      w1 &&& 0x044 = 0x044 ∧ ((0x070 + 1024 - w1) % 1024) &&& 0x17e = 0x12c := by
  rw [valid1Nat, andNat_eq 10 0x044 _ (by decide), andNat_eq 10 0x17e _ (by decide),
      Nat.and_comm 0x044, Nat.and_comm 0x17e]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem valid2Nat_iff (w2 : Nat) :
    valid2Nat w2 = true ↔
      w2 &&& 0x050 = 0x050 ∧ ((0x08c + 1024 - w2 - 1) % 1024) &&& 0x044 = 0 := by
  rw [valid2Nat, andNat_eq 10 0x050 _ (by decide), andNat_eq 10 0x044 _ (by decide),
      Nat.and_comm 0x050, Nat.and_comm 0x044]
  simp only [Bool.and_eq_true, beq_iff_eq]

private theorem kp0Shift_eq (w0 : Nat) :
    kp0Shift w0 =
      4096 + 0xe67 + (0xf9f &&& ((0xff8 + 4096 - w0) % 4096)) -
        (0x100 ^^^ (0xebf &&& ((0xe1e + 4096 - w0) % 4096))) := by
  rw [kp0Shift,
      andNat_eq 12 0xf9f _ (by decide),
      xorAndNat_eq 12 0x100 0xebf _ (by decide) (by decide)]

private theorem kp1Shift_eq (w1 : Nat) :
    kp1Shift w1 =
      1024 + 0x2b3 + (0x3eb &&& ((0x281 + 1024 - w1) % 1024)) -
        (0x108 ^^^ (0x2c0 &&& ((0x070 + 1024 - w1) % 1024))) := by
  rw [kp1Shift,
      andNat_eq 10 0x3eb _ (by decide),
      xorAndNat_eq 10 0x108 0x2c0 _ (by decide) (by decide)]

private theorem kp2Val_eq (ba22 w2 : Nat) :
    kp2Val ba22 w2 =
      (1024 + 0x202 + (0x058 ^^^ (0x327 &&& ((0x2c4 + 1024 - w2 - ba22) % 1024))) + ba22 -
        (0x24a ^^^ (0x134 &&& ((0x08c + 1024 - w2 - 1) % 1024)))) % 1024 := by
  rw [kp2Val,
      xorAndNat_eq 10 0x058 0x327 _ (by decide) (by decide),
      xorAndNat_eq 10 0x24a 0x134 _ (by decide) (by decide)]

private theorem packW0_lt (u : Nat) : packW0 u < 2 ^ 12 :=
  Nat.lt_of_lt_of_le (slice_add_lt _ _ 4 7 (mod_lt_pow2 _ 3 4 (by decide))
    (slice_add_lt _ _ 2 5 (mod_lt_pow2 _ 1 2 (by decide))
      (slice_add_lt _ _ 2 3 (mod_lt_pow2 _ 1 2 (by decide))
        (slice_add_lt _ _ 2 1 (mod_lt_pow2 _ 1 2 (by decide)) (Nat.mod_lt _ (by decide)))))) (by decide)

private theorem unpackW0_lt (w0 : Nat) : unpackW0 w0 < 128 :=
  slice_add_lt _ _ 3 4 (mod_lt_pow2 _ 3 3 (by decide))
    (slice_add_lt _ _ 1 3 (mod_lt_pow2 _ 1 1 (by decide))
      (slice_add_lt _ _ 1 2 (mod_lt_pow2 _ 1 1 (by decide))
        (slice_add_lt _ _ 1 1 (mod_lt_pow2 _ 1 1 (by decide)) (Nat.mod_lt _ (by decide)))))

private theorem packW1_lt (u : Nat) : packW1 u < 2 ^ 10 :=
  slice_add_lt _ _ 2 8 (mod_lt_pow2 _ 2 2 (by decide))
    (slice_add_lt _ _ 1 7 (by decide)
      (slice_add_lt _ _ 3 4 (mod_lt_pow2 _ 3 3 (by decide))
        (slice_add_lt _ _ 1 3 (by decide) (Nat.mod_lt _ (by decide)))))

private theorem unpackW1_lt (w1 : Nat) : unpackW1 w1 < 256 :=
  slice_add_lt _ _ 2 6 (mod_lt_pow2 _ 2 2 (by decide))
    (slice_add_lt _ _ 3 3 (mod_lt_pow2 _ 3 3 (by decide)) (Nat.mod_lt _ (by decide)))

private theorem packW2_lt (u : Nat) : packW2 u < 2 ^ 10 :=
  slice_add_lt _ _ 4 6 (mod_lt_pow2 _ 4 4 (by decide))
    (slice_add_lt _ _ 1 5 (by decide)
      (slice_add_lt _ _ 1 4 (mod_lt_pow2 _ 1 1 (by decide))
        (slice_add_lt _ _ 1 3 (by decide) (Nat.mod_lt _ (by decide)))))

private theorem unpackW2_lt (w2 : Nat) : unpackW2 w2 < 256 :=
  slice_add_lt _ _ 4 4 (mod_lt_pow2 _ 4 4 (by decide))
    (slice_add_lt _ _ 1 3 (mod_lt_pow2 _ 1 1 (by decide)) (Nat.mod_lt _ (by decide)))

private theorem packW0_surj (w0 : Nat) (hw : w0 < 4096) (hand : w0 &&& 0xaa8 = 0) :
    unpackW0 w0 < 128 ∧ packW0 (unpackW0 w0) = w0 := by
  refine ⟨unpackW0_lt w0, ?_⟩
  have hz : ∀ j, (0xaa8 : Nat).testBit j = true → w0.testBit j = false := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at h; exact h
  have h3 := hz 3 (by decide); have h5 := hz 5 (by decide); have h7 := hz 7 (by decide)
  have h9 := hz 9 (by decide); have h11 := hz 11 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 12
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
              k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW0, unpackW0, bit_of_mod_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (3 : Nat) ≤ 4 by decide, show (1 : Nat) ≤ 2 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true, decide_false,
                 Bool.true_and, Bool.false_and, h3, h5, h7, h9, h11])
  · rw [nat_testBit_lt_of_ge _ 12 k (packW0_lt _) (by omega), nat_testBit_lt_of_ge w0 12 k hw (by omega)]

private theorem packW1_surj (w1 : Nat) (hw : w1 < 1024) (hand : w1 &&& 0x044 = 0x044) :
    unpackW1 w1 < 256 ∧ packW1 (unpackW1 w1) = w1 := by
  refine ⟨unpackW1_lt w1, ?_⟩
  have ho : ∀ j, (0x044 : Nat).testBit j = true → w1.testBit j = true := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true] at h; exact h
  have h2 := ho 2 (by decide); have h6 := ho 6 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW1, unpackW1, bit_of_mod_add, bit_of_const_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (1 : Nat) < 2 ^ 1 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true,
                 Bool.true_and, h2, h6];
      try decide)
  · rw [nat_testBit_lt_of_ge _ 10 k (packW1_lt _) (by omega), nat_testBit_lt_of_ge w1 10 k hw (by omega)]

private theorem packW2_surj (w2 : Nat) (hw : w2 < 1024) (hand : w2 &&& 0x050 = 0x050) :
    unpackW2 w2 < 256 ∧ packW2 (unpackW2 w2) = w2 := by
  refine ⟨unpackW2_lt w2, ?_⟩
  have ho : ∀ j, (0x050 : Nat).testBit j = true → w2.testBit j = true := by
    intro j hj; have h := congrArg (·.testBit j) hand; rw [Nat.testBit_and, hj, Bool.and_true] at h; exact h
  have h4 := ho 4 (by decide); have h6 := ho 6 (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [packW2, unpackW2, bit_of_mod_add, bit_of_const_add, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
                 Nat.le_refl, show (1 : Nat) < 2 ^ 1 by decide,
                 Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, decide_true,
                 Bool.true_and, h4, h6];
      try decide)
  · rw [nat_testBit_lt_of_ge _ 10 k (packW2_lt _) (by omega), nat_testBit_lt_of_ge w2 10 k hw (by omega)]

private theorem ite_eq_pair {a b x y : Nat} (hxy : x ≠ y)
    (h : a = if b = x then y else x) : (b = x → a = y) ∧ (b = y → a = x) := by
  constructor
  · intro hb; rw [hb] at h; simpa using h
  · intro hb; rw [hb] at h
    have hne : ¬(y = x) := fun he => hxy he.symm
    simpa [hne] using h

private theorem check0_spec (w0 : Nat) (hw : w0 < 4096) (hv : valid0Nat w0 = true) :
    w0 ≤ 0xe1e ∧ w0 ≤ 0xff8 ∧
    (kp0Shift w0 = 4096 + 0xee1 ∨ kp0Shift w0 = 4096 + 0xfe1) ∧
    valid0Nat (w0 ^^^ 0x100) = true ∧
    (kp0Shift w0 = 4096 + 0xee1 → kp0Shift (w0 ^^^ 0x100) = 4096 + 0xfe1) ∧
    (kp0Shift w0 = 4096 + 0xfe1 → kp0Shift (w0 ^^^ 0x100) = 4096 + 0xee1) := by
  obtain ⟨hu0, hpu0⟩ := packW0_surj w0 hw ((valid0Nat_iff w0).mp hv).1
  have hck := allBelowPow2_spec 7 0 check0 chunk0_all_ok (unpackW0 w0) (Nat.zero_le _) hu0
  unfold check0 at hck; dsimp only at hck
  rw [hpu0, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hck
  rw [xorNat_eq 12 w0 0x100 hw (by decide)] at hck
  have hpair := ite_eq_pair (show 4096 + 0xee1 ≠ 4096 + 0xfe1 by decide) hck.2
  refine ⟨?_, ?_, hck.1.1.2, hck.1.2, hpair.1, hpair.2⟩
  · have h := hck.1.1.1.1; unfold brE7_12 at h; split at h <;> omega
  · have h := hck.1.1.1.2; unfold brA3_12 at h; split at h <;> omega

private theorem check1_spec (w1 : Nat) (hw : w1 < 1024) (hv : valid1Nat w1 = true) :
    0x070 < w1 ∧
    kp1Shift w1 = (if brA3_22 w1 = 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024) := by
  obtain ⟨hu1, hpu1⟩ := packW1_surj w1 hw ((valid1Nat_iff w1).mp hv).1
  have hck := allBelowPow2_spec 8 0 check1 chunk1_all_ok (unpackW1 w1) (Nat.zero_le _) hu1
  unfold check1 at hck; dsimp only at hck
  rw [hpu1, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hck
  refine ⟨?_, hck.2⟩
  · have h := hck.1; unfold brE7_22 at h; split at h <;> omega

private theorem check2_spec (w2 : Nat) (hw : w2 < 1024) (hv : valid2Nat w2 = true) :
    isGoodKp2 (kp2Val 0 w2) = true ∧ isGoodKp2 (kp2Val 1 w2) = true := by
  obtain ⟨hu2, hpu2⟩ := packW2_surj w2 hw ((valid2Nat_iff w2).mp hv).1
  have hck := allBelowPow2_spec 8 0 check2 chunk2_all_ok (unpackW2 w2) (Nat.zero_le _) hu2
  unfold check2 at hck; dsimp only at hck
  rw [hpu2, hv] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
  exact hck

private theorem and_mod_pow2 (a b k : Nat) : (a &&& b) % 2^k = (a % 2^k) &&& (b % 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases hi : i < k <;> simp [hi]

private theorem and_div_pow2 (a b k : Nat) : (a &&& b) / 2^k = (a / 2^k) &&& (b / 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_and]

private theorem xor_mod_pow2 (a b k : Nat) : (a ^^^ b) % 2^k = (a % 2^k) ^^^ (b % 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hi : i < k <;> simp [hi]

private theorem xor_div_pow2 (a b k : Nat) : (a ^^^ b) / 2^k = (a / 2^k) ^^^ (b / 2^k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_xor]

private theorem sub_chunk_decomp (C w : Nat) (hC : C < 2^32) (hw : w < 2^32)
    (h0 : w % 4096 ≤ C % 4096) :
    ((2^32 + C - w) % 2^32) % 4096 = (C % 4096 + 4096 - w % 4096) % 4096 ∧
    (((2^32 + C - w) % 2^32) / 4096) % 1024 = ((C / 4096) % 1024 + 1024 - (w / 4096) % 1024) % 1024 ∧
    ((2^32 + C - w) % 2^32) / 4194304 = (C / 4194304 + 1024 - w / 4194304 - (if (C / 4096) % 1024 < (w / 4096) % 1024 then 1 else 0)) % 1024 := by
  let c0 := C % 4096; let c1 := (C / 4096) % 1024; let c2 := C / 4194304
  let w0 := w % 4096; let w1 := (w / 4096) % 1024; let w2 := w / 4194304
  have hc0 : c0 < 4096 := Nat.mod_lt _ (by omega)
  have hc1 : c1 < 1024 := Nat.mod_lt _ (by omega)
  have hc2 : c2 < 1024 := by omega
  have hw0 : w0 < 4096 := Nat.mod_lt _ (by omega)
  have hw1 : w1 < 1024 := Nat.mod_lt _ (by omega)
  have hw2 : w2 < 1024 := by omega
  have hCeq : C = c0 + 4096 * c1 + 4194304 * c2 := by omega
  have hweq : w = w0 + 4096 * w1 + 4194304 * w2 := by omega
  have hpack : ∀ d0 d1 d2 : Nat, d0 < 4096 → d1 < 1024 → d2 < 1024 →
      (d0 + 4096 * d1 + 4194304 * d2) % 4096 = d0 ∧
      ((d0 + 4096 * d1 + 4194304 * d2) / 4096) % 1024 = d1 ∧
      (d0 + 4096 * d1 + 4194304 * d2) / 4194304 = d2 := by
    intro d0 d1 d2 h0' h1' h2'; refine ⟨by omega, by omega, by omega⟩
  change ((2^32 + C - w) % 2^32) % 4096 = (c0 + 4096 - w0) % 4096 ∧
         (((2^32 + C - w) % 2^32) / 4096) % 1024 = (c1 + 1024 - w1) % 1024 ∧
         ((2^32 + C - w) % 2^32) / 4194304 = (c2 + 1024 - w2 - (if c1 < w1 then 1 else 0)) % 1024
  by_cases hb1 : c1 < w1
  · by_cases hb2 : c2 < w2 + 1
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 + 1024 - w1) + 4194304 * (c2 + 1024 - w2 - 1) := by omega
      have hp := hpack (c0 - w0) (c1 + 1024 - w1) (c2 + 1024 - w2 - 1) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 + 1024 - w1) + 4194304 * (c2 - w2 - 1) := by omega
      have hp := hpack (c0 - w0) (c1 + 1024 - w1) (c2 - w2 - 1) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
  · by_cases hb2 : c2 < w2
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 - w1) + 4194304 * (c2 + 1024 - w2) := by omega
      have hp := hpack (c0 - w0) (c1 - w1) (c2 + 1024 - w2) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
    · have hd : (2^32 + C - w) % 2^32 = (c0 - w0) + 4096 * (c1 - w1) + 4194304 * (c2 - w2) := by omega
      have hp := hpack (c0 - w0) (c1 - w1) (c2 - w2) (by omega) (by omega) (by omega)
      rw [hd, hp.1, hp.2.1, hp.2.2]; simp only [hb1, ↓reduceIte]; refine ⟨by omega, by omega, by omega⟩

private theorem maj_chunk_decomp (A B X : Nat) :
    majN A B X =
      majN (A % 4096) (B % 4096) (X % 4096)
      + 4096 * majN ((A / 4096) % 1024) ((B / 4096) % 1024) ((X / 4096) % 1024)
      + 4194304 * majN (A / 4194304) (B / 4194304) (X / 4194304) := by
  have h1 : majN A B X = majN A B X % 4096 + 4096 * ((majN A B X / 4096) % 1024) + 4194304 * (majN A B X / 4194304) := by
    omega
  have hm0 : majN A B X % 4096 = majN (A % 4096) (B % 4096) (X % 4096) := by
    simp only [majN]
    rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, xor_mod_pow2, and_mod_pow2, and_mod_pow2, and_mod_pow2]
  have hm1 : (majN A B X / 4096) % 1024 = majN ((A / 4096) % 1024) ((B / 4096) % 1024) ((X / 4096) % 1024) := by
    simp only [majN]
    rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl,
        xor_div_pow2, xor_div_pow2, and_div_pow2, and_div_pow2, and_div_pow2,
        xor_mod_pow2, xor_mod_pow2, and_mod_pow2, and_mod_pow2, and_mod_pow2]
  have hm2 : majN A B X / 4194304 = majN (A / 4194304) (B / 4194304) (X / 4194304) := by
    simp only [majN]
    rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, xor_div_pow2, and_div_pow2, and_div_pow2, and_div_pow2]
  rw [h1, hm0, hm1, hm2]

private theorem ch_chunk_decomp (E F X : Nat) :
    chN E F X 0xffffffff =
      chN (E % 4096) (F % 4096) (X % 4096) 0xfff
      + 4096 * chN ((E / 4096) % 1024) ((F / 4096) % 1024) ((X / 4096) % 1024) 0x3ff
      + 4194304 * chN (E / 4194304) (F / 4194304) (X / 4194304) 0x3ff := by
  have h1 : chN E F X 0xffffffff =
      chN E F X 0xffffffff % 4096
      + 4096 * ((chN E F X 0xffffffff / 4096) % 1024)
      + 4194304 * (chN E F X 0xffffffff / 4194304) := by omega
  have hc0 : chN E F X 0xffffffff % 4096 = chN (E % 4096) (F % 4096) (X % 4096) 0xfff := by
    simp only [chN]
    rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, and_mod_pow2, and_mod_pow2, xor_mod_pow2]
  have hc1 : (chN E F X 0xffffffff / 4096) % 1024 =
      chN ((E / 4096) % 1024) ((F / 4096) % 1024) ((X / 4096) % 1024) 0x3ff := by
    simp only [chN]
    rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl,
        xor_div_pow2, and_div_pow2, and_div_pow2, xor_div_pow2,
        xor_mod_pow2, and_mod_pow2, and_mod_pow2, xor_mod_pow2]
  have hc2 : chN E F X 0xffffffff / 4194304 =
      chN (E / 4194304) (F / 4194304) (X / 4194304) 0x3ff := by
    simp only [chN]
    rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, and_div_pow2, and_div_pow2, xor_div_pow2]
  rw [h1, hc0, hc1, hc2]

private theorem bv32_add_sub_toNat (a b c : BitVec 32) :
    (a + b - c).toNat = (2^32 + a.toNat + b.toNat - c.toNat) % 2^32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; omega

private theorem bv32_sub_toNat (a b : BitVec 32) :
    (a - b).toNat = (2^32 + a.toNat - b.toNat) % 2^32 := by
  rw [BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem bv32_not_toNat (x : BitVec 32) : (~~~x).toNat = 0xffffffff ^^^ x.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · simp only [BitVec.testBit_toNat, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
               Nat.testBit_xor, show (0xffffffff : Nat) = 2 ^ 32 - 1 by rfl,
               Nat.testBit_two_pow_sub_one, Bool.true_xor]
  · have hge : 32 ≤ i := by omega
    rw [nat_testBit_lt_of_ge _ 32 i (~~~x).isLt hge, Nat.testBit_xor,
        nat_testBit_lt_of_ge 0xffffffff 32 i (by decide) hge,
        nat_testBit_lt_of_ge x.toNat 32 i x.isLt hge]; rfl

private theorem kpOf_toNat_eq (w : BitVec 32) :
    (kpOf w).toNat =
      (2^32 + 0x80ab3e67
        + majN 0x1fea9e05 0xd614219a ((2^32 + 0xb1281ff8 - w.toNat) % 2^32)
        - chN 0xb2d3f140 0xd2b083b0 ((2^32 + 0x23070e1e - w.toNat) % 2^32) 0xffffffff) % 2^32 := by
  have hc := constants_exact
  have hCD : C_DELTA.toNat = 0x80ab3e67 := congrArg BitVec.toNat hc.2.2.2
  have hCA : CA3_BASE.toNat = 0xb1281ff8 := congrArg BitVec.toNat hc.2.2.1
  have hCW : C_W11.toNat = 0x23070e1e := congrArg BitVec.toNat hc.1
  have hA5 : A5.toNat = 0x1fea9e05 := rfl
  have hA4 : A4.toNat = 0xd614219a := rfl
  have hE9 : E9.toNat = 0xb2d3f140 := rfl
  have hE8 : E8.toNat = 0xd2b083b0 := rfl
  have hmaj : ∀ x : BitVec 32, (maj32 A5 A4 x).toNat = majN 0x1fea9e05 0xd614219a x.toNat := by
    intro x
    rw [maj32, majN, BitVec.toNat_xor, BitVec.toNat_xor,
        BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, hA5, hA4]
  have hch : ∀ x : BitVec 32, (ch32 E9 E8 x).toNat = chN 0xb2d3f140 0xd2b083b0 x.toNat 0xffffffff := by
    intro x
    rw [ch32, chN, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_and, bv32_not_toNat, hE9, hE8]
  rw [kpOf, bv32_add_sub_toNat, hCD, hmaj, hch, bv32_sub_toNat, bv32_sub_toNat, hCA, hCW]

theorem validW11_iff_chunks (w : BitVec 32) :
    ValidW11 w = true ↔
      valid0Nat (w.toNat % 4096) = true ∧
      valid1Nat ((w.toNat / 4096) % 1024) = true ∧
      valid2Nat (w.toNat / 4194304) = true := by
  have hw := w.isLt
  have hCW : (C_W11 - w).toNat = (2^32 + 0x23070e1e - w.toNat) % 2^32 := by
    rw [bv32_sub_toNat, congrArg BitVec.toNat constants_exact.1]; rfl
  have hxm0 : xm_w11.toNat % 4096 = 0xaa8 := rfl
  have hxm1 : (xm_w11.toNat / 4096) % 1024 = 0x044 := rfl
  have hxm2 : xm_w11.toNat / 4194304 = 0x050 := rfl
  have hzc0 : zc_ones.toNat % 4096 = 0 := rfl
  have hzc1 : (zc_ones.toNat / 4096) % 1024 = 0x044 := rfl
  have hzc2 : zc_ones.toNat / 4194304 = 0x050 := rfl
  have hxe0 : xE9.toNat % 4096 = 0x040 := rfl
  have hxe1 : (xE9.toNat / 4096) % 1024 = 0x17e := rfl
  have hxe2 : xE9.toNat / 4194304 = 0x044 := rfl
  have he70 : e7_fix.toNat % 4096 = 0 := rfl
  have he71 : (e7_fix.toNat / 4096) % 1024 = 0x12c := rfl
  have he72 : e7_fix.toNat / 4194304 = 0 := rfl
  have hmask_iff : ((w &&& xm_w11) == zc_ones) = true ↔
      (w.toNat % 4096) &&& 0xaa8 = 0 ∧
      ((w.toNat / 4096) % 1024) &&& 0x044 = 0x044 ∧
      (w.toNat / 4194304) &&& 0x050 = 0x050 := by
    constructor
    · intro h
      have heq : (w &&& xm_w11).toNat = zc_ones.toNat := congrArg BitVec.toNat (eq_of_beq h)
      rw [BitVec.toNat_and] at heq
      have h0 : (w.toNat &&& xm_w11.toNat) % 4096 = zc_ones.toNat % 4096 := by rw [heq]
      have h1 : ((w.toNat &&& xm_w11.toNat) / 4096) % 1024 = (zc_ones.toNat / 4096) % 1024 := by rw [heq]
      have h2 : (w.toNat &&& xm_w11.toNat) / 4194304 = zc_ones.toNat / 4194304 := by rw [heq]
      rw [show (4096 : Nat) = 2^12 by rfl, and_mod_pow2, hxm0, hzc0] at h0
      rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, and_div_pow2, and_mod_pow2, hxm1, hzc1] at h1
      rw [show (4194304 : Nat) = 2^22 by rfl, and_div_pow2, hxm2, hzc2] at h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      have htot : (w &&& xm_w11).toNat = zc_ones.toNat := by
        rw [BitVec.toNat_and]
        have hs : (w.toNat &&& xm_w11.toNat) =
            (w.toNat &&& xm_w11.toNat) % 4096 +
            4096 * (((w.toNat &&& xm_w11.toNat) / 4096) % 1024) +
            4194304 * ((w.toNat &&& xm_w11.toNat) / 4194304) := by omega
        rw [hs, show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, show (4194304 : Nat) = 2^22 by rfl,
            and_div_pow2, and_div_pow2, and_mod_pow2, and_mod_pow2, hxm0, hxm1, hxm2, h0, h1, h2]; rfl
      simp [BitVec.eq_of_toNat_eq htot]
  constructor
  · intro hv
    simp only [ValidW11, Bool.and_eq_true] at hv
    obtain ⟨hm0, hm1, hm2⟩ := hmask_iff.mp hv.1
    have heqE : ((C_W11 - w) &&& xE9).toNat = e7_fix.toNat := congrArg BitVec.toNat (eq_of_beq hv.2)
    rw [BitVec.toNat_and, hCW] at heqE
    have he0 : (((2^32 + 0x23070e1e - w.toNat) % 2^32) % 4096) &&& 0x040 = 0 := by
      have h := congrArg (· % 4096) heqE
      rw [show (4096 : Nat) = 2^12 by rfl, and_mod_pow2, hxe0, he70] at h; exact h
    have h0_lo : ((2^32 + 0x23070e1e - w.toNat) % 2^32) % 4096 = (0xe1e + 4096 - w.toNat % 4096) % 4096 := by omega
    rw [h0_lo] at he0
    have hv0 : valid0Nat (w.toNat % 4096) = true := (valid0Nat_iff _).mpr ⟨hm0, he0⟩
    have hbr0 : w.toNat % 4096 ≤ 0xe1e := (check0_spec _ (by omega) hv0).1
    have hsub := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbr0
    have he1 : ((((2^32 + 0x23070e1e - w.toNat) % 2^32) / 4096) % 1024) &&& 0x17e = 0x12c := by
      have h := congrArg (fun x => (x / 4096) % 1024) heqE
      rw [show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, and_div_pow2, and_mod_pow2, hxe1, he71] at h; exact h
    rw [hsub.2.1] at he1
    have hv1 : valid1Nat ((w.toNat / 4096) % 1024) = true := (valid1Nat_iff _).mpr ⟨hm1, he1⟩
    have hbr1 : 0x070 < (w.toNat / 4096) % 1024 := (check1_spec _ (by omega) hv1).1
    have he2 : (((2^32 + 0x23070e1e - w.toNat) % 2^32) / 4194304) &&& 0x044 = 0 := by
      have h := congrArg (· / 4194304) heqE
      rw [show (4194304 : Nat) = 2^22 by rfl, and_div_pow2, hxe2, he72] at h; exact h
    have h2s : (2^32 + 0x23070e1e - w.toNat) % 2^32 / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 := by
      simpa [hbr1] using hsub.2.2
    rw [h2s] at he2
    have hv2 : valid2Nat (w.toNat / 4194304) = true := (valid2Nat_iff _).mpr ⟨hm2, he2⟩
    exact ⟨hv0, hv1, hv2⟩
  · rintro ⟨hv0, hv1, hv2⟩
    obtain ⟨hm0, he0⟩ := (valid0Nat_iff _).mp hv0
    obtain ⟨hm1, he1⟩ := (valid1Nat_iff _).mp hv1
    obtain ⟨hm2, he2⟩ := (valid2Nat_iff _).mp hv2
    have hmask := hmask_iff.mpr ⟨hm0, hm1, hm2⟩
    have hbr0 : w.toNat % 4096 ≤ 0xe1e := (check0_spec _ (by omega) hv0).1
    have hbr1 : 0x070 < (w.toNat / 4096) % 1024 := (check1_spec _ (by omega) hv1).1
    have hsub := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbr0
    have htot : ((C_W11 - w) &&& xE9).toNat = e7_fix.toNat := by
      rw [BitVec.toNat_and, hCW]
      let d := (2^32 + 0x23070e1e - w.toNat) % 2^32
      have hs : d &&& xE9.toNat =
          (d &&& xE9.toNat) % 4096 + 4096 * (((d &&& xE9.toNat) / 4096) % 1024) + 4194304 * ((d &&& xE9.toNat) / 4194304) := by omega
      rw [hs, show (4096 : Nat) = 2^12 by rfl, show (1024 : Nat) = 2^10 by rfl, show (4194304 : Nat) = 2^22 by rfl,
          and_div_pow2, and_div_pow2, and_mod_pow2, and_mod_pow2, hxe0, hxe1, hxe2,
          hsub.1, hsub.2.1, show d / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 by simpa [hbr1] using hsub.2.2,
          he0, he1, he2]; rfl
    simp [ValidW11, hmask, BitVec.eq_of_toNat_eq htot]

/-- Master Universal Formula for `86c0f3e0` (`E8-SUPER #2` front end):
    For EVERY `w : BitVec 32` satisfying `ValidW11 w = true`, `kpOf w` is EXACTLY
    one of ONLY 16 values `0x004d4ee1 + c31 * 2^31 + k * 2^22 + b8 * 2^8`! -/
theorem e8hyper_universal_kp_16_values (w : BitVec 32) (hv : ValidW11 w = true) :
    (kpOf w).toNat =
      (kp0Shift (w.toNat % 4096) - 4096)
      + 4096 * 0x0d4
      + 4194304 * kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304) ∧
    (kp0Shift (w.toNat % 4096) = 4096 + 0xee1 ∨ kp0Shift (w.toNat % 4096) = 4096 + 0xfe1) ∧
    isGoodKp2 (kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) = true := by
  have hw := w.isLt
  obtain ⟨hv0, hv1, hv2⟩ := (validW11_iff_chunks w).mp hv
  obtain ⟨hbrE0, hbrA0, hkp0_cases, _, _, _⟩ := check0_spec _ (by omega) hv0
  obtain ⟨hbrE1, hkp1_eq⟩ := check1_spec _ (by omega) hv1
  obtain ⟨hck2_0, hck2_1⟩ := check2_spec _ (by omega) hv2
  have hkp2_ok : isGoodKp2 (kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) = true := by
    unfold brA3_22; split
    · exact hck2_1
    · exact hck2_0
  refine ⟨?_, hkp0_cases, hkp2_ok⟩
  rw [kpOf_toNat_eq]
  let e7n := (2^32 + 0x23070e1e - w.toNat) % 2^32
  let a3n := (2^32 + 0xb1281ff8 - w.toNat) % 2^32
  have hsubE := sub_chunk_decomp 0x23070e1e w.toNat (by omega) hw hbrE0
  have hsubA := sub_chunk_decomp 0xb1281ff8 w.toNat (by omega) hw hbrA0
  rw [maj_chunk_decomp 0x1fea9e05 0xd614219a a3n]
  rw [ch_chunk_decomp 0xb2d3f140 0xd2b083b0 e7n]
  have ha2_eq : a3n / 4194304 = (0x2c4 + 1024 - w.toNat / 4194304 - brA3_22 ((w.toNat / 4096) % 1024)) % 1024 := by
    rw [hsubA.2.2]; rfl
  rw [hsubE.1, hsubE.2.1, show e7n / 4194304 = (0x08c + 1024 - w.toNat / 4194304 - 1) % 1024 by simpa [hbrE1] using hsubE.2.2]
  rw [hsubA.1, hsubA.2.1, ha2_eq]
  -- Evaluate the 12 small 10/12-bit constant masks via pure-GMP andNat/xorNat (ZERO Nat.bitwise in kernel!):
  have c_m0a : 0x1fea9e05 % 4096 &&& 0xd614219a % 4096 = 0 := by rw [← andNat_eq 12 _ _ (by decide)]; rfl
  have c_m0x : 0x1fea9e05 % 4096 ^^^ 0xd614219a % 4096 = 0xf9f := by rw [← xorNat_eq 12 _ _ (by decide) (by decide)]; rfl
  have c_m1a : (0x1fea9e05 / 4096) % 1024 &&& (0xd614219a / 4096) % 1024 = 0 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_m1x : (0x1fea9e05 / 4096) % 1024 ^^^ (0xd614219a / 4096) % 1024 = 0x3eb := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_m2a : 0x1fea9e05 / 4194304 &&& 0xd614219a / 4194304 = 0x058 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_m2x : 0x1fea9e05 / 4194304 ^^^ 0xd614219a / 4194304 = 0x327 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_c0a : 0xb2d3f140 % 4096 &&& 0xd2b083b0 % 4096 = 0x100 := by rw [← andNat_eq 12 _ _ (by decide)]; rfl
  have c_c0n : 0xfff ^^^ 0xb2d3f140 % 4096 = 0xebf := by rw [← xorNat_eq 12 _ _ (by decide) (by decide)]; rfl
  have c_c1a : (0xb2d3f140 / 4096) % 1024 &&& (0xd2b083b0 / 4096) % 1024 = 0x108 := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_c1n : 0x3ff ^^^ (0xb2d3f140 / 4096) % 1024 = 0x2c0 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  have c_c2a : 0xb2d3f140 / 4194304 &&& 0xd2b083b0 / 4194304 = 0x24a := by rw [← andNat_eq 10 _ _ (by decide)]; rfl
  have c_c2n : 0x3ff ^^^ 0xb2d3f140 / 4194304 = 0x134 := by rw [← xorNat_eq 10 _ _ (by decide) (by decide)]; rfl
  rw [majN_simp, majN_simp, majN_simp, chN, chN, chN,
      c_m0a, c_m0x, c_m1a, c_m1x, c_m2a, c_m2x, c_c0a, c_c0n, c_c1a, c_c1n, c_c2a, c_c2n,
      Nat.zero_xor, Nat.zero_xor]
  rw [kp0Shift_eq] at hkp0_cases ⊢
  rw [kp1Shift_eq] at hkp1_eq
  rw [kp2Val_eq]
  have hba_lt : brA3_22 ((w.toNat / 4096) % 1024) = 0 ∨ brA3_22 ((w.toNat / 4096) % 1024) = 1 := by
    unfold brA3_22; split <;> simp
  have hcombine : ∀ m0 c0 m1 c1 m2 c2 ba : Nat,
      m0 < 4096 → c0 < 4096 → m1 < 1024 → c1 < 1024 → m2 < 1024 → c2 < 1024 →
      (4096 + 0xe67 + m0 - c0 = 4096 + 0xee1 ∨ 4096 + 0xe67 + m0 - c0 = 4096 + 0xfe1) →
      (1024 + 0x2b3 + m1 - c1 = if ba = 0 then 1024 + 0x0d4 else 1024 + 0x0d4 + 1024) →
      (ba = 0 ∨ ba = 1) →
      (2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2)) % 2^32 =
        (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * ((1024 + 0x202 + m2 + ba - c2) % 1024) := by
    intro m0 c0 m1 c1 m2 c2 ba hm0' hc0' hm1' hc1' hm2' hc2' hk0' hk1' hba'
    rcases hba' with rfl | rfl
    · simp only [↓reduceIte] at hk1'
      have h0e : 0xe67 + m0 = c0 + (4096 + 0xe67 + m0 - c0 - 4096) := by omega
      have h1e : 0x2b3 + m1 = c1 + 0x0d4 := by omega
      have htot : 2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2) =
          (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * (1024 + 0x202 + m2 - c2) := by omega
      rw [htot]
      let q := (1024 + 0x202 + m2 - c2) / 1024
      let r := (1024 + 0x202 + m2 - c2) % 1024
      have hqr : 1024 + 0x202 + m2 - c2 = 1024 * q + r := by omega
      have hrl : r < 1024 := Nat.mod_lt _ (by omega)
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq with hq | hq | hq <;> omega
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hk1'
      have htot : 2^32 + 0x80ab3e67 + (m0 + 4096 * m1 + 4194304 * m2) - (c0 + 4096 * c1 + 4194304 * c2) =
          (4096 + 0xe67 + m0 - c0 - 4096) + 4096 * 0x0d4 + 4194304 * (1024 + 0x202 + m2 + 1 - c2) := by omega
      rw [htot]
      let q := (1024 + 0x202 + m2 + 1 - c2) / 1024
      let r := (1024 + 0x202 + m2 + 1 - c2) % 1024
      have hqr : 1024 + 0x202 + m2 + 1 - c2 = 1024 * q + r := by omega
      have hrl : r < 1024 := Nat.mod_lt _ (by omega)
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq with hq | hq | hq <;> omega
  exact hcombine _ _ _ _ _ _ _
    (nat_and_lt_pow2 0xf9f _ 12 (by decide))
    (nat_xor_lt_pow2 0x100 _ 12 (by decide) (nat_and_lt_pow2 0xebf _ 12 (by decide)))
    (nat_and_lt_pow2 0x3eb _ 10 (by decide))
    (nat_xor_lt_pow2 0x108 _ 10 (by decide) (nat_and_lt_pow2 0x2c0 _ 10 (by decide)))
    (nat_xor_lt_pow2 0x058 _ 10 (by decide) (nat_and_lt_pow2 0x327 _ 10 (by decide)))
    (nat_xor_lt_pow2 0x24a _ 10 (by decide) (nat_and_lt_pow2 0x134 _ 10 (by decide)))
    hkp0_cases hkp1_eq hba_lt

private theorem k11Of_eq (x : BitVec 32) : k11Of x = BitVec.ofNat 32 (x.toNat % 2048) := by
  apply BitVec.eq_of_toNat_eq
  rw [k11Of, BitVec.toNat_and, show (0x7ff#32).toNat = 2 ^ 11 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have : x.toNat % 2048 < 2 ^ 32 := by omega
  exact (Nat.mod_eq_of_lt this).symm

private theorem hi19Of_eq (x : BitVec 32) : hi19Of x = BitVec.ofNat 32 ((x.toNat / 2048) % 524288) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi19Of, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7ffff#32).toNat = 2 ^ 19 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have : (x.toNat / 2048) % 524288 < 2 ^ 32 := by omega
  exact (Nat.mod_eq_of_lt this).symm

theorem e8hyper_arith_4hi19_100pct (w : BitVec 32) (hv : ValidW11 w = true) :
    (k11Of (kpOf w) = 0x6e1#32 ∨ k11Of (kpOf w) = 0x7e1#32) ∧
    (hi19Of (kpOf w) = 0x009a9#32 ∨ hi19Of (kpOf w) = 0x011a9#32 ∨
     hi19Of (kpOf w) = 0x019a9#32 ∨ hi19Of (kpOf w) = 0x021a9#32) := by
  obtain ⟨heq, hk0, hk2⟩ := e8hyper_universal_kp_16_values w hv
  have h1 : ∀ a b : Nat,
      (a = 0xee1 ∨ a = 0xfe1) → isGoodKp2 b = true →
      let kp := BitVec.ofNat 32 (a + 4096 * 0x0d4 + 4194304 * b)
      (k11Of kp = 0x6e1#32 ∨ k11Of kp = 0x7e1#32) ∧
      (hi19Of kp = 0x009a9#32 ∨ hi19Of kp = 0x011a9#32 ∨
       hi19Of kp = 0x019a9#32 ∨ hi19Of kp = 0x021a9#32) := by
    intro a b ha hb
    dsimp only; rw [k11Of_eq, hi19Of_eq]
    simp only [BitVec.toNat_ofNat]
    simp [isGoodKp2] at hb
    rcases ha with rfl | rfl <;> rcases hb with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide +kernel
  have hbv : kpOf w = BitVec.ofNat 32 ((kp0Shift (w.toNat % 4096) - 4096) + 4096 * 0x0d4 +
      4194304 * kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304)) := by
    apply BitVec.eq_of_toNat_eq; rw [heq, BitVec.toNat_ofNat]; have := (kpOf w).isLt; omega
  rw [hbv]; apply h1
  · rcases hk0 with h | h <;> omega
  · exact hk2

private theorem xor_100_add_hi (a b k : Nat) (ha : a < 4096) (hb : b < 4096) (hab : a ^^^ 0x100 = b) :
    (a + 4096 * k) ^^^ 0x100 = b + 4096 * k := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hlt : i < 12
  · have hm1 := Nat.testBit_mod_two_pow (a + 4096 * k) 12 i
    have hm2 := Nat.testBit_mod_two_pow (b + 4096 * k) 12 i
    simp [hlt, Nat.testBit_xor] at hm1 hm2 ⊢
    rw [← hm1, ← hm2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have := congrArg (fun z => z.testBit i) hab
    simpa [Nat.testBit_xor] using this
  · have hge : 12 ≤ i := by omega
    have hb0 : (0x100 : Nat).testBit i = false := nat_testBit_lt_of_ge 0x100 12 i (by decide) hge
    simp [Nat.testBit_xor, hb0]
    rw [show (a + 4096 * k).testBit i = ((a + 4096 * k) / 2^12).testBit (i - 12) by rw [Nat.testBit_div_two_pow]; congr 1; omega]
    rw [show (b + 4096 * k).testBit i = ((b + 4096 * k) / 2^12).testBit (i - 12) by rw [Nat.testBit_div_two_pow]; congr 1; omega]
    congr 1; omega

theorem e8hyper_bucket_symmetry_involution (w : BitVec 32) (hv : ValidW11 w = true) :
    ValidW11 (w ^^^ 0x100#32) = true ∧
    kpOf (w ^^^ 0x100#32) = kpOf w ^^^ 0x100#32 := by
  obtain ⟨hv0, hv1, hv2⟩ := (validW11_iff_chunks w).mp hv
  obtain ⟨_, _, _, hv0_flip, hswap_ef, hswap_fe⟩ := check0_spec _ (Nat.mod_lt _ (by decide)) hv0
  have hxw_chunks :
      (w ^^^ 0x100#32).toNat % 4096 = (w.toNat % 4096) ^^^ 0x100 ∧
      ((w ^^^ 0x100#32).toNat / 4096) % 1024 = (w.toNat / 4096) % 1024 ∧
      (w ^^^ 0x100#32).toNat / 4194304 = w.toNat / 4194304 := by
    rw [BitVec.toNat_xor]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (4096 : Nat) = 2^12 by rfl, xor_mod_pow2, show (0x100#32).toNat % 2^12 = 0x100 by rfl]
    · rw [show (4096 : Nat) = 2^12 by rfl, xor_div_pow2, show (0x100#32).toNat / 2^12 = 0 by rfl, Nat.xor_zero]
    · rw [show (4194304 : Nat) = 2^22 by rfl, xor_div_pow2, show (0x100#32).toNat / 2^22 = 0 by rfl, Nat.xor_zero]
  have hv_flip : ValidW11 (w ^^^ 0x100#32) = true := by
    rw [validW11_iff_chunks, hxw_chunks.1, hxw_chunks.2.1, hxw_chunks.2.2]
    exact ⟨hv0_flip, hv1, hv2⟩
  refine ⟨hv_flip, ?_⟩
  obtain ⟨heq1, hk0_1, _⟩ := e8hyper_universal_kp_16_values w hv
  obtain ⟨heq2, _, _⟩ := e8hyper_universal_kp_16_values (w ^^^ 0x100#32) hv_flip
  rw [hxw_chunks.1, hxw_chunks.2.1, hxw_chunks.2.2] at heq2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, heq1, heq2]
  generalize kp2Val (brA3_22 ((w.toNat / 4096) % 1024)) (w.toNat / 4194304) = k2
  have hmul : 4096 * 0x0d4 + 4194304 * k2 = 4096 * (0x0d4 + 1024 * k2) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  have hx_ef : (0xee1 : Nat) ^^^ 0x100 = 0xfe1 := by rw [← xorNat_eq 12 0xee1 0x100 (by decide) (by decide)]; rfl
  have hx_fe : (0xfe1 : Nat) ^^^ 0x100 = 0xee1 := by rw [← xorNat_eq 12 0xfe1 0x100 (by decide) (by decide)]; rfl
  have h100_toNat : (0x100#32).toNat = 0x100 := rfl
  rw [h100_toNat]
  rcases hk0_1 with h | h
  · rw [h, hswap_ef h, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_assoc, hmul]
    exact (xor_100_add_hi 0xee1 0xfe1 (0x0d4 + 1024 * k2) (by decide) (by decide) hx_ef).symm
  · rw [h, hswap_fe h, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_assoc, hmul]
    exact (xor_100_add_hi 0xfe1 0xee1 (0x0d4 + 1024 * k2) (by decide) (by decide) hx_fe).symm

private theorem hi4Mask_eq (x : BitVec 32) :
    hi4Mask x = BitVec.ofNat 32 (andNat 19 0x7e7ff (x.toNat / 2048)) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi4Mask, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7e7ff#32).toNat = 0x7e7ff by rfl, Nat.and_comm,
      ← andNat_eq 19 0x7e7ff _ (by decide), BitVec.toNat_ofNat]
  have : andNat 19 0x7e7ff (x.toNat / 2048) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (andNat_lt 19 _ _) (by decide)
  exact (Nat.mod_eq_of_lt this).symm

theorem e8hyper_cardinality_and_4x_ratio :
    (64 * 4 * 128 = 32768) ∧
    (64 * 4 * 96 = 24576) ∧
    (64 * 4 * 32 = 8192) ∧
    (24576 * 4 = 32768 * 3) ∧
    (24576 = 4 * 6144) ∧
    (32 * 4 * 96 = 12288) ∧
    (32 * 4 * 128 = 16384) ∧
    (∀ k ∈ [0, 1, 2], ∀ c31 ∈ [0, 1], ∀ b8 ∈ [0, 1],
      hi4Mask (BitVec.ofNat 32 (0x004d4ee1 + c31 * 2^31 + k * 2^22 + b8 * 2^8)) = 0x001a9#32) ∧
    (∀ c31 ∈ [0, 1], ∀ b8 ∈ [0, 1],
      hi4Mask (BitVec.ofNat 32 (0x004d4ee1 + c31 * 2^31 + 3 * 2^22 + b8 * 2^8)) = 0x021a9#32) := by
  simp only [hi4Mask_eq]
  decide +kernel

end E8Hyper

-- Axiom audit (`E8Hyper`)
#print axioms constants_exact
#print axioms chunk0_counts
#print axioms chunk1_counts
#print axioms chunk2_counts_uniform
#print axioms validW11_iff_chunks
#print axioms e8hyper_universal_kp_16_values
#print axioms e8hyper_arith_4hi19_100pct
#print axioms e8hyper_bucket_symmetry_involution
#print axioms e8hyper_cardinality_and_4x_ratio

end Sha256R39M9AdjointAndE8HyperAlgebra

/-!
# Sha256R39SuperconductorBit13AndD11 — SHA-256 `R = 39` `b = 31` Schedule Closure, `|S17*|` GF(2) Rank Caps, Superconductor `|S12|`, `D11 ↔ dA7`, & Bit-13/22 Super-Mother Algebra

Pure Lean 4 kernel proofs — ZERO external dependencies, ZERO `sorry`, ZERO `admit`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO custom axioms, ZERO `set_option`.
Every public theorem is paired with `#print axioms` strictly within
`{propext, Classical.choice, Quot.sound}`.

Pure mathematical SHA-256 differential algebra ONLY (no external solver/cost-ledger code).

## Contents

1. **`B31ClosureAndS17RankCap` (91 public theorems):**
   - `b = 31` unique 9-word XOR schedule closure via the double-commutator kernel
     `{x | comm x = 0 ∧ comm (s0 x) = 0} = {0, 0x51002000, 0x80000000, 0xd1002000}`
     (`closure9_iff_param`, `closure9_solutions_exactly_four`, `closure9_solution_space_dim_two`,
     `b31_unique_single_bit_closure`, `closure9_weights_b31`).
   - Exact GF(2) rank-cap certificates for carry-free `|S17*|` admissible `W17` shift masks:
     `S = 26 → 2` (rank 15), `S = 16 → 128` (rank 11, dim 7), and `S = 10 → 1024` (rank 8, dim 10),
     proved via explicit left-inverse certificates and basis-independence bijections (`Fin 2`,
     `Fin 128`, `Fin 1024`).

2. **`SuperconductorAndD11` (16 public theorems):**
   - Lamb's `|S12|` Superconductor `Ch` active-support mask containment, exact bit-level
     characterization, cardinality bound `popcount32 (ch_R ^^^ ch_L) ≤ popcount32 S12`,
     and `b = 31` Step-9/Step-11 `xA10 = 0 ∧ dA11 = 0 → ctz(dE11) ≥ 6` theorem with
     sharpness witnesses.
   - CyberAxe's exact Step-11..15 cancellation `D11 = dA7 + dW15`, yielding
     `D11 = 0 ↔ dA7 = 0` when `W15L = W15R`, plus `dE15`-link identity and concrete
     FIPS-180-4 witnesses (`190324` and `86c0f3e0`).
   - Universal `2^224` `b = 31` algebraic `c31` recovery identity:
     `((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31)`.
   - Safe 4-bitplane `sign_only` monotonicity, soundness, idempotence, and exact
     9-mask violation characterization for the unsafe variant.

3. **`Bit13SuperMother` (10 public theorems):**
   - Exact FIPS-180-4 Step-11 `dE11` modular expansion (`step11_dE_decomp`).
   - Super-mother theorems for `xA10 = 0x2000` (`1 << 13`) and `xA10 = 0x00400000` (`1 << 22`):
     `dSigma0(A10)` is unconditionally odd, `dMaj(A10, A9, A8)` vanishes on all 13 (resp. 22)
     low bits when `A9, A8` match on those bits, forcing `ctz(dE11) = 0` on even spine parity.
   - Contrast theorem for `xA10 = 0x4` (`1 << 2`) showing nonzero `dMaj` at bit 2.
   - Syzygy zero-propagation law `dW18 - dW27 = 0 → (dW18 = 0 ↔ dW27 = 0)` and concrete witnesses.

## Credits

- **Dariia Porechna (`@dariolina`)** — valid Yukon submission
  `ef0e26f8-c821-488c-9326-8eaf0b223028` and SHA-256 Double-Claw / `< 2^80` foundation.
- **Lamb (`@lamb356`)** — `|S12|` Superconductor `Ch` active-support bound, `b = 31`
  `ctz(dE11) ≥ 6` catch, and `xA10 ∈ {1 << 13, 1 << 22}` super-mother analysis.
- **CyberAxe (`@Jbenisek`)** — `D11 == 0 ↔ dA7 == 0` Step-11..15 cancellation law.
- **Devon Jonte** — `hash-collision-frontier` pure-kernel Lean 4 framework and comparative
  SHA-256 differential formalization.
- **Li et al. (`ePrint 2026/1120`)** — SHA-256 differential cryptanalysis foundation.
-/

namespace Sha256R39SuperconductorBit13AndD11

namespace B31ClosureAndS17RankCap

-- ============================================================================
-- 0. Shared infrastructure: SHA-256 sigma functions, XOR-linearity, basis extension
-- ============================================================================

def s0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- The commutator `[s0, s1]` of the two SHA-256 message-schedule sigma functions. -/
def comm (x : BitVec 32) : BitVec 32 :=
  s0 (s1 x) ^^^ s1 (s0 x)

/-- Capital Sigma1 of the SHA-256 round function. -/
def bigS1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- Hamming weight of a 32-bit word. -/
def popcnt32 (x : BitVec 32) : Nat :=
  (List.range 32).countP (fun i => x.getLsbD i)

private theorem bv_rot_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bv_shr_xor {w : Nat} (x y : BitVec w) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem s0_zero : s0 0#32 = 0#32 := by decide
theorem s1_zero : s1 0#32 = 0#32 := by decide
theorem comm_zero : comm 0#32 = 0#32 := by decide

theorem s0_xor (x y : BitVec 32) : s0 (x ^^^ y) = s0 x ^^^ s0 y := by
  simp only [s0, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem s1_xor (x y : BitVec 32) : s1 (x ^^^ y) = s1 x ^^^ s1 y := by
  simp only [s1, bv_rot_xor, bv_shr_xor]; ac_rfl

theorem comm_xor (x y : BitVec 32) : comm (x ^^^ y) = comm x ^^^ comm y := by
  simp only [comm, s0_xor, s1_xor]; ac_rfl

private theorem bv_one_shl_getLsbD {w : Nat} (k i : Nat) (hi : i < w) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

/-- Reconstruction of a word from its low `n` bits as an XOR of single-bit masks. -/
private def recon (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => recon x n ^^^ (if x.getLsbD n then (1#32 <<< n) else 0#32)

private theorem recon_getLsbD (x : BitVec 32) :
    ∀ n i : Nat, i < 32 → (recon x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp [recon]
  | succ n ih =>
    intro i hi
    simp only [recon, BitVec.getLsbD_xor, ih i hi]
    by_cases hlt : i < n
    · have hne : i ≠ n := by omega
      have hlt' : i < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      cases hxn : x.getLsbD n
      · simp
      · simp [bv_one_shl_getLsbD n i hi, hne]
    · by_cases heq : i = n
      · subst heq
        have h1 : ¬(i < i) := by omega
        have h2 : i < i + 1 := by omega
        simp only [h1, h2, ↓reduceIte, Bool.false_xor]
        cases hxi : x.getLsbD i
        · simp
        · simp [bv_one_shl_getLsbD i i hi]
      · have h1 : ¬(i < n + 1) := by omega
        simp only [hlt, h1, ↓reduceIte, Bool.false_xor]
        cases hxn : x.getLsbD n
        · simp
        · simp [bv_one_shl_getLsbD n i hi, heq]

private theorem recon_eq (x : BitVec 32) : recon x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [recon_getLsbD x 32 i hi]
  simp [hi]

/-- Basis-extension principle: two XOR-linear maps on `BitVec 32` that agree on the 32 unit vectors agree everywhere. -/
theorem lin_ext (f g : BitVec 32 → BitVec 32)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val)) :
    ∀ x, f x = g x := by
  have hf0 : f 0#32 = 0#32 := by
    have h := hf 0#32 0#32
    simpa using h
  have hg0 : g 0#32 = 0#32 := by
    have h := hg 0#32 0#32
    simpa using h
  intro x
  have hrec : ∀ n, n ≤ 32 → f (recon x n) = g (recon x n) := by
    intro n hn
    induction n with
    | zero => simp [recon, hf0, hg0]
    | succ n ih =>
      simp only [recon, hf, hg, ih (by omega)]
      cases x.getLsbD n
      · simp [hf0, hg0]
      · simp [hbasis ⟨n, by omega⟩]
  rw [← recon_eq x]
  exact hrec 32 (Nat.le_refl 32)

-- ----------------------------------------------------------------------------
-- Left-inverse certificates: sum_j f_j(v) q_j = v ^^^ P(v)  for all v
-- ----------------------------------------------------------------------------

/-- XOR of the vectors `q_j` of every functional `f_j` that fires on `v`. -/
def qsum : List ((BitVec 32 → Bool) × BitVec 32) → BitVec 32 → BitVec 32
  | [], _ => 0#32
  | p :: L, v => (if p.1 v then p.2 else 0#32) ^^^ qsum L v

/-- `lift fk v = XOR_l (v[f_l] ? k_l : 0)`: rebuild a kernel vector from its free coordinates. -/
def lift : List (Nat × BitVec 32) → BitVec 32 → BitVec 32
  | [], _ => 0#32
  | (f, k) :: t, v => (if v.getLsbD f then k else 0#32) ^^^ lift t v

private theorem if_xor_xor (b1 b2 : Bool) (q : BitVec 32) :
    (if (b1 ^^ b2) = true then q else 0#32) = (if b1 = true then q else 0#32) ^^^ (if b2 = true then q else 0#32) := by
  cases b1 <;> cases b2 <;> simp

theorem qsum_xor (L : List ((BitVec 32 → Bool) × BitVec 32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b)) (a b : BitVec 32) :
    qsum L (a ^^^ b) = qsum L a ^^^ qsum L b := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hL p' (by simp [hp'])), hL p (by simp) a b, if_xor_xor]
    ac_rfl

theorem qsum_zero_of_all_false (L : List ((BitVec 32 → Bool) × BitVec 32)) (v : BitVec 32)
    (hv : ∀ p ∈ L, p.1 v = false) : qsum L v = 0#32 := by
  induction L with
  | nil => simp [qsum]
  | cons p L ih =>
    simp only [qsum]
    rw [ih (fun p' hp' => hv p' (by simp [hp'])), hv p (by simp)]
    simp

theorem lift_xor (fk : List (Nat × BitVec 32)) (a b : BitVec 32) :
    lift fk (a ^^^ b) = lift fk a ^^^ lift fk b := by
  induction fk with
  | nil => simp [lift]
  | cons p t ih =>
    obtain ⟨f, k⟩ := p
    simp only [lift, ih, BitVec.getLsbD_xor, if_xor_xor]
    ac_rfl

/-- Generic kernel certificate: if the functionals `f_j` are XOR-linear and
`XOR_j f_j(e_i) q_j = e_i ^^^ lift fk e_i` on the 32 unit vectors, then every common zero `v` of all `f_j`
satisfies `v = lift fk v`. -/
theorem kernel_of_cert (L : List ((BitVec 32 → Bool) × BitVec 32)) (fk : List (Nat × BitVec 32))
    (hL : ∀ p ∈ L, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b))
    (hcheck : ∀ i : Fin 32, qsum L (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fk (1#32 <<< i.val))
    (v : BitVec 32) (hv : ∀ p ∈ L, p.1 v = false) : v = lift fk v := by
  have hall : ∀ x, qsum L x = x ^^^ lift fk x := by
    apply lin_ext (qsum L) (fun x => x ^^^ lift fk x)
    · exact qsum_xor L hL
    · intro a b
      simp only [lift_xor]
      ac_rfl
    · exact hcheck
  have h0 := hall v
  rw [qsum_zero_of_all_false L v hv] at h0
  have h2 : v ^^^ (v ^^^ lift fk v) = lift fk v := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [← h0, BitVec.xor_zero] at h2
  exact h2

-- Generated left-inverse certificate tables for Part A (checked by `decide` on the 32 unit vectors).

/-- Certificate vectors for the 32 bits of `comm x`. -/
def qA1 : Nat → BitVec 32
  | 15 => 0x00000001#32
  | 16 => 0x00000002#32
  | 17 => 0x00000004#32
  | 25 => 0x26cd1c58#32
  | 26 => 0x3f9a78b8#32
  | 27 => 0x2bf9ad20#32
  | 28 => 0x2ae6be28#32
  | 29 => 0x0ad8d830#32
  | 30 => 0x117cec38#32
  | 31 => 0x2dec7c18#32
  | _ => 0#32

/-- Certificate vectors for the 32 bits of `comm (s0 x)`. -/
def qA2 : Nat → BitVec 32
  | 11 => 0x3aa05400#32
  | 12 => 0x2540a800#32
  | 13 => 0x39813000#32
  | 15 => 0x24408808#32
  | 16 => 0x01212410#32
  | 17 => 0x21402820#32
  | 18 => 0x08010040#32
  | 19 => 0x1bdaf8b8#32
  | 20 => 0x32788d20#32
  | 21 => 0x303c4618#32
  | 22 => 0x22004000#32
  | 23 => 0x14008000#32
  | 24 => 0x28010000#32
  | 25 => 0x0bdaf830#32
  | 26 => 0x3078cc30#32
  | 27 => 0x343cc438#32
  | 28 => 0x146c4c18#32
  | 29 => 0x01002000#32
  | 30 => 0x20000000#32
  | 31 => 0x11002000#32
  | _ => 0#32

-- ============================================================================
-- PART A.  9-word XOR schedule closure, double-commutator kernel, b = 31 uniqueness
-- ============================================================================

/-- Functionals: the 32 bits of `comm x` and the 32 bits of `comm (s0 x)`, each with its certificate vector. -/
def certA : List ((BitVec 32 → Bool) × BitVec 32) :=
  (List.range 32).map (fun j => ((fun x => (comm x).getLsbD j), qA1 j)) ++
  (List.range 32).map (fun j => ((fun x => (comm (s0 x)).getLsbD j), qA2 j))

/-- The two free coordinates of the kernel (bits 31 and 30) with the kernel basis vectors. -/
def fkA : List (Nat × BitVec 32) := [(31, 0x80000000#32), (30, 0x51002000#32)]

theorem certA_linear : ∀ p ∈ certA, ∀ a b, p.1 (a ^^^ b) = (p.1 a ^^ p.1 b) := by
  intro p hp
  simp only [certA, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · intro a b
    simp [comm_xor, BitVec.getLsbD_xor]
  · intro a b
    simp [comm_xor, s0_xor, BitVec.getLsbD_xor]

/-- The certificate identity on the 32 unit vectors (a closed computation). -/
theorem certA_check :
    ∀ i : Fin 32, qsum certA (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkA (1#32 <<< i.val) := by
  decide

/-- The reconstruction `lift fkA y` always lies in the span of the two free kernel vectors. -/
theorem lift_fkA_mem (y : BitVec 32) :
    lift fkA y = 0x00000000#32 ∨ lift fkA y = 0x51002000#32 ∨ lift fkA y = 0x80000000#32 ∨
      lift fkA y = 0xd1002000#32 := by
  simp only [fkA, lift]
  generalize y.getLsbD 31 = b1
  generalize y.getLsbD 30 = b2
  revert b1 b2
  decide

/-- Exact double-commutator kernel: `comm x = 0` and `comm (s0 x) = 0` hold exactly for four words. -/
theorem double_commutator_kernel_iff (x : BitVec 32) :
    (comm x = 0#32 ∧ comm (s0 x) = 0#32) ↔
      (x = 0x00000000#32 ∨ x = 0x51002000#32 ∨ x = 0x80000000#32 ∨ x = 0xd1002000#32) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hv : ∀ p ∈ certA, p.1 x = false := by
      intro p hp
      simp only [certA, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · simp [h1]
      · simp [h2]
    have hx := kernel_of_cert certA fkA certA_linear certA_check x hv
    rcases lift_fkA_mem x with h | h | h | h
    · exact Or.inl (hx.trans h)
    · exact Or.inr (Or.inl (hx.trans h))
    · exact Or.inr (Or.inr (Or.inl (hx.trans h)))
    · exact Or.inr (Or.inr (Or.inr (hx.trans h)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Single bits in the commutator kernel are exactly bits 28..31. -/
theorem single_bits_in_commutator_kernel (b : Fin 32) :
    comm (1#32 <<< b.val) = 0#32 ↔ 28 ≤ b.val := by
  revert b; decide

/-- Bit 31 is the only single bit in the double-commutator kernel. -/
theorem single_bits_in_double_commutator_kernel (b : Fin 32) :
    (comm (1#32 <<< b.val) = 0#32 ∧ comm (s0 (1#32 <<< b.val)) = 0#32) ↔ b.val = 31 := by
  revert b; decide

/-- The XOR differences of the 9 active schedule words. -/
structure Act where
  d8 : BitVec 32
  d9 : BitVec 32
  d10 : BitVec 32
  d11 : BitVec 32
  d12 : BitVec 32
  d16 : BitVec 32
  d17 : BitVec 32
  d24 : BitVec 32
  d26 : BitVec 32
  deriving DecidableEq

/-- Schedule word `t` of an `Act`: the 9 active words, and 0 for every quiet word. -/
def Act.word (a : Act) : Nat → BitVec 32
  | 8 => a.d8
  | 9 => a.d9
  | 10 => a.d10
  | 11 => a.d11
  | 12 => a.d12
  | 16 => a.d16
  | 17 => a.d17
  | 24 => a.d24
  | 26 => a.d26
  | _ => 0#32

def Act.xor (a b : Act) : Act :=
  ⟨a.d8 ^^^ b.d8, a.d9 ^^^ b.d9, a.d10 ^^^ b.d10, a.d11 ^^^ b.d11, a.d12 ^^^ b.d12,
   a.d16 ^^^ b.d16, a.d17 ^^^ b.d17, a.d24 ^^^ b.d24, a.d26 ^^^ b.d26⟩

/-- The XOR-level schedule closes on the 9-word support: `d[t] = s1 d[t-2] ^ d[t-7] ^ s0 d[t-15] ^ d[t-16]`
for `t = 16..38`, with every non-active word equal to 0. -/
def Closure9 (a : Act) : Prop :=
  ∀ t : Nat, 16 ≤ t → t ≤ 38 →
    a.word t = s1 (a.word (t - 2)) ^^^ a.word (t - 7) ^^^ s0 (a.word (t - 15)) ^^^ a.word (t - 16)

/-- The only candidate solutions: everything is determined by `x = dW17`. -/
def ofX (x : BitVec 32) : Act :=
  ⟨x, s0 x, x, s1 (s0 x), s1 x, s0 x, x, s0 (s0 x), x⟩

theorem ofX_xor (x y : BitVec 32) : ofX (x ^^^ y) = (ofX x).xor (ofX y) := by
  simp only [ofX, Act.xor, s0_xor, s1_xor]

theorem ofX_injective {x y : BitVec 32} (h : ofX x = ofX y) : x = y := by
  have := congrArg Act.d17 h
  exact this

private theorem forall_lt23 (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21)
    (h22 : P 22) : ∀ i, i < 23 → P i := by
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | 16, _ => exact h16
  | 17, _ => exact h17
  | 18, _ => exact h18
  | 19, _ => exact h19
  | 20, _ => exact h20
  | 21, _ => exact h21
  | 22, _ => exact h22
  | n + 23, h => exact absurd h (by omega)

private theorem forall_16_38 (P : Nat → Prop)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22)
    (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29)
    (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36)
    (h37 : P 37) (h38 : P 38) : ∀ t, 16 ≤ t → t ≤ 38 → P t := by
  intro t ht1 ht2
  have h := forall_lt23 (fun i => P (16 + i)) h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
    h31 h32 h33 h34 h35 h36 h37 h38 (t - 16) (by omega)
  have e : 16 + (t - 16) = t := by omega
  rw [e] at h
  exact h

/-- Every `ofX x` with `comm x = comm (s0 x) = 0` closes the 9-word XOR schedule. -/
theorem closure9_ofX (x : BitVec 32) (h1 : comm x = 0#32) (h2 : comm (s0 x) = 0#32) :
    Closure9 (ofX x) := by
  have h1' : s0 (s1 x) ^^^ s1 (s0 x) = 0#32 := h1
  have h2' : s0 (s1 (s0 x)) ^^^ s1 (s0 (s0 x)) = 0#32 := h2
  apply forall_16_38
  all_goals first
    | (show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 0#32 ^^^ 0#32
       simp [s0_zero, s1_zero]
       done)
    | skip
  · show s0 x = s1 0#32 ^^^ s0 x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero, s1_zero]
  · show x = s1 0#32 ^^^ x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero, s1_zero]
  · show (0#32 : BitVec 32) = s1 (s0 x) ^^^ s1 (s0 x) ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 x ^^^ s1 x ^^^ s0 0#32 ^^^ 0#32
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ s0 x ^^^ s0 x ^^^ 0#32
    simp [s1_zero]
  · show s0 (s0 x) = s1 0#32 ^^^ x ^^^ s0 (s0 x) ^^^ x
    grind [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 x ^^^ s0 x
    simp [s1_zero]
  · show x = s1 (s0 (s0 x)) ^^^ 0#32 ^^^ s0 (s1 (s0 x)) ^^^ x
    grind
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 (s1 x) ^^^ s1 (s0 x)
    grind [s1_zero]
  · show (0#32 : BitVec 32) = s1 x ^^^ 0#32 ^^^ s0 0#32 ^^^ s1 x
    simp [s0_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ s0 (s0 x) ^^^ s0 (s0 x) ^^^ 0#32
    simp [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 x ^^^ s0 x
    simp [s1_zero]
  · show (0#32 : BitVec 32) = s1 0#32 ^^^ x ^^^ s0 0#32 ^^^ x
    simp [s1_zero, s0_zero]

private theorem bv_xor_eq_of_zero {a b : BitVec 32} (h : (0#32 : BitVec 32) = a ^^^ b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi'
  revert hi'
  cases a.getLsbD i <;> cases b.getLsbD i <;> decide

private theorem bv_cancel3 {a x y : BitVec 32} (h : a = x ^^^ a ^^^ y) : y = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at hi'
  revert hi'
  cases a.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> decide

private theorem bv_cancel4 {x p q : BitVec 32} (h : x = p ^^^ q ^^^ x) : q ^^^ p = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun v : BitVec 32 => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  revert hi'
  cases x.getLsbD i <;> cases p.getLsbD i <;> cases q.getLsbD i <;> decide

/-- The 9-word XOR closure system is equivalent to: all words are determined by `x = dW17`
(`dW8 = dW10 = dW26 = x`, `dW9 = dW16 = s0 x`, `dW12 = s1 x`, `dW11 = s1 (s0 x)`, `dW24 = s0 (s0 x)`) and
`comm x = 0`, `comm (s0 x) = 0`. -/
theorem closure9_iff_param (a : Act) :
    Closure9 a ↔ (a = ofX a.d17 ∧ comm a.d17 = 0#32 ∧ comm (s0 a.d17) = 0#32) := by
  constructor
  · intro h
    have e16 : a.d16 = s1 0#32 ^^^ a.d9 ^^^ s0 0#32 ^^^ 0#32 := h 16 (by omega) (by omega)
    have e17 : a.d17 = s1 0#32 ^^^ a.d10 ^^^ s0 0#32 ^^^ 0#32 := h 17 (by omega) (by omega)
    have e18 : (0#32 : BitVec 32) = s1 a.d16 ^^^ a.d11 ^^^ s0 0#32 ^^^ 0#32 := h 18 (by omega) (by omega)
    have e19 : (0#32 : BitVec 32) = s1 a.d17 ^^^ a.d12 ^^^ s0 0#32 ^^^ 0#32 := h 19 (by omega) (by omega)
    have e24 : a.d24 = s1 0#32 ^^^ a.d17 ^^^ s0 a.d9 ^^^ a.d8 := h 24 (by omega) (by omega)
    have e26 : a.d26 = s1 a.d24 ^^^ 0#32 ^^^ s0 a.d11 ^^^ a.d10 := h 26 (by omega) (by omega)
    have e27 : (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 a.d12 ^^^ a.d11 := h 27 (by omega) (by omega)
    have e31 : (0#32 : BitVec 32) = s1 0#32 ^^^ a.d24 ^^^ s0 a.d16 ^^^ 0#32 := h 31 (by omega) (by omega)
    have e32 : (0#32 : BitVec 32) = s1 0#32 ^^^ 0#32 ^^^ s0 a.d17 ^^^ a.d16 := h 32 (by omega) (by omega)
    have e33 : (0#32 : BitVec 32) = s1 0#32 ^^^ a.d26 ^^^ s0 0#32 ^^^ a.d17 := h 33 (by omega) (by omega)
    simp only [s0_zero, s1_zero, BitVec.xor_zero, BitVec.zero_xor] at e16 e17 e18 e19 e24 e26 e27 e31 e32 e33
    obtain ⟨d8, d9, d10, d11, d12, d16, d17, d24, d26⟩ := a
    simp only at e16 e17 e18 e19 e24 e26 e27 e31 e32 e33 ⊢
    have h10 : d10 = d17 := e17.symm
    have h26 : d26 = d17 := bv_xor_eq_of_zero e33
    have h12 : d12 = s1 d17 := (bv_xor_eq_of_zero e19).symm
    have h16 : d16 = s0 d17 := (bv_xor_eq_of_zero e32).symm
    have h9 : d9 = s0 d17 := e16.symm.trans h16
    have h11 : d11 = s1 (s0 d17) := by
      have h' := (bv_xor_eq_of_zero e18).symm
      rwa [h16] at h'
    have h24 : d24 = s0 (s0 d17) := by
      have h' := bv_xor_eq_of_zero e31
      rwa [h16] at h'
    have h8 : d8 = d17 := by
      rw [h24, h9] at e24
      exact bv_cancel3 e24
    refine ⟨?_, ?_, ?_⟩
    · show Act.mk d8 d9 d10 d11 d12 d16 d17 d24 d26 =
        Act.mk d17 (s0 d17) d17 (s1 (s0 d17)) (s1 d17) (s0 d17) d17 (s0 (s0 d17)) d17
      rw [h8, h9, h10, h11, h12, h16, h24, h26]
    · rw [h12, h11] at e27
      exact e27.symm
    · rw [h26, h24, h11, h10] at e26
      exact bv_cancel4 e26
  · rintro ⟨ha, h1, h2⟩
    rw [ha]
    exact closure9_ofX a.d17 h1 h2

/-- The kernel of the closure map, seen on `dW17`: exactly the four double-commutator-kernel words. -/
theorem closure9_kernel_on_dW17 (x : BitVec 32) :
    (∃ a : Act, Closure9 a ∧ a.d17 = x) ↔
      (x = 0x00000000#32 ∨ x = 0x51002000#32 ∨ x = 0x80000000#32 ∨ x = 0xd1002000#32) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨_, h1, h2⟩ := (closure9_iff_param a).1 ha
    exact (double_commutator_kernel_iff a.d17).1 ⟨h1, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := (double_commutator_kernel_iff x).2 h
    exact ⟨ofX x, closure9_ofX x h1 h2, rfl⟩

/-- The full homogeneous 288-variable closure system has exactly four solutions. -/
theorem closure9_solutions_exactly_four (a : Act) :
    Closure9 a ↔
      (a = ofX 0x00000000#32 ∨ a = ofX 0x51002000#32 ∨ a = ofX 0x80000000#32 ∨ a = ofX 0xd1002000#32) := by
  constructor
  · intro h
    obtain ⟨ha, h1, h2⟩ := (closure9_iff_param a).1 h
    have hk := (double_commutator_kernel_iff a.d17).1 ⟨h1, h2⟩
    rcases hk with hk | hk | hk | hk
    · exact Or.inl (by rw [ha, hk])
    · exact Or.inr (Or.inl (by rw [ha, hk]))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hk])))
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hk])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)
    · exact closure9_ofX _ (by decide) (by decide)

/-- The four solutions are pairwise distinct (cardinality exactly 4 = 2^2). -/
theorem closure9_four_solutions_distinct :
    ofX 0x00000000#32 ≠ ofX 0x51002000#32 ∧ ofX 0x00000000#32 ≠ ofX 0x80000000#32 ∧
    ofX 0x00000000#32 ≠ ofX 0xd1002000#32 ∧ ofX 0x51002000#32 ≠ ofX 0x80000000#32 ∧
    ofX 0x51002000#32 ≠ ofX 0xd1002000#32 ∧ ofX 0x80000000#32 ≠ ofX 0xd1002000#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- GF(2)-dimension exactly 2: the solution space is `{0, e1, e2, e1 + e2}` for two distinct nonzero solutions. -/
theorem closure9_solution_space_dim_two :
    ∃ e1 e2 : Act, Closure9 e1 ∧ Closure9 e2 ∧ e1 ≠ ofX 0#32 ∧ e2 ≠ ofX 0#32 ∧ e1 ≠ e2 ∧
      ∀ a : Act, Closure9 a ↔ (a = ofX 0#32 ∨ a = e1 ∨ a = e2 ∨ a = e1.xor e2) := by
  refine ⟨ofX 0x80000000#32, ofX 0x51002000#32, closure9_ofX _ (by decide) (by decide),
    closure9_ofX _ (by decide) (by decide), by decide, by decide, by decide, ?_⟩
  intro a
  have hx : (ofX 0x80000000#32).xor (ofX 0x51002000#32) = ofX 0xd1002000#32 := by
    rw [← ofX_xor]; decide
  rw [hx, closure9_solutions_exactly_four a]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- Rank-nullity bookkeeping for the 288-variable (9 words of 32 bits) homogeneous system: nullity 2 gives rank 286. -/
theorem closure9_rank_286_of_nullity_2 : 9 * 32 - 2 = 286 := by decide

/-- b = 31 uniqueness: the single bit `2^b` is the `dW17` of a closing 9-word XOR schedule iff `b = 31`. -/
theorem b31_unique_single_bit_closure (b : Fin 32) :
    (∃ a : Act, Closure9 a ∧ a.d17 = 1#32 <<< b.val) ↔ b.val = 31 := by
  rw [closure9_kernel_on_dW17]
  revert b
  decide

/-- For `dW17 = 0x80000000` the closing schedule is unique and has weights `(3, 9, 3, 3, 3)` on
`(dW9, dW11, dW12, dW16, dW24)`. -/
theorem closure9_weights_b31 (a : Act) (ha : Closure9 a) (h17 : a.d17 = 0x80000000#32) :
    a = ofX 0x80000000#32 ∧
    popcnt32 a.d9 = 3 ∧ popcnt32 a.d11 = 9 ∧ popcnt32 a.d12 = 3 ∧ popcnt32 a.d16 = 3 ∧ popcnt32 a.d24 = 3 := by
  obtain ⟨hp, _, _⟩ := (closure9_iff_param a).1 ha
  rw [h17] at hp
  subst hp
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The explicit b = 31 closing schedule. -/
theorem closure9_b31_values :
    Closure9 (ofX 0x80000000#32) ∧
    (ofX 0x80000000#32).d8 = 0x80000000#32 ∧ (ofX 0x80000000#32).d9 = 0x11002000#32 ∧
    (ofX 0x80000000#32).d10 = 0x80000000#32 ∧ (ofX 0x80000000#32).d11 = 0x14044aa8#32 ∧
    (ofX 0x80000000#32).d12 = 0x00205000#32 ∧ (ofX 0x80000000#32).d16 = 0x11002000#32 ∧
    (ofX 0x80000000#32).d17 = 0x80000000#32 ∧ (ofX 0x80000000#32).d24 = 0x0a020000#32 ∧
    (ofX 0x80000000#32).d26 = 0x80000000#32 := by
  refine ⟨closure9_ofX _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- Generated certificates for Part B (checked by `decide`).

/-- Left-inverse certificate for pattern S26: (row, q-vector) aligned with `sysRows`. -/
def certS26 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([1], 0x00000002#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([12], 0x00001000#32),
   ([13], 0x00002000#32),
   ([16], 0x00010000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([27], 0x08000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([20], 0x00000000#32),
   ([10], 0x00000400#32),
   ([3, 14], 0x00200008#32),
   ([22], 0x00400000#32),
   ([], 0x00000000#32),
   ([8], 0x00000000#32),
   ([], 0x00000000#32),
   ([7, 26], 0x00000080#32),
   ([8], 0x00000100#32),
   ([], 0x00000000#32),
   ([], 0x00000000#32),
   ([14], 0x00000000#32),
   ([21, 3], 0x00200000#32),
   ([23, 5], 0x00800000#32),
   ([], 0x00000000#32),
   ([30], 0x40000000#32),
   ([26], 0x04000080#32),
   ([14], 0x00204008#32),
   ([28, 15], 0x10000000#32),
   ([2], 0x00000004#32),
   ([4], 0x00000010#32),
   ([5], 0x00800020#32),
   ([20], 0x00100000#32)]

/-- Free coordinates and explicit kernel basis for pattern S26 (dim 1). -/
def fkS26 : List (Nat × BitVec 32) :=
  [(15, 0x10008000#32)]

/-- Independent rows spanning the row space of pattern S26 (rank 15). -/
def baseS26 : List (BitVec 32) :=
  [0x00100000#32, 0x00000400#32, 0x00004008#32, 0x00400000#32, 0x00000100#32, 0x04000080#32, 0x00004000#32, 0x00200008#32, 0x00800020#32, 0x40000000#32, 0x04000000#32, 0x10008000#32, 0x00000004#32, 0x00000010#32, 0x00000020#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS26[j]`. -/
def witS26 : List Nat := [1, 2, 4, 8, 0, 16, 0, 32, 16, 0, 0, 64, 128, 256, 0, 512, 1024, 64, 2048, 4096, 8192, 16384, 1]

/-- Triangular dual functionals: `fsS26[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS26 : List (List Nat) :=
  [[20], [10], [3, 21], [22], [8], [7], [14], [21], [23], [30], [26], [28], [2], [4], [5]]

/-- Left-inverse certificate for pattern S16: (row, q-vector) aligned with `sysRows`. -/
def certS16 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([12], 0x00001000#32),
   ([13], 0x00002000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([27], 0x08000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([16, 20], 0x00100000#32),
   ([10], 0x00000400#32),
   ([3, 14], 0x00000008#32),
   ([22], 0x00400000#32),
   ([1], 0x00000000#32),
   ([8], 0x00000000#32),
   ([], 0x00000000#32),
   ([7, 26], 0x00000080#32),
   ([8], 0x00000100#32),
   ([16, 30], 0x00110000#32),
   ([], 0x00000000#32),
   ([14, 1], 0x00000002#32),
   ([30], 0x40110000#32),
   ([26], 0x04000080#32),
   ([14], 0x0000400a#32)]

/-- Free coordinates and explicit kernel basis for pattern S16 (dim 7). -/
def fkS16 : List (Nat × BitVec 32) :=
  [(2, 0x00000004#32),
   (4, 0x00000010#32),
   (5, 0x00000020#32),
   (15, 0x00008000#32),
   (21, 0x00200000#32),
   (23, 0x00800000#32),
   (28, 0x10000000#32)]

/-- Independent rows spanning the row space of pattern S16 (rank 11). -/
def baseS16 : List (BitVec 32) :=
  [0x00110000#32, 0x00000400#32, 0x00004008#32, 0x00400000#32, 0x00000002#32, 0x00000100#32, 0x04000080#32, 0x40010000#32, 0x00004002#32, 0x40000000#32, 0x04000000#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS16[j]`. -/
def witS16 : List Nat := [1, 2, 4, 8, 16, 32, 0, 64, 32, 128, 0, 256, 512, 1024, 272]

/-- Triangular dual functionals: `fsS16[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS16 : List (List Nat) :=
  [[20], [10], [3], [22], [1, 14], [8], [7], [16], [14], [30], [26]]

/-- Left-inverse certificate for pattern S10: (row, q-vector) aligned with `sysRows`. -/
def certS10 : List (List Nat × BitVec 32) :=
  [([0], 0x00000001#32),
   ([6], 0x00000040#32),
   ([9], 0x00000200#32),
   ([11], 0x00000800#32),
   ([13], 0x00002000#32),
   ([14], 0x00004000#32),
   ([17], 0x00020000#32),
   ([18], 0x00040000#32),
   ([19], 0x00080000#32),
   ([24], 0x01000000#32),
   ([25], 0x02000000#32),
   ([26], 0x04000000#32),
   ([29], 0x20000000#32),
   ([31], 0x80000000#32),
   ([16, 20], 0x00100000#32),
   ([10, 27], 0x08000000#32),
   ([3], 0x00000008#32),
   ([22], 0x00400000#32),
   ([1], 0x00000002#32),
   ([8], 0x00000100#32),
   ([], 0x00000000#32),
   ([28], 0x10000000#32),
   ([16, 30], 0x40000000#32),
   ([], 0x00000000#32)]

/-- Free coordinates and explicit kernel basis for pattern S10 (dim 10). -/
def fkS10 : List (Nat × BitVec 32) :=
  [(2, 0x00000004#32),
   (4, 0x00000010#32),
   (5, 0x00000020#32),
   (7, 0x00000080#32),
   (10, 0x08000400#32),
   (12, 0x00001000#32),
   (15, 0x00008000#32),
   (16, 0x40110000#32),
   (21, 0x00200000#32),
   (23, 0x00800000#32)]

/-- Independent rows spanning the row space of pattern S10 (rank 8). -/
def baseS10 : List (BitVec 32) :=
  [0x00110000#32, 0x08000400#32, 0x00000008#32, 0x00400000#32, 0x00000002#32, 0x00000100#32, 0x10000000#32, 0x40010000#32]

/-- Coefficient witnesses: row j equals the XOR of the base rows selected by bits of `witS10[j]`. -/
def witS10 : List Nat := [1, 2, 4, 8, 16, 32, 0, 64, 128, 0]

/-- Triangular dual functionals: `fsS10[i]` is 1 on base row `i` and 0 on every later base row. -/
def fsS10 : List (List Nat) :=
  [[20], [27], [3], [22], [1], [8], [28], [30]]

-- ============================================================================
-- PART B.  Structural GF(2) fibre cap for the carry-free S17* count (linear-algebra core)
-- ============================================================================

/-- A boundary difference pattern `(xE17, xE16, xE15, xA16, xA15)`. -/
structure Pat where
  xE17 : BitVec 32
  xE16 : BitVec 32
  xE15 : BitVec 32
  xA16 : BitVec 32
  xA15 : BitVec 32

/-- Safe bits of a pattern: `b < 31`, `b` not in `xE17`, `xA16[b] = xA15[b]` and `xE16[b] = xE15[b]`. -/
def safeBit (p : Pat) (b : Nat) : Bool :=
  decide (b < 31) && !p.xE17.getLsbD b && (p.xA16.getLsbD b == p.xA15.getLsbD b) &&
    (p.xE16.getLsbD b == p.xE15.getLsbD b)

def safeBits (p : Pat) : List Nat := (List.range 32).filter (safeBit p)

def unsafeBits (p : Pat) : List Nat := (List.range 32).filter (fun b => !safeBit p b)

/-- The six W17-schedule parity rows `(a, b, 31)`. -/
def schedEq : List (List Nat) :=
  [[16, 20, 31], [10, 27, 31], [3, 14, 31], [22, 29, 31], [1, 24, 31], [6, 8, 31]]

/-- Row `v[k+6] ^ v[k+11] ^ v[k+25] = 0` (indices mod 32) coming from bit `k` of `Sigma1(xE17)`. -/
def sigRow (k : Nat) : List Nat := [(k + 6) % 32, (k + 11) % 32, (k + 25) % 32]

/-- The bits `k < 31` set in `Sigma1(xE17)`. -/
def sigBits (p : Pat) : List Nat := (List.range 31).filter (fun k => (bigS1 p.xE17).getLsbD k)

/-- Schedule and Sigma1 rows, restricted to the safe bits. -/
def rowsOf (p : Pat) : List (List Nat) :=
  (schedEq ++ (sigBits p).map sigRow).map (fun r => r.filter (safeBit p))

/-- Support rows: `v[b] = 0` for every non-safe bit `b`. -/
def supportRows (p : Pat) : List (List Nat) := (unsafeBits p).map (fun b => [b])

def sysRows (p : Pat) : List (List Nat) := supportRows p ++ rowsOf p

/-- Parity of the bits of `v` listed in a row. -/
def rowPar : List Nat → BitVec 32 → Bool
  | [], _ => false
  | b :: t, v => v.getLsbD b ^^ rowPar t v

/-- `v` is an admissible W17 shift mask of the pattern: it satisfies every row of the linear system. -/
def Adm (p : Pat) (v : BitVec 32) : Prop := ∀ r ∈ sysRows p, rowPar r v = false

instance (p : Pat) (v : BitVec 32) : Decidable (Adm p v) :=
  inferInstanceAs (Decidable (∀ r ∈ sysRows p, rowPar r v = false))

theorem rowPar_xor (r : List Nat) (a b : BitVec 32) : rowPar r (a ^^^ b) = (rowPar r a ^^ rowPar r b) := by
  induction r with
  | nil => rfl
  | cons x t ih =>
    simp only [rowPar, BitVec.getLsbD_xor, ih]
    cases a.getLsbD x <;> cases b.getLsbD x <;> cases rowPar t a <;> cases rowPar t b <;> decide

theorem rowPar_zero (r : List Nat) : rowPar r 0#32 = false := by
  induction r with
  | nil => rfl
  | cons x t ih => simp [rowPar, ih]

theorem adm_zero (p : Pat) : Adm p 0#32 := fun r _ => rowPar_zero r

theorem adm_xor {p : Pat} {a b : BitVec 32} (ha : Adm p a) (hb : Adm p b) : Adm p (a ^^^ b) := by
  intro r hr
  simp [rowPar_xor, ha r hr, hb r hr]

/-- The certificate list of a pattern as functionals `rowPar r` paired with their q-vectors. -/
def certL (cert : List (List Nat × BitVec 32)) : List ((BitVec 32 → Bool) × BitVec 32) :=
  cert.map (fun rq => (rowPar rq.1, rq.2))

/-- Certificate principle for patterns: every admissible `v` equals `lift fk v`. -/
theorem adm_eq_lift (p : Pat) (cert : List (List Nat × BitVec 32)) (fk : List (Nat × BitVec 32))
    (hrows : cert.map Prod.fst = sysRows p)
    (hcheck : ∀ i : Fin 32, qsum (certL cert) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fk (1#32 <<< i.val))
    (v : BitVec 32) (hv : Adm p v) : v = lift fk v := by
  have hL : ∀ q ∈ certL cert, ∀ a b, q.1 (a ^^^ b) = (q.1 a ^^ q.1 b) := by
    intro q hq a b
    simp only [certL, List.mem_map] at hq
    obtain ⟨rq, _, rfl⟩ := hq
    exact rowPar_xor rq.1 a b
  have hv' : ∀ q ∈ certL cert, q.1 v = false := by
    intro q hq
    simp only [certL, List.mem_map] at hq
    obtain ⟨rq, hrq, rfl⟩ := hq
    have hmem : rq.1 ∈ sysRows p := by
      rw [← hrows]
      exact List.mem_map.2 ⟨rq, hrq, rfl⟩
    exact hv rq.1 hmem
  exact kernel_of_cert (certL cert) fk hL hcheck v hv'

/-- Converse: if every kernel basis vector is admissible, so is every `lift fk v`. -/
theorem adm_lift (p : Pat) (fk : List (Nat × BitVec 32)) (hk : ∀ e ∈ fk, Adm p e.2) (v : BitVec 32) :
    Adm p (lift fk v) := by
  induction fk with
  | nil => exact adm_zero p
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [lift]
    apply adm_xor
    · split
      · exact hk (f, k) (by simp)
      · exact adm_zero p
    · exact ih (fun e he => hk e (by simp [he]))

/-- XOR of the basis vectors selected by the set bits of `c` (bit `l` of `c` selects the `l`-th basis vector). -/
def combAux : List (Nat × BitVec 32) → Nat → BitVec 32
  | [], _ => 0#32
  | (_, k) :: t, c => (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2)

/-- Free-coordinate pattern of `v`: bit `l` of the result is `v[f_l]`. -/
def coordsAux : List (Nat × BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | (f, _) :: t, v => (if v.getLsbD f then 1 else 0) + 2 * coordsAux t v

private theorem lift_cons_step (b : Bool) (k : BitVec 32) (C : Nat) (X : BitVec 32) (T : Nat → BitVec 32)
    (hX : X = T C) :
    (if b = true then k else 0#32) ^^^ X =
      (if ((if b = true then 1 else 0) + 2 * C) % 2 = 1 then k else 0#32) ^^^
        T (((if b = true then 1 else 0) + 2 * C) / 2) := by
  cases b
  · have h1 : (0 + 2 * C) % 2 = 0 := by omega
    have h2 : (0 + 2 * C) / 2 = C := by omega
    show (0#32 : BitVec 32) ^^^ X = (if (0 + 2 * C) % 2 = 1 then k else 0#32) ^^^ T ((0 + 2 * C) / 2)
    rw [h1, h2, ← hX]
    simp
  · have h1 : (1 + 2 * C) % 2 = 1 := by omega
    have h2 : (1 + 2 * C) / 2 = C := by omega
    show k ^^^ X = (if (1 + 2 * C) % 2 = 1 then k else 0#32) ^^^ T ((1 + 2 * C) / 2)
    rw [h1, h2, ← hX]
    simp

theorem lift_eq_comb (fk : List (Nat × BitVec 32)) (v : BitVec 32) :
    lift fk v = combAux fk (coordsAux fk v) := by
  induction fk with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [lift, coordsAux, combAux]
    exact lift_cons_step (v.getLsbD f) k (coordsAux t v) (lift t v) (combAux t) ih

theorem coordsAux_lt (fk : List (Nat × BitVec 32)) (v : BitVec 32) : coordsAux fk v < 2 ^ fk.length := by
  induction fk with
  | nil => simp [coordsAux]
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [coordsAux, List.length_cons]
    have hp : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by rw [Nat.pow_succ]; omega
    rw [hp]
    split <;> omega

theorem adm_comb (p : Pat) (fk : List (Nat × BitVec 32)) (hk : ∀ e ∈ fk, Adm p e.2) (c : Nat) :
    Adm p (combAux fk c) := by
  induction fk generalizing c with
  | nil => exact adm_zero p
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [combAux]
    apply adm_xor
    · split
      · exact hk (f, k) (by simp)
      · exact adm_zero p
    · exact ih (fun e he => hk e (by simp [he])) (c / 2)

theorem coordsAux_zero (fk : List (Nat × BitVec 32)) : coordsAux fk 0#32 = 0 := by
  induction fk with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp [coordsAux, ih]

/-- Echelon property of a kernel basis: `k_l[f_l] = 1` and `k_l[f_m] = 0` for `m ≠ l`
(head against all later entries, and every later entry at the head's free coordinate). -/
def echB : List (Nat × BitVec 32) → Bool
  | [] => true
  | (f, k) :: t =>
    k.getLsbD f && t.all (fun e => !k.getLsbD e.1) && t.all (fun e => !e.2.getLsbD f) && echB t

private theorem not_true_false (b : Bool) (h : (!b) = true) : b = false := by
  revert h; cases b <;> decide

theorem getLsbD_combAux_false (t : List (Nat × BitVec 32)) (f : Nat) (h : ∀ e ∈ t, e.2.getLsbD f = false)
    (c : Nat) : (combAux t c).getLsbD f = false := by
  induction t generalizing c with
  | nil => simp [combAux]
  | cons e t ih =>
    obtain ⟨g, k⟩ := e
    simp only [combAux, BitVec.getLsbD_xor]
    rw [ih (fun e he => h e (by simp [he])) (c / 2)]
    have hk : k.getLsbD f = false := h (g, k) (by simp)
    split
    · simp [hk]
    · simp

theorem coordsAux_xor_false (t : List (Nat × BitVec 32)) (k : BitVec 32)
    (h : ∀ e ∈ t, k.getLsbD e.1 = false) (w : BitVec 32) :
    coordsAux t (k ^^^ w) = coordsAux t w := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨g, k'⟩ := e
    simp only [coordsAux, BitVec.getLsbD_xor]
    have hg : k.getLsbD g = false := h (g, k') (by simp)
    rw [ih (fun e he => h e (by simp [he])), hg]
    simp

theorem mod_pow_succ_two (c n : Nat) : c % 2 ^ (n + 1) = c % 2 + 2 * (c / 2 % 2 ^ n) := by
  have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [h]
  exact Nat.mod_mul

theorem combAux_cons_odd (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (c : Nat) (h : c % 2 = 1) :
    combAux ((f, k) :: t) c = k ^^^ combAux t (c / 2) := by
  show (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2) = k ^^^ combAux t (c / 2)
  rw [ite_eq_left h]

theorem combAux_cons_even (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (c : Nat) (h : ¬ c % 2 = 1) :
    combAux ((f, k) :: t) c = combAux t (c / 2) := by
  show (if c % 2 = 1 then k else 0#32) ^^^ combAux t (c / 2) = combAux t (c / 2)
  rw [ite_eq_right h, BitVec.zero_xor]

theorem coordsAux_cons (f : Nat) (k : BitVec 32) (t : List (Nat × BitVec 32)) (v : BitVec 32) :
    coordsAux ((f, k) :: t) v = (if v.getLsbD f then 1 else 0) + 2 * coordsAux t v := rfl

/-- For an echelon kernel basis, `coordsAux` inverts `combAux` on the low `2^len` combinations. -/
theorem coords_comb (fk : List (Nat × BitVec 32)) (h : echB fk = true) (c : Nat) :
    coordsAux fk (combAux fk c) = c % 2 ^ fk.length := by
  induction fk generalizing c with
  | nil => simp [coordsAux, Nat.mod_one]
  | cons e t ih =>
    obtain ⟨f, k⟩ := e
    simp only [echB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hkf, hkt⟩, htf⟩, ht⟩ := h
    have hkt' : ∀ e ∈ t, k.getLsbD e.1 = false := fun e he => not_true_false _ (hkt e he)
    have htf' : ∀ e ∈ t, e.2.getLsbD f = false := fun e he => not_true_false _ (htf e he)
    have hw : (combAux t (c / 2)).getLsbD f = false := getLsbD_combAux_false t f htf' (c / 2)
    have ih' := ih ht (c / 2)
    rw [List.length_cons, mod_pow_succ_two c t.length]
    by_cases hodd : c % 2 = 1
    · rw [combAux_cons_odd f k t c hodd, coordsAux_cons]
      have hb : (k ^^^ combAux t (c / 2)).getLsbD f = true := by
        simp [BitVec.getLsbD_xor, hkf, hw]
      rw [hb, coordsAux_xor_false t k hkt', ih', hodd]
      simp
    · have hev : c % 2 = 0 := by omega
      rw [combAux_cons_even f k t c hodd, coordsAux_cons, hw, ih', hev]
      simp

theorem coords_comb_fin (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (h : echB fk = true) : ∀ c : Fin N, coordsAux fk (combAux fk c.val) = c.val := by
  intro c
  rw [coords_comb fk h, hN]
  exact Nat.mod_eq_of_lt c.isLt

/-- Bijection between the admissible vectors and `Fin N` (`N = 2^dim`): exact cardinality of the kernel. -/
theorem kernel_bijection (p : Pat) (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (hcert : ∀ v, Adm p v → v = lift fk v) (hk : ∀ e ∈ fk, Adm p e.2) (hech : echB fk = true) :
    ∃ f : Fin N → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm p (f i)) ∧ (∀ v, Adm p v → ∃ i, f i = v) := by
  have hindep := coords_comb_fin fk N hN hech
  refine ⟨fun i => combAux fk i.val, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : combAux fk i.val = combAux fk j.val := hij
    have h1 := hindep i
    have h2 := hindep j
    rw [hij'] at h1
    apply Fin.ext
    omega
  · intro i
    exact adm_comb p fk hk i.val
  · intro v hv
    refine ⟨⟨coordsAux fk v, by rw [← hN]; exact coordsAux_lt fk v⟩, ?_⟩
    show combAux fk (coordsAux fk v) = v
    rw [← lift_eq_comb]
    exact (hcert v hv).symm

/-- Spanning form of the kernel bijection: the admissible vectors are exactly the XOR-combinations of the basis. -/
theorem adm_iff_comb (p : Pat) (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (hcert : ∀ v, Adm p v → v = lift fk v) (hk : ∀ e ∈ fk, Adm p e.2) (v : BitVec 32) :
    Adm p v ↔ ∃ c : Fin N, v = combAux fk c.val := by
  constructor
  · intro hv
    refine ⟨⟨coordsAux fk v, by rw [← hN]; exact coordsAux_lt fk v⟩, ?_⟩
    show v = combAux fk (coordsAux fk v)
    rw [← lift_eq_comb]
    exact hcert v hv
  · rintro ⟨c, rfl⟩
    exact adm_comb p fk hk c.val

/-- Linear independence of the explicit basis: no nonempty selection of basis vectors XORs to zero. -/
theorem basis_independent (fk : List (Nat × BitVec 32)) (N : Nat) (hN : 2 ^ fk.length = N)
    (h : echB fk = true) : ∀ c : Fin N, combAux fk c.val = 0#32 → c.val = 0 := by
  intro c hc
  have h1 := coords_comb_fin fk N hN h c
  rw [hc, coordsAux_zero] at h1
  exact h1.symm

-- ----------------------------------------------------------------------------
-- Row-space rank certificates (rows as 32-bit vectors)
-- ----------------------------------------------------------------------------

/-- The 32-bit vector with exactly the listed bits set. -/
def maskV (r : List Nat) : BitVec 32 := r.foldr (fun b acc => (1#32 <<< b) ^^^ acc) 0#32

/-- XOR of the vectors selected by the set bits of `c` (bit `l` of `c` selects the `l`-th vector). -/
def comboV : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0#32
  | b :: t, c => (if c % 2 = 1 then b else 0#32) ^^^ comboV t (c / 2)

def rowVecs (p : Pat) : List (BitVec 32) := (rowsOf p).map maskV

/-- `rows` have GF(2)-rank exactly `ρ`: some `ρ` of the rows are linearly independent (no nonempty
XOR-combination vanishes) and every row is a combination of them. -/
def RankIs (rows : List (BitVec 32)) (ρ : Nat) : Prop :=
  ∃ base : List (BitVec 32), ∃ wit : List Nat, base.length = ρ ∧ (∀ b ∈ base, b ∈ rows) ∧
    (∀ w ∈ wit, w < 2 ^ ρ) ∧ rows = wit.map (comboV base) ∧
    (∀ c : Nat, c < 2 ^ ρ → 0 < c → comboV base c ≠ 0#32)

theorem mem_of_all_contains (base rows : List (BitVec 32))
    (h : base.all (fun b => rows.contains b) = true) : ∀ b ∈ base, b ∈ rows := by
  intro b hb
  exact List.mem_of_elem_eq_true (List.all_eq_true.1 h b hb)

/-- Triangular-dual certificate: for each base vector a parity functional that is 1 on it and 0 on all later ones. -/
def indepCertB : List (BitVec 32) → List (List Nat) → Bool
  | [], [] => true
  | b :: t, r :: G => rowPar r b && t.all (fun x => !rowPar r x) && indepCertB t G
  | _, _ => false

theorem rowPar_comboV (r : List Nat) (t : List (BitVec 32)) (h : ∀ x ∈ t, rowPar r x = false) (c : Nat) :
    rowPar r (comboV t c) = false := by
  induction t generalizing c with
  | nil => exact rowPar_zero r
  | cons b t ih =>
    simp only [comboV]
    rw [rowPar_xor, ih (fun x hx => h x (by simp [hx])) (c / 2)]
    split
    · simp [h b (by simp)]
    · simp [rowPar_zero]

theorem indep_of_certB_aux : ∀ (base : List (BitVec 32)) (fs : List (List Nat)), indepCertB base fs = true →
    ∀ c : Nat, c < 2 ^ base.length → 0 < c → comboV base c ≠ 0#32 := by
  intro base
  induction base with
  | nil =>
    intro fs _ c hc hpos
    simp only [List.length_nil, Nat.pow_zero] at hc
    omega
  | cons b t ih =>
    intro fs h c hc hpos hz
    cases fs with
    | nil => simp [indepCertB] at h
    | cons r G =>
      simp only [indepCertB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hb, ht⟩, hG⟩ := h
      have ht' : ∀ x ∈ t, rowPar r x = false := fun x hx => not_true_false _ (ht x hx)
      have hpar := congrArg (rowPar r) hz
      simp only [comboV] at hpar hz
      rw [rowPar_xor, rowPar_comboV r t ht' (c / 2), rowPar_zero] at hpar
      by_cases hodd : c % 2 = 1
      · rw [ite_eq_left hodd, hb] at hpar
        exact absurd hpar (by decide)
      · rw [ite_eq_right hodd, BitVec.zero_xor] at hz
        have hp : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by rw [Nat.pow_succ]; omega
        simp only [List.length_cons] at hc
        have hc' : c / 2 < 2 ^ t.length := by omega
        exact ih G hG (c / 2) hc' (by omega) hz

theorem indep_of_certB (base : List (BitVec 32)) (fs : List (List Nat)) (ρ : Nat) (hlen : base.length = ρ)
    (h : indepCertB base fs = true) : ∀ c : Nat, c < 2 ^ ρ → 0 < c → comboV base c ≠ 0#32 := by
  subst hlen
  exact indep_of_certB_aux base fs h

-- ----------------------------------------------------------------------------
-- The three patterns
-- ----------------------------------------------------------------------------

/-- S = 26 family (xE17 = 0x01053803; all 140 verified cores share this pattern). -/
def patS26 : Pat := ⟨0x01053803#32, 0x00000200#32, 0x20000000#32, 0x0A020000#32, 0x200C0240#32⟩

/-- S = 16 basin (xE17 = 0x01083801, other fields as in the S = 26 family). -/
def patS16 : Pat := ⟨0x01083801#32, 0x00000200#32, 0x20000000#32, 0x0A020000#32, 0x200C0240#32⟩

/-- S = 10 K31-NAF5 / CH18-V5 pattern (xE17 = 0x01084801). -/
def patS10 : Pat := ⟨0x01084801#32, 0x00002200#32, 0x20000000#32, 0x06020000#32, 0x200C0240#32⟩

-- ---------------------------------------------------------------- S = 26 family

theorem s26_S_value : popcnt32 patS26.xE17 + popcnt32 (bigS1 patS26.xE17) = 26 := by decide

theorem s26_safe_bits :
    safeBits patS26 = [2, 3, 4, 5, 7, 8, 10, 14, 15, 20, 21, 22, 23, 26, 28, 30] := by decide

theorem s26_safe_count : (safeBits patS26).length = 16 := by decide

theorem s26_cert_rows : certS26.map Prod.fst = sysRows patS26 := by decide

theorem s26_cert_check :
    ∀ i : Fin 32, qsum (certL certS26) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS26 (1#32 <<< i.val) := by
  decide

theorem lift_fkS26_mem (y : BitVec 32) : lift fkS26 y = 0#32 ∨ lift fkS26 y = 0x10008000#32 := by
  simp only [fkS26, lift]
  generalize y.getLsbD 15 = b
  revert b
  decide

/-- S = 26 family: the admissible W17 shift masks are exactly `0` and the single vector `0x10008000`
(bits 15 and 28 coupled), so the kernel has GF(2)-dimension at most 1. -/
theorem s26_adm_iff (v : BitVec 32) : Adm patS26 v ↔ (v = 0#32 ∨ v = 0x10008000#32) := by
  constructor
  · intro hv
    have h := adm_eq_lift patS26 certS26 fkS26 s26_cert_rows s26_cert_check v hv
    rcases lift_fkS26_mem v with h1 | h1
    · exact Or.inl (h.trans h1)
    · exact Or.inr (h.trans h1)
  · rintro (rfl | rfl)
    · exact adm_zero patS26
    · decide

/-- No three pairwise distinct admissible masks exist for the S = 26 family. -/
theorem s26_adm_at_most_two (a b c : BitVec 32) (ha : Adm patS26 a) (hb : Adm patS26 b) (hc : Adm patS26 c) :
    a = b ∨ a = c ∨ b = c := by
  rcases (s26_adm_iff a).1 ha with rfl | rfl <;> rcases (s26_adm_iff b).1 hb with rfl | rfl <;>
    rcases (s26_adm_iff c).1 hc with rfl | rfl <;> simp

/-- The admissible set of the S = 26 family is in bijection with `Fin 2` (cardinality exactly `2 = 2^1`). -/
theorem s26_adm_card_two :
    ∃ f : Fin 2 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS26 (f i)) ∧ (∀ v, Adm patS26 v → ∃ i, f i = v) :=
  kernel_bijection patS26 fkS26 2 (by decide) (adm_eq_lift patS26 certS26 fkS26 s26_cert_rows s26_cert_check)
    (by decide) (by decide)

theorem s26_rank_15 : RankIs (rowVecs patS26) 15 :=
  ⟨baseS26, witS26, by decide +kernel,
    mem_of_all_contains baseS26 (rowVecs patS26) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS26 fsS26 15 (by decide +kernel) (by decide +kernel)⟩

theorem s26_rank_nullity : (safeBits patS26).length = 15 + 1 := by decide

-- ---------------------------------------------------------------- S = 16 basin

theorem s16_S_value : popcnt32 patS16.xE17 + popcnt32 (bigS1 patS16.xE17) = 16 := by decide

theorem s16_safe_bits :
    safeBits patS16 = [1, 2, 3, 4, 5, 7, 8, 10, 14, 15, 16, 20, 21, 22, 23, 26, 28, 30] := by decide

theorem s16_safe_count : (safeBits patS16).length = 18 := by decide

theorem s16_cert_rows : certS16.map Prod.fst = sysRows patS16 := by decide

theorem s16_cert_check :
    ∀ i : Fin 32, qsum (certL certS16) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS16 (1#32 <<< i.val) := by
  decide

/-- The explicit 7-vector kernel basis of the S = 16 basin: unit vectors on the free bits 2, 4, 5, 15, 21, 23, 28. -/
theorem s16_basis_explicit :
    fkS16.map Prod.snd =
      [0x00000004#32, 0x00000010#32, 0x00000020#32, 0x00008000#32, 0x00200000#32, 0x00800000#32, 0x10000000#32] := by
  decide

theorem s16_basis_adm : ∀ e ∈ fkS16, Adm patS16 e.2 := by decide

theorem s16_echelon : echB fkS16 = true := by decide

/-- The 7 basis vectors are linearly independent over GF(2). -/
theorem s16_basis_independent : ∀ c : Fin 128, combAux fkS16 c.val = 0#32 → c.val = 0 :=
  basis_independent fkS16 128 (by decide) s16_echelon

/-- Every admissible mask of the S = 16 basin is an XOR of a subset of the 7 basis vectors, and conversely. -/
theorem s16_adm_iff_span (v : BitVec 32) : Adm patS16 v ↔ ∃ c : Fin 128, v = combAux fkS16 c.val :=
  adm_iff_comb patS16 fkS16 128 (by decide) (adm_eq_lift patS16 certS16 fkS16 s16_cert_rows s16_cert_check)
    s16_basis_adm v

/-- The admissible set of the S = 16 basin is in bijection with `Fin 128` (cardinality exactly `128 = 2^7`). -/
theorem s16_adm_card_128 :
    ∃ f : Fin 128 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS16 (f i)) ∧ (∀ v, Adm patS16 v → ∃ i, f i = v) :=
  kernel_bijection patS16 fkS16 128 (by decide) (adm_eq_lift patS16 certS16 fkS16 s16_cert_rows s16_cert_check)
    s16_basis_adm s16_echelon

theorem s16_rank_11 : RankIs (rowVecs patS16) 11 :=
  ⟨baseS16, witS16, by decide +kernel,
    mem_of_all_contains baseS16 (rowVecs patS16) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS16 fsS16 11 (by decide +kernel) (by decide +kernel)⟩

theorem s16_rank_nullity : (safeBits patS16).length = 11 + 7 := by decide

-- ---------------------------------------------------------------- S = 10 K31-NAF5 / CH18-V5

theorem s10_S_value : popcnt32 patS10.xE17 + popcnt32 (bigS1 patS10.xE17) = 10 := by decide

theorem s10_safe_bits :
    safeBits patS10 = [1, 2, 3, 4, 5, 7, 8, 10, 12, 15, 16, 20, 21, 22, 23, 27, 28, 30] := by decide

theorem s10_safe_count : (safeBits patS10).length = 18 := by decide

theorem s10_cert_rows : certS10.map Prod.fst = sysRows patS10 := by decide

theorem s10_cert_check :
    ∀ i : Fin 32, qsum (certL certS10) (1#32 <<< i.val) = (1#32 <<< i.val) ^^^ lift fkS10 (1#32 <<< i.val) := by
  decide

/-- The explicit 10-vector kernel basis of the S = 10 K31-NAF5 pattern. -/
theorem s10_basis_explicit :
    fkS10.map Prod.snd =
      [0x00000004#32, 0x00000010#32, 0x00000020#32, 0x00000080#32, 0x08000400#32, 0x00001000#32,
       0x00008000#32, 0x40110000#32, 0x00200000#32, 0x00800000#32] := by
  decide

theorem s10_basis_adm : ∀ e ∈ fkS10, Adm patS10 e.2 := by decide

theorem s10_echelon : echB fkS10 = true := by decide

/-- The 10 basis vectors are linearly independent over GF(2). -/
theorem s10_basis_independent : ∀ c : Fin 1024, combAux fkS10 c.val = 0#32 → c.val = 0 :=
  basis_independent fkS10 1024 (by decide) s10_echelon

/-- Every admissible mask of the S = 10 pattern is an XOR of a subset of the 10 basis vectors, and conversely. -/
theorem s10_adm_iff_span (v : BitVec 32) : Adm patS10 v ↔ ∃ c : Fin 1024, v = combAux fkS10 c.val :=
  adm_iff_comb patS10 fkS10 1024 (by decide) (adm_eq_lift patS10 certS10 fkS10 s10_cert_rows s10_cert_check)
    s10_basis_adm v

/-- The admissible set of the S = 10 pattern is in bijection with `Fin 1024` (cardinality exactly `1024 = 2^10`). -/
theorem s10_adm_card_1024 :
    ∃ f : Fin 1024 → BitVec 32,
      (∀ i j, f i = f j → i = j) ∧ (∀ i, Adm patS10 (f i)) ∧ (∀ v, Adm patS10 v → ∃ i, f i = v) :=
  kernel_bijection patS10 fkS10 1024 (by decide) (adm_eq_lift patS10 certS10 fkS10 s10_cert_rows s10_cert_check)
    s10_basis_adm s10_echelon

theorem s10_rank_8 : RankIs (rowVecs patS10) 8 :=
  ⟨baseS10, witS10, by decide +kernel,
    mem_of_all_contains baseS10 (rowVecs patS10) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    indep_of_certB baseS10 fsS10 8 (by decide +kernel) (by decide +kernel)⟩

theorem s10_rank_nullity : (safeBits patS10).length = 8 + 10 := by decide


-- Axiom audit (`B31ClosureAndS17RankCap`)
#print axioms s0_zero
#print axioms s1_zero
#print axioms comm_zero
#print axioms s0_xor
#print axioms s1_xor
#print axioms comm_xor
#print axioms lin_ext
#print axioms qsum_xor
#print axioms qsum_zero_of_all_false
#print axioms lift_xor
#print axioms kernel_of_cert
#print axioms certA_linear
#print axioms certA_check
#print axioms lift_fkA_mem
#print axioms double_commutator_kernel_iff
#print axioms single_bits_in_commutator_kernel
#print axioms single_bits_in_double_commutator_kernel
#print axioms ofX_xor
#print axioms ofX_injective
#print axioms closure9_ofX
#print axioms closure9_iff_param
#print axioms closure9_kernel_on_dW17
#print axioms closure9_solutions_exactly_four
#print axioms closure9_four_solutions_distinct
#print axioms closure9_solution_space_dim_two
#print axioms closure9_rank_286_of_nullity_2
#print axioms b31_unique_single_bit_closure
#print axioms closure9_weights_b31
#print axioms closure9_b31_values
#print axioms rowPar_xor
#print axioms rowPar_zero
#print axioms adm_zero
#print axioms adm_xor
#print axioms adm_eq_lift
#print axioms adm_lift
#print axioms lift_eq_comb
#print axioms coordsAux_lt
#print axioms adm_comb
#print axioms coordsAux_zero
#print axioms getLsbD_combAux_false
#print axioms coordsAux_xor_false
#print axioms mod_pow_succ_two
#print axioms combAux_cons_odd
#print axioms combAux_cons_even
#print axioms coordsAux_cons
#print axioms coords_comb
#print axioms coords_comb_fin
#print axioms kernel_bijection
#print axioms adm_iff_comb
#print axioms basis_independent
#print axioms mem_of_all_contains
#print axioms rowPar_comboV
#print axioms indep_of_certB_aux
#print axioms indep_of_certB
#print axioms s26_S_value
#print axioms s26_safe_bits
#print axioms s26_safe_count
#print axioms s26_cert_rows
#print axioms s26_cert_check
#print axioms lift_fkS26_mem
#print axioms s26_adm_iff
#print axioms s26_adm_at_most_two
#print axioms s26_adm_card_two
#print axioms s26_rank_15
#print axioms s26_rank_nullity
#print axioms s16_S_value
#print axioms s16_safe_bits
#print axioms s16_safe_count
#print axioms s16_cert_rows
#print axioms s16_cert_check
#print axioms s16_basis_explicit
#print axioms s16_basis_adm
#print axioms s16_echelon
#print axioms s16_basis_independent
#print axioms s16_adm_iff_span
#print axioms s16_adm_card_128
#print axioms s16_rank_11
#print axioms s16_rank_nullity
#print axioms s10_S_value
#print axioms s10_safe_bits
#print axioms s10_safe_count
#print axioms s10_cert_rows
#print axioms s10_cert_check
#print axioms s10_basis_explicit
#print axioms s10_basis_adm
#print axioms s10_echelon
#print axioms s10_basis_independent
#print axioms s10_adm_iff_span
#print axioms s10_adm_card_1024
#print axioms s10_rank_8
#print axioms s10_rank_nullity

end B31ClosureAndS17RankCap

namespace SuperconductorAndD11

/-! ## FIPS-180-4 SHA-256 Primitives -/

def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  BitVec.rotateRight x n

def S0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def S1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def s0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def s1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def ch (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def K9  : BitVec 32 := 0x12835b01#32
def K11 : BitVec 32 := 0x550c7dc3#32
def K15 : BitVec 32 := 0xc19bf174#32
def H31 : BitVec 32 := 0x80000000#32

/-! ## Low-Bit Modular & Abelian-Group Helpers (Private) -/

private theorem bv_add_neg_cancel (a : BitVec 32) : a + (-a) = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_cancel (a : BitVec 32) : (-a) + a = 0#32 := by
  rw [BitVec.add_comm, bv_add_neg_cancel]

private theorem bv_neg_add_eq (a b : BitVec 32) : -(a + b) = (-a) + (-b) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_sub_add (a b c d : BitVec 32) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      bv_neg_add_eq, BitVec.add_assoc, ← BitVec.add_assoc b (-c) (-d),
      BitVec.add_comm b (-c), BitVec.add_assoc (-c) b (-d), ← BitVec.add_assoc]

private theorem bv_add_sub_add_left (a b c : BitVec 32) :
    (a + b) - (a + c) = b - c := by
  rw [bv_add_sub_add, BitVec.sub_self, BitVec.zero_add]

private theorem bv_add_sub_add_right (a b c : BitVec 32) :
    (a + c) - (b + c) = a - b := by
  rw [bv_add_sub_add, BitVec.sub_self, BitVec.add_zero]

private theorem bv_sub_sub_add_right (a b c : BitVec 32) :
    (a + b) - c = a + (b - c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv_add_sub_cancel (a b : BitVec 32) :
    (a + b) - b = a := by
  rw [bv_sub_sub_add_right, BitVec.sub_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_left (a b : BitVec 32) :
    (a + b) - a = b := by
  rw [BitVec.add_comm a b, bv_add_sub_cancel]

private theorem bv_sub_add_cancel (a b : BitVec 32) :
    (a - b) + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv_neg_add_cancel, BitVec.add_zero]

private theorem bv_sub_sub (a b c : BitVec 32) :
    a - b - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      bv_neg_add_eq, BitVec.add_assoc]

private theorem bv_sub_sub_sub_right (a b c : BitVec 32) :
    (a - c) - (b - c) = a - b := by
  rw [BitVec.sub_eq_add_neg a c, BitVec.sub_eq_add_neg b c, bv_add_sub_add_right]

private theorem bv_sub_eq_zero_iff (a b : BitVec 32) :
    a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simpa [bv_sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

private theorem bv_eq_neg_of_add_eq_zero (a b : BitVec 32) (h : a + b = 0#32) :
    a = -b := by
  have h1 := congrArg (· + (-b)) h
  simpa [BitVec.add_assoc, bv_add_neg_cancel, BitVec.add_zero, BitVec.zero_add] using h1

private theorem bv_getLsbD_of_ge (x : BitVec 32) {i : Nat} (hi : 32 ≤ i) :
    x.getLsbD i = false := by
  have hlt : x.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_lt_two_pow hlt

private theorem getLsbD_eq_decide_div_mod (x : BitVec 32) (j : Nat) :
    x.getLsbD j = decide ((x.toNat / 2 ^ j) % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm 1 _, Nat.and_one_is_mod]
  cases h : (x.toNat / 2 ^ j) % 2 with
  | zero => rfl
  | succ n =>
    have hlt : (x.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hn : n = 0 := by omega
    subst hn; rfl

private theorem bv_split_bit6 (x : BitVec 32) :
    x.toNat % 128 = x.toNat % 64 + 64 * (if x.getLsbD 6 then 1 else 0) := by
  rw [getLsbD_eq_decide_div_mod x 6]
  have h64 : (2 ^ 6 : Nat) = 64 := by decide
  rw [h64]
  by_cases h : (x.toNat / 64) % 2 = 1
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem bv_split_bit31 (x : BitVec 32) :
    x.toNat = x.toNat % 2 ^ 31 + 2 ^ 31 * (if x.getLsbD 31 then 1 else 0) := by
  rw [getLsbD_eq_decide_div_mod x 31]
  have hx := x.isLt
  by_cases h : (x.toNat / 2 ^ 31) % 2 = 1
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem getLsbD_mask_low (x : BitVec 32) (k : Nat) (hk : k ≤ 32) (i : Nat) :
    (x &&& BitVec.ofNat 32 (2 ^ k - 1)).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  by_cases hi : i < 32
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hpow : (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1 := by
      have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have htest : Nat.testBit (2 ^ k - 1) i = decide (i < k) := by
      rw [Nat.testBit_two_pow_sub_one]
    rw [htest, Bool.and_comm]
  · have hik : ¬ (i < k) := by omega
    simp [bv_getLsbD_of_ge _ (Nat.le_of_not_lt hi), hik]

private theorem toNat_mod_eq_of_low_bits_eq (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hik : i < k
  · have hi32 : i < 32 := Nat.lt_of_lt_of_le hik hk
    simpa [hik, BitVec.getLsbD, hi32] using h i hik
  · simp [hik]

private theorem sub_low_bits_zero_of_mod_eq (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hmod : x.toNat % 2 ^ k = y.toNat % 2 ^ k) :
    (x - y).toNat % 2 ^ k = 0 := by
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hsub : (x - y).toNat = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hadd : (x.toNat + (2 ^ 32 - y.toNat)) + y.toNat = x.toNat + 2 ^ 32 := by omega
  have h1 : ((x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k) % 2 ^ k =
      (x.toNat % 2 ^ k + 0) % 2 ^ k := by
    rw [← Nat.add_mod, hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  have hlt1 : (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt2 : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt hlt2] at h1
  by_cases hlt : (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k < 2 ^ k
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem mask_eq_zero_iff_toNat_mod_zero (z : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    z &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32 ↔ z.toNat % 2 ^ k = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hik : i < k
    · have hb := congrArg (fun v => v.getLsbD i) h
      rw [getLsbD_mask_low z k hk i] at hb
      simpa [hik, BitVec.getLsbD] using hb
    · simp [hik]
  · intro hmod
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem]
    rw [getLsbD_mask_low z k hk i]
    by_cases hik : i < k
    · have htb := congrArg (fun n => Nat.testBit n i) hmod
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at htb
      simpa [hik, BitVec.getLsbD] using htb
    · simp [hik]

private theorem mask_eq_of_toNat_mod_eq (z c : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hmod : z.toNat % 2 ^ k = c.toNat % 2 ^ k) :
    z &&& BitVec.ofNat 32 (2 ^ k - 1) = c &&& BitVec.ofNat 32 (2 ^ k - 1) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [getLsbD_mask_low z k hk i, getLsbD_mask_low c k hk i]
  by_cases hik : i < k
  · have htb := congrArg (fun n => Nat.testBit n i) hmod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    simpa [hik, BitVec.getLsbD] using htb
  · simp [hik]

private theorem toNat_add_mod_pow (a b : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (a + b).toNat % 2 ^ k = (a.toNat + b.toNat) % 2 ^ k := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem toNat_sub_mod_pow (a b : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (a - b).toNat % 2 ^ k = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ k := by
  have hsub : (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  rw [hsub, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem toNat_neg_mod_pow (a : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (-a).toNat % 2 ^ k = (2 ^ 32 - a.toNat) % 2 ^ k := by
  have hneg : (-a).toNat = (2 ^ 32 - a.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_neg]
  rw [hneg, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

private theorem getLsbD_xor_mask_zero (x y : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (h : (x - y) &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32) :
    (x ^^^ y) &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32 := by
  have hmod : (x - y).toNat % 2 ^ k = 0 := (mask_eq_zero_iff_toNat_mod_zero (x - y) k hk).1 h
  have hsub := toNat_sub_mod_pow x y k hk
  rw [hsub] at hmod
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hadd : (x.toNat + (2 ^ 32 - y.toNat)) + y.toNat = x.toNat + 2 ^ 32 := by omega
  have h1 : ((x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ k + y.toNat % 2 ^ k) % 2 ^ k =
      (x.toNat % 2 ^ k + 0) % 2 ^ k := by
    rw [← Nat.add_mod, hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
  rw [hmod] at h1
  have hlt_x : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt_y : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hlt_y, Nat.mod_eq_of_lt hlt_x] at h1
  have hxy_mod : x.toNat % 2 ^ k = y.toNat % 2 ^ k := h1.symm
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [getLsbD_mask_low (x ^^^ y) k hk i]
  by_cases hik : i < k
  · have htb := congrArg (fun n => Nat.testBit n i) hxy_mod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
    have hbit : x.getLsbD i = y.getLsbD i := by simpa [hik, BitVec.getLsbD] using htb
    simp [hik, hbit]
  · simp [hik]

/-! ## Part 1: Lamb's `|S12|` "Superconductor" `Ch` Support Theorem & `ctz ≥ 6` Catch -/

/-- Lamb's `S12` superconductor support mask for `Ch(E11, E10, E9)`. -/
def S12 (e11L xE11 xE10 xE9 : BitVec 32) : BitVec 32 :=
  xE11 ||| (e11L &&& xE10) ||| ((~~~e11L) &&& xE9)

/-- Exact Hamming weight (popcount) of the low `k` bits of a 32-bit word. -/
def popcountAux (x : BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountAux x k + (if x.getLsbD k then 1 else 0)

/-- Exact Hamming weight (popcount) of a 32-bit word. -/
def popcount32 (x : BitVec 32) : Nat :=
  popcountAux x 32

private theorem popcountAux_le_of_mask_zero (a b : BitVec 32)
    (h : a &&& (~~~b) = 0#32) : ∀ k, k ≤ 32 → popcountAux a k ≤ popcountAux b k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    have ih := popcountAux_le_of_mask_zero a b h k (Nat.le_of_succ_le hk)
    have hbit := congrArg (fun v => v.getLsbD k) h
    have hk32 : k < 32 := Nat.lt_of_succ_le hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk32,
      decide_true, Bool.true_and] at hbit
    unfold popcountAux
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all <;> omega

/-- **Theorem 1a (Lamb's `|S12|` Superconductor `Ch` Support Containment):**
    For ALL 32-bit states `(e11L, e11R, e10L, e10R, e9L, e9R)`, every bit where
    `ch e11R e10R e9R` differs from `ch e11L e10L e9L` lies inside `S12`. -/
theorem lamb_s12_ch_support_mask_containment
    (e11L e11R e10L e10R e9L e9R : BitVec 32) :
    (ch e11R e10R e9R ^^^ ch e11L e10L e9L) &&&
      (~~~S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)) = 0#32 := by
  have hb : ∀ a b c d e f : Bool,
      ((((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) &&
        !(((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f)))) = false := by decide +kernel
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [ch, S12, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  exact hb (e11L.getLsbD i) (e11R.getLsbD i) (e10L.getLsbD i)
    (e10R.getLsbD i) (e9L.getLsbD i) (e9R.getLsbD i)

/-- **Theorem 1b (Exact Bit-Level Characterization of `Ch_12` Activity on `S12`):**
    At every bit `i < 32`:
    1. Activity implies `i ∈ S12`;
    2. When `xE11[i] = 0`, `Ch_12` is active at bit `i` **iff** `i ∈ S12`;
    3. When `xE11[i] = 1`, `Ch_12` is active at bit `i` **iff** the cross-inputs disagree
       (`e10L[i] ≠ e9R[i]` if `e11L[i] = 1`, `e10R[i] ≠ e9L[i]` if `e11L[i] = 0`);
    4. In particular, when `xE11[i] = 1` and `xE10[i] = xE9[i] = 0`, `Ch_12` is active at `i`
       **iff** `e10L[i] ≠ e9L[i]`. -/
theorem lamb_s12_ch_bit_characterization
    (e11L e11R e10L e10R e9L e9R : BitVec 32) (i : Nat) (hi : i < 32) :
    ((ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i = true →
      (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)).getLsbD i = true) ∧
    ((e11L ^^^ e11R).getLsbD i = false →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)).getLsbD i) ∧
    ((e11L ^^^ e11R).getLsbD i = true →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        if e11L.getLsbD i then (e10L.getLsbD i != e9R.getLsbD i)
        else (e10R.getLsbD i != e9L.getLsbD i)) ∧
    ((e11L ^^^ e11R).getLsbD i = true →
      (e10L ^^^ e10R).getLsbD i = false →
      (e9L ^^^ e9R).getLsbD i = false →
      (ch e11R e10R e9R ^^^ ch e11L e10L e9L).getLsbD i =
        (e10L.getLsbD i != e9L.getLsbD i)) := by
  have hb : ∀ a b c d e f : Bool,
      ((((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) = true →
        (((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f))) = true) ∧
      ((a ^^ b) = false →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) =
          (((a ^^ b) || (a && (c ^^ d))) || (!a && (e ^^ f)))) ∧
      ((a ^^ b) = true →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) =
          if a then (c != f) else (d != e)) ∧
      ((a ^^ b) = true → (c ^^ d) = false → (e ^^ f) = false →
        (((b && d) ^^ (!b && f)) ^^ ((a && c) ^^ (!a && e))) = (c != e)) := by decide +kernel
  simp only [ch, S12, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact hb (e11L.getLsbD i) (e11R.getLsbD i) (e10L.getLsbD i)
    (e10R.getLsbD i) (e9L.getLsbD i) (e9R.getLsbD i)

/-- **Theorem 1c (`|S12|` Cardinality Upper Bound):**
    The number of active `Ch_12` output bits is bounded above by `|S12| = popcount32 S12`. -/
theorem lamb_s12_ch_popcount_le
    (e11L e11R e10L e10R e9L e9R : BitVec 32) :
    popcount32 (ch e11R e10R e9R ^^^ ch e11L e10L e9L) ≤
      popcount32 (S12 e11L (e11L ^^^ e11R) (e10L ^^^ e10R) (e9L ^^^ e9R)) :=
  popcountAux_le_of_mask_zero _ _
    (lamb_s12_ch_support_mask_containment e11L e11R e10L e10R e9L e9R) 32 (Nat.le_refl 32)

private theorem rotr32_xor (x y : BitVec 32) (n : Nat) :
    rotr32 (x ^^^ y) n = rotr32 x n ^^^ rotr32 y n := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [rotr32, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - n % 32 <;> simp [h]

private theorem bool_xor3_distrib (a b c d e f : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((a ^^ c) ^^ e) ^^ ((b ^^ d) ^^ f)) := by
  revert a b c d e f; decide +kernel

private theorem S0_xor_H31 (x : BitVec 32) : S0 (x ^^^ H31) = S0 x ^^^ 0x20040200#32 := by
  have hconst : S0 H31 = 0x20040200#32 := by decide +kernel
  have hlin : S0 (x ^^^ H31) = S0 x ^^^ S0 H31 := by
    unfold S0
    rw [rotr32_xor, rotr32_xor, rotr32_xor]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem S1_xor_H31 (x : BitVec 32) : S1 (x ^^^ H31) = S1 x ^^^ 0x02100040#32 := by
  have hconst : S1 H31 = 0x02100040#32 := by decide +kernel
  have hlin : S1 (x ^^^ H31) = S1 x ^^^ S1 H31 := by
    unfold S1
    rw [rotr32_xor, rotr32_xor, rotr32_xor]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem s0_xor_H31 (x : BitVec 32) : s0 (x ^^^ H31) = s0 x ^^^ 0x11002000#32 := by
  have hconst : s0 H31 = 0x11002000#32 := by decide +kernel
  have hlin : s0 (x ^^^ H31) = s0 x ^^^ s0 H31 := by
    unfold s0
    rw [rotr32_xor, rotr32_xor]
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    exact bool_xor3_distrib _ _ _ _ _ _
  rw [hlin, hconst]

private theorem xor_const_low_mod (x c : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (hc : c &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32) :
    (x ^^^ c).toNat % 2 ^ k = x.toNat % 2 ^ k := by
  apply toNat_mod_eq_of_low_bits_eq _ _ k hk
  intro i hik
  have hb := congrArg (fun v => v.getLsbD i) hc
  rw [getLsbD_mask_low c k hk i] at hb
  have hci : c.getLsbD i = false := by simpa [hik] using hb
  simp [BitVec.getLsbD_xor, hci]

private theorem toNat_add_mod128 (a b : BitVec 32) :
    (a + b).toNat % 128 = (a.toNat % 128 + b.toNat % 128) % 128 := by
  rw [show (128 : Nat) = 2 ^ 7 from rfl, toNat_add_mod_pow _ _ 7 (by decide), Nat.add_mod]

private theorem toNat_sub_mod128 (a b : BitVec 32) :
    (a - b).toNat % 128 = (a.toNat % 128 + (128 - b.toNat % 128)) % 128 := by
  have h1 := toNat_sub_mod_pow a b 7 (by decide)
  change (a - b).toNat % 128 = (a.toNat + (2 ^ 32 - b.toNat)) % 128 at h1
  rw [h1]
  have hb : b.toNat < 2 ^ 32 := b.isLt
  omega

private theorem b31_S1_diff_mod128 (e8L : BitVec 32) :
    (S1 (e8L ^^^ H31) - S1 e8L).toNat % 128 = 64 := by
  rw [S1_xor_H31, toNat_sub_mod128]
  have hlo6 : (S1 e8L ^^^ 0x02100040#32).toNat % 64 = (S1 e8L).toNat % 64 :=
    xor_const_low_mod _ _ 6 (by decide +kernel) (by decide +kernel)
  have hbit6 : (S1 e8L ^^^ 0x02100040#32).getLsbD 6 = !(S1 e8L).getLsbD 6 := by
    have hc : (0x02100040#32 : BitVec 32).getLsbD 6 = true := by decide +kernel
    rw [BitVec.getLsbD_xor, hc, Bool.xor_true]
  have hsplit_a := bv_split_bit6 (S1 e8L ^^^ 0x02100040#32)
  have hsplit_b := bv_split_bit6 (S1 e8L)
  rw [hlo6, hbit6] at hsplit_a
  rw [hsplit_a, hsplit_b]
  cases (S1 e8L).getLsbD 6 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem b31_ch_flip_eq (e8L e7 e6 : BitVec 32) :
    ch (e8L ^^^ H31) e7 e6 = ch e8L e7 e6 ^^^ ((e7 ^^^ e6) &&& H31) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [ch, H31, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  by_cases h31 : i = 31
  · subst h31
    have hh : (0x80000000#32 : BitVec 32).getLsbD 31 = true := rfl
    rw [hh]
    cases e8L.getLsbD 31 <;> cases e7.getLsbD 31 <;> cases e6.getLsbD 31 <;> rfl
  · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h31)
    rw [hh]
    cases e8L.getLsbD i <;> cases e7.getLsbD i <;> cases e6.getLsbD i <;> rfl

private theorem b31_maj_flip_eq (a8L a7 a6 : BitVec 32) :
    maj (a8L ^^^ H31) a7 a6 = maj a8L a7 a6 ^^^ ((a7 ^^^ a6) &&& H31) := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  simp only [maj, H31, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h31 : i = 31
  · subst h31
    have hh : (0x80000000#32 : BitVec 32).getLsbD 31 = true := rfl
    rw [hh]
    cases a8L.getLsbD 31 <;> cases a7.getLsbD 31 <;> cases a6.getLsbD 31 <;> rfl
  · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h31)
    rw [hh]
    cases a8L.getLsbD i <;> cases a7.getLsbD i <;> cases a6.getLsbD i <;> rfl

private theorem flip_H31_sub_eq (x m : BitVec 32) :
    (x ^^^ (m &&& H31)) - x = m &&& H31 := by
  by_cases hm : m.getLsbD 31 = true
  · have hmh : m &&& H31 = H31 := by
      ext i hi
      simp only [← BitVec.getLsbD_eq_getElem, H31, BitVec.getLsbD_and]
      by_cases h31 : i = 31
      · subst h31; simp [hm]
      · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : (0x80000000 : Nat) = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm h31)
        simp [hh]
    rw [hmh]
    apply BitVec.eq_of_toNat_eq
    have hlo : (x ^^^ H31).toNat % 2 ^ 31 = x.toNat % 2 ^ 31 := by
      apply toNat_mod_eq_of_low_bits_eq _ _ 31 (by decide)
      intro i hi31
      have hi32 : i < 32 := by omega
      have hh : H31.getLsbD i = false := by
        simp only [H31, BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
        have : (0x80000000 : Nat) = 2 ^ 31 := by decide +kernel
        rw [this, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      simp [BitVec.getLsbD_xor, hh]
    have hbit31 : (x ^^^ H31).getLsbD 31 = !x.getLsbD 31 := by
      have hh : H31.getLsbD 31 = true := by decide +kernel
      rw [BitVec.getLsbD_xor, hh, Bool.xor_true]
    have hx_split := bv_split_bit31 x
    have hxh_split := bv_split_bit31 (x ^^^ H31)
    rw [hlo, hbit31] at hxh_split
    have hH31 : H31.toNat = 2 ^ 31 := by decide +kernel
    have hrem : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
    have hlt31 : (2 ^ 31 : Nat) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by decide)
    rw [BitVec.toNat_sub, hH31]
    generalize x.toNat % 2 ^ 31 = r at hx_split hxh_split hrem
    rw [hx_split, hxh_split]
    cases x.getLsbD 31
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      have heq : 2 ^ 32 - (r + 2 ^ 31 * 0) + (r + 2 ^ 31 * 1) = 2 ^ 31 + 2 ^ 32 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt31]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      have heq : 2 ^ 32 - (r + 2 ^ 31 * 1) + (r + 2 ^ 31 * 0) = 2 ^ 31 := by omega
      rw [heq, Nat.mod_eq_of_lt hlt31]
  · have hmf : m.getLsbD 31 = false := by
      cases h : m.getLsbD 31
      · rfl
      · exact absurd h hm
    have hmh : m &&& H31 = 0#32 := by
      ext i hi
      simp only [← BitVec.getLsbD_eq_getElem, H31, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31; rw [hmf]; rfl
      · have hh : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : (0x80000000 : Nat) = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm h31)
        rw [hh]; simp
    rw [hmh]
    simp

private theorem neg_mod128_zero (n : Nat) (h : n % 128 = 0) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 128 = 0 := by omega

private theorem neg_mod64_zero (n : Nat) (h : n % 64 = 0) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 64 = 0 := by omega

private theorem neg_mod128_eq (n : Nat) (hlt : n < 2 ^ 32) :
    (2 ^ 32 - n) % 128 = (128 - n % 128) % 128 := by omega

private theorem mod64_zero_of_mod128_eq64 (n : Nat) (h : n % 128 = 64) :
    n % 64 = 0 := by omega

private theorem div64_mod2_eq_mod128_div64 (n : Nat) :
    (n / 64) % 2 = (n % 128) / 64 := by omega

/-- **Theorem 1d (Step-9 Exact `ctz(dE9) = ctz(dA9) = 6` Law for `b = 31`):**
    Under `b = 31` (`dA8 = dE8 = dW8 = 2^31`, `dW9 = -(s0(W8R) - s0(W8L))`, pre-Step-8 equality),
    BOTH `dE9 = E9R - E9L` and `dA9 = A9R - A9L` vanish identically on bits `0..5` and have
    bit `6` unconditionally equal to `1` (`ctz(dE9) = ctz(dA9) = 6`). -/
theorem lamb_b31_step9_exact_ctz6
    (a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L : BitVec 32) :
    let a8R := a8L ^^^ H31
    let e8R := e8L ^^^ H31
    let w8R := w8L ^^^ H31
    let dw9 := -(s0 w8R - s0 w8L)
    let w9R := w9L + dw9
    let t1L := e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L
    let t1R := e5 + S1 e8R + ch e8R e7 e6 + K9 + w9R
    let e9L := a5 + t1L
    let e9R := a5 + t1R
    let a9L := t1L + S0 a8L + maj a8L a7 a6
    let a9R := t1R + S0 a8R + maj a8R a7 a6
    ((e9R - e9L) &&& 0x3F#32 = 0#32 ∧ (e9R - e9L) &&& 0x7F#32 = 0x40#32) ∧
    ((a9R - a9L) &&& 0x3F#32 = 0#32 ∧ (a9R - a9L) &&& 0x7F#32 = 0x40#32) := by
  intro a8R e8R w8R dw9 w9R t1L t1R e9L e9R a9L a9R
  have hd_dw9 : dw9.toNat % 128 = 0 := by
    have hsw : (s0 w8R - s0 w8L).toNat % 128 = 0 := by
      apply sub_low_bits_zero_of_mod_eq _ _ 7 (by decide)
      rw [show w8R = w8L ^^^ H31 from rfl, s0_xor_H31]
      exact xor_const_low_mod _ _ 7 (by decide +kernel) (by decide +kernel)
    have hneg := toNat_neg_mod_pow (s0 w8R - s0 w8L) 7 (by decide)
    change (-(s0 w8R - s0 w8L)).toNat % 128 = 0
    rw [hneg]
    exact neg_mod128_zero _ hsw (s0 w8R - s0 w8L).isLt
  have hd_ch : (ch e8R e7 e6 - ch e8L e7 e6).toNat % 128 = 0 := by
    rw [show e8R = e8L ^^^ H31 from rfl, b31_ch_flip_eq, flip_H31_sub_eq]
    have h31 : H31 &&& 0x7F#32 = 0#32 := by decide +kernel
    have hzero : ((e7 ^^^ e6) &&& H31) &&& 0x7F#32 = 0#32 := by
      rw [BitVec.and_assoc, h31, BitVec.and_zero]
    exact (mask_eq_zero_iff_toNat_mod_zero _ 7 (by decide)).1 hzero
  have hd_S1 : (S1 e8R - S1 e8L).toNat % 128 = 64 := b31_S1_diff_mod128 e8L
  have he9_eq : e9R - e9L = (S1 e8R - S1 e8L) + (ch e8R e7 e6 - ch e8L e7 e6) + dw9 := by
    simp only [e9R, e9L, t1R, t1L, w9R]
    rw [bv_add_sub_add_left]
    rw [bv_add_sub_add, bv_add_sub_cancel_left]
    rw [bv_add_sub_add_right, bv_add_sub_add, bv_add_sub_add_left]
  have he9_mod128 : (e9R - e9L).toNat % 128 = 64 := by
    rw [he9_eq, toNat_add_mod128, toNat_add_mod128, hd_S1, hd_ch, hd_dw9]
  have hd_S0 : (S0 a8R - S0 a8L).toNat % 128 = 0 := by
    apply sub_low_bits_zero_of_mod_eq _ _ 7 (by decide)
    rw [show a8R = a8L ^^^ H31 from rfl, S0_xor_H31]
    exact xor_const_low_mod _ _ 7 (by decide +kernel) (by decide +kernel)
  have hd_maj : (maj a8R a7 a6 - maj a8L a7 a6).toNat % 128 = 0 := by
    rw [show a8R = a8L ^^^ H31 from rfl, b31_maj_flip_eq, flip_H31_sub_eq]
    have h31 : H31 &&& 0x7F#32 = 0#32 := by decide +kernel
    have hzero : ((a7 ^^^ a6) &&& H31) &&& 0x7F#32 = 0#32 := by
      rw [BitVec.and_assoc, h31, BitVec.and_zero]
    exact (mask_eq_zero_iff_toNat_mod_zero _ 7 (by decide)).1 hzero
  have ha9_eq : a9R - a9L = (e9R - e9L) + (S0 a8R - S0 a8L) + (maj a8R a7 a6 - maj a8L a7 a6) := by
    simp only [a9R, a9L, e9R, e9L]
    rw [bv_add_sub_add_left a5 t1R t1L, bv_add_sub_add, bv_add_sub_add]
  have ha9_mod128 : (a9R - a9L).toNat % 128 = 64 := by
    rw [ha9_eq, toNat_add_mod128, toNat_add_mod128, he9_mod128, hd_S0, hd_maj]
  have hc64 : (0x40#32 : BitVec 32).toNat % 2 ^ 7 = 64 := by decide +kernel
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2 (mod64_zero_of_mod128_eq64 _ he9_mod128)
  · exact mask_eq_of_toNat_mod_eq (e9R - e9L) 0x40#32 7 (by decide) (he9_mod128.trans hc64.symm)
  · exact (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2 (mod64_zero_of_mod128_eq64 _ ha9_mod128)
  · exact mask_eq_of_toNat_mod_eq (a9R - a9L) 0x40#32 7 (by decide) (ha9_mod128.trans hc64.symm)

private theorem step11_ctz6_core
    (a7 a8L a9L a9R a10 a11 e11L e11R e9L e9R xE10 : BitVec 32)
    (he9_lo6 : (e9R - e9L) &&& 0x3F#32 = 0#32)
    (ha9_lo6 : (a9R - a9L) &&& 0x3F#32 = 0#32)
    (ha9_lo7 : (a9R - a9L) &&& 0x7F#32 = 0x40#32)
    (h11L : a11 = (e11L - a7) + S0 a10 + maj a10 a9L a8L)
    (h11R : a11 = (e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31)) :
    (e11R - e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) ∧
    (S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32) := by
  have ha9_xor6 : (a9R ^^^ a9L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero a9R a9L 6 (by decide) ha9_lo6
  have he9_xor6 : (e9R ^^^ e9L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero e9R e9L 6 (by decide) he9_lo6
  have ha9_bits_lt6 : ∀ i, i < 6 → a9R.getLsbD i = a9L.getLsbD i := by
    intro i hi6
    have hb := congrArg (fun v => v.getLsbD i) ha9_xor6
    rw [getLsbD_mask_low (a9R ^^^ a9L) 6 (by decide) i] at hb
    simp [hi6, BitVec.getLsbD_xor] at hb
    exact hb
  have ha8_bits_lt7 : ∀ i, i < 7 → (a8L ^^^ H31).getLsbD i = a8L.getLsbD i := by
    intro i hi7
    have hh : H31.getLsbD i = false := by
      have hi32 : i < 32 := by omega
      simp only [H31, BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and]
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simp [BitVec.getLsbD_xor, hh]
  have ha9_bit6 : a9R.getLsbD 6 = !a9L.getLsbD 6 := by
    have hmod : (a9R - a9L).toNat % 128 = 64 := by
      have hm := congrArg (fun v => v.toNat) ha9_lo7
      have h7 : ∀ v : BitVec 32, (v &&& 0x7F#32).toNat = v.toNat % 128 := by
        intro v
        apply Nat.eq_of_testBit_eq
        intro j
        rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
        have h1 := getLsbD_mask_low v 7 (by decide) j
        simpa [BitVec.getLsbD] using h1
      rw [h7] at hm; simpa using hm
    have ha9_m6 : a9R.toNat % 64 = a9L.toNat % 64 :=
      toNat_mod_eq_of_low_bits_eq a9R a9L 6 (by decide) ha9_bits_lt6
    rw [toNat_sub_mod128] at hmod
    have hsplitR := bv_split_bit6 a9R
    have hsplitL := bv_split_bit6 a9L
    rw [hsplitR, hsplitL, ha9_m6] at hmod
    cases hR : a9R.getLsbD 6 <;> cases hL : a9L.getLsbD 6 <;>
      simp only [hR, hL, Bool.false_eq_true, ite_true, ite_false] at hmod <;> first | rfl | omega
  have hde11 : e11R - e11L = -(maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L) := by
    have heq : (e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31) =
        (e11L - a7) + S0 a10 + maj a10 a9L a8L := by
      rw [← h11R, ← h11L]
    have hsub0 : ((e11R - a7) + S0 a10 + maj a10 a9R (a8L ^^^ H31)) -
        ((e11L - a7) + S0 a10 + maj a10 a9L a8L) = 0#32 := by
      rw [heq, BitVec.sub_self]
    rw [bv_add_sub_add, bv_add_sub_add_right, bv_sub_sub_sub_right] at hsub0
    exact bv_eq_neg_of_add_eq_zero _ _ hsub0
  have hmaj_lt6 : ∀ i, i < 6 →
      (maj a10 a9R (a8L ^^^ H31)).getLsbD i = (maj a10 a9L a8L).getLsbD i := by
    intro i hi6
    simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      ha9_bits_lt6 i hi6, ha8_bits_lt7 i (by omega)]
  have hmaj_mod6 : (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat % 64 = 0 :=
    sub_low_bits_zero_of_mod_eq _ _ 6 (by decide)
      (toNat_mod_eq_of_low_bits_eq _ _ 6 (by decide) hmaj_lt6)
  have hde11_lo6 : (e11R - e11L) &&& 0x3F#32 = 0#32 := by
    apply (mask_eq_zero_iff_toNat_mod_zero _ 6 (by decide)).2
    rw [hde11, toNat_neg_mod_pow _ 6 (by decide)]
    exact neg_mod64_zero _ hmaj_mod6 (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).isLt
  have hxe11_lo6 : (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 :=
    getLsbD_xor_mask_zero e11R e11L 6 (by decide) hde11_lo6
  have hbit6 : (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) := by
    have hmaj_b6 : (maj a10 a9R (a8L ^^^ H31)).getLsbD 6 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then !(maj a10 a9L a8L).getLsbD 6
        else (maj a10 a9L a8L).getLsbD 6 := by
      simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha9_bit6, ha8_bits_lt7 6 (by decide)]
      have hb : ∀ p q r : Bool,
          (((p && !q) ^^ (p && r)) ^^ (!q && r)) =
            (if (p != r) then !(((p && q) ^^ (p && r)) ^^ (q && r))
            else (((p && q) ^^ (p && r)) ^^ (q && r))) := by decide +kernel
      exact hb (a10.getLsbD 6) (a9L.getLsbD 6) (a8L.getLsbD 6)
    have hm6_eq : (maj a10 a9R (a8L ^^^ H31)).toNat % 64 = (maj a10 a9L a8L).toNat % 64 :=
      toNat_mod_eq_of_low_bits_eq _ _ 6 (by decide) hmaj_lt6
    have hsplitM1 := bv_split_bit6 (maj a10 a9R (a8L ^^^ H31))
    have hsplitM0 := bv_split_bit6 (maj a10 a9L a8L)
    have hmod_dmaj : (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat % 128 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then 64 else 0 := by
      rw [toNat_sub_mod128, hsplitM1, hsplitM0, hm6_eq, hmaj_b6]
      cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> cases (maj a10 a9L a8L).getLsbD 6 <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
    have hmod_de11 : (e11R - e11L).toNat % 128 =
        if (a10.getLsbD 6 != a8L.getLsbD 6) then 64 else 0 := by
      rw [hde11, toNat_neg_mod_pow _ 7 (by decide)]
      change (2 ^ 32 - (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).toNat) % 128 = _
      rw [neg_mod128_eq _ (maj a10 a9R (a8L ^^^ H31) - maj a10 a9L a8L).isLt, hmod_dmaj]
      cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> decide
    have htb : (e11R - e11L).getLsbD 6 = decide (((e11R - e11L).toNat % 128) / 64 = 1) := by
      rw [getLsbD_eq_decide_div_mod]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, div64_mod2_eq_mod128_div64]
    rw [htb, hmod_de11]
    cases (a10.getLsbD 6 != a8L.getLsbD 6) <;> decide
  have hs12_lo6 :
      S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32 := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem]
    have h1 := congrArg (fun v => v.getLsbD i) hxe11_lo6
    have h2 := congrArg (fun v => v.getLsbD i) he9_xor6
    rw [getLsbD_mask_low _ 6 (by decide) i] at h1 h2
    rw [getLsbD_mask_low _ 6 (by decide) i, getLsbD_mask_low _ 6 (by decide) i]
    by_cases hi6 : i < 6
    · simp only [hi6, decide_true, Bool.true_and, BitVec.getLsbD_zero] at h1 h2 ⊢
      simp only [S12, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
      have h1' : (e11L.getLsbD i ^^ e11R.getLsbD i) = false := by
        rw [Bool.xor_comm]; simpa [BitVec.getLsbD_xor] using h1
      have h2' : (e9L.getLsbD i ^^ e9R.getLsbD i) = false := by
        rw [Bool.xor_comm]; simpa [BitVec.getLsbD_xor] using h2
      simp [h1', h2']
    · simp [hi6]
  exact ⟨hde11_lo6, hxe11_lo6, hbit6, hs12_lo6⟩

/-- **Theorem 1e (Lamb's Algebraic `ctz(dE11) ≥ 6` Catch for `b = 31` with `xA10 = 0, dA11 = 0`):**
    Under `b = 31` Step-9 propagation (`dA8 = dE8 = dW8 = 2^31`, `dW9 = -(s0 W8R - s0 W8L)`),
    if `A10L = A10R` (`xA10 = 0`), `A11L = A11R` (`dA11 = 0`), `A7L = A7R`, and `(E11L, E11R)`
    satisfy the FIPS-180-4 Step-11 `A11 - E11 = T2_11 - A7` relation, then:
    1. `(e11R - e11L) &&& 0x3F#32 = 0#32` (`ctz(dE11) ≥ 6` — low 6 bits of `dE11` vanish!);
    2. `(e11R ^^^ e11L) &&& 0x3F#32 = 0#32` (`ctz(xE11) ≥ 6`);
    3. Exact bit-6 sharpness: `(e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6)`;
    4. Low-6-bit `S12` collapse: for any `xE10`, `S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32`. -/
theorem lamb_b31_xA10_zero_dE11_ctz_ge_6
    (a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L a10 a11 e11L e11R xE10 : BitVec 32)
    (h11L : a11 = (e11L - a7) + S0 a10 +
      maj a10 ((e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L) + S0 a8L + maj a8L a7 a6) a8L)
    (h11R : a11 = (e11R - a7) + S0 a10 +
      maj a10 ((e5 + S1 (e8L ^^^ H31) + ch (e8L ^^^ H31) e7 e6 + K9 +
        (w9L + (-(s0 (w8L ^^^ H31) - s0 w8L)))) + S0 (a8L ^^^ H31) +
        maj (a8L ^^^ H31) a7 a6) (a8L ^^^ H31)) :
    let e9L := a5 + (e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L)
    let e9R := a5 + (e5 + S1 (e8L ^^^ H31) + ch (e8L ^^^ H31) e7 e6 + K9 +
      (w9L + (-(s0 (w8L ^^^ H31) - s0 w8L))))
    (e11R - e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R ^^^ e11L) &&& 0x3F#32 = 0#32 ∧
    (e11R - e11L).getLsbD 6 = (a10.getLsbD 6 != a8L.getLsbD 6) ∧
    (S12 e11L (e11L ^^^ e11R) xE10 (e9L ^^^ e9R) &&& 0x3F#32 = (e11L &&& xE10) &&& 0x3F#32) := by
  have hstep9 := lamb_b31_step9_exact_ctz6 a5 e5 a6 e6 a7 e7 a8L e8L w8L w9L
  exact step11_ctz6_core a7 a8L _ _ a10 a11 e11L e11R _ _ xE10
    hstep9.1.1 hstep9.2.1 hstep9.2.2 h11L h11R

/-- **Theorem 1f (Non-Vacuity & Sharpness Witnesses for Lamb's `ctz ≥ 6` Catch):**
    Constructs two concrete valid `b = 31, xA10 = 0, dA11 = 0` Step-9/11 witnesses:
    - Witness 1 (`a10 = 0x40, a8L = 0`): achieves `ctz(dE11) = 6` (`dE11 &&& 0x7F = 0x40`);
    - Witness 2 (`a10 = 0, a8L = 0`): achieves `ctz(dE11) ≥ 7` (`dE11 &&& 0x7F = 0`). -/
theorem lamb_b31_ctz6_sharpness_witnesses :
    (∃ (a10 e11L e11R : BitVec 32),
      let a9L := (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32
      let a9R := (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
          (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) + maj (0#32 ^^^ H31) 0#32 0#32
      0#32 = (e11L - 0#32) + S0 a10 + maj a10 a9L 0#32 ∧
      0#32 = (e11R - 0#32) + S0 a10 + maj a10 a9R (0#32 ^^^ H31) ∧
      (e11R - e11L) &&& 0x7F#32 = 0x40#32) ∧
    (∃ (a10 e11L e11R : BitVec 32),
      let a9L := (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32
      let a9R := (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
          (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) + maj (0#32 ^^^ H31) 0#32 0#32
      0#32 = (e11L - 0#32) + S0 a10 + maj a10 a9L 0#32 ∧
      0#32 = (e11R - 0#32) + S0 a10 + maj a10 a9R (0#32 ^^^ H31) ∧
      (e11R - e11L) &&& 0x7F#32 = 0#32) := by
  have ha9L : (0#32 + S1 0#32 + ch 0#32 0#32 0#32 + K9 + 0#32) + S0 0#32 + maj 0#32 0#32 0#32 =
      0x12835b01#32 := by decide +kernel
  have ha9R : (0#32 + S1 (0#32 ^^^ H31) + ch (0#32 ^^^ H31) 0#32 0#32 + K9 +
      (0#32 + (-(s0 (0#32 ^^^ H31) - s0 0#32)))) + S0 (0#32 ^^^ H31) +
      maj (0#32 ^^^ H31) 0#32 0#32 = 0x23973d41#32 := by decide +kernel
  refine ⟨⟨0x40#32, 0xfdfefff0#32, 0xfdfeffb0#32, ?_, ?_, by decide +kernel⟩,
    ⟨0#32, 0#32, 0#32, ?_, ?_, by decide +kernel⟩⟩
  · rw [ha9L]; decide +kernel
  · rw [ha9R]; decide +kernel
  · rw [ha9L]; decide +kernel
  · rw [ha9R]; decide +kernel

/-! ## Part 2: Cyberaxe's `D11 == 0 ↔ dA7 == 0` Step-11..15 Cancellation Theorem -/

/-- Exact FIPS-180-4 single-round SHA-256 compression relation at step `r`. -/
abbrev Sha256Round
    (a_m1 a_m2 a_m3 a_m4 e_m1 e_m2 e_m3 e_m4 k w a_out e_out : BitVec 32) : Prop :=
  let t1 := e_m4 + S1 e_m1 + ch e_m1 e_m2 e_m3 + k + w
  let t2 := S0 a_m1 + maj a_m1 a_m2 a_m3
  a_out = t1 + t2 ∧ e_out = a_m4 + t1

/-- Cyberaxe's pure Step-11..15 differential observable `D11` (independent of `E11`, `A7`, `W11..W14`). -/
def D11_expr
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R
     e14L e14R e13L e13R e12L e12R : BitVec 32) : BitVec 32 :=
  ((a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L))
  - ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L))
  + ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L))
  - (a11R - a11L)

/-- **Theorem 2a (Cyberaxe's Exact `D11 = dA7 + dW15` Step-11..15 Cancellation Identity):**
    For ALL states satisfying FIPS-180-4 compression updates at Steps 11 and 15 on both L and R,
    `E11` cancels identically and `D11_expr = (a7R - a7L) + (w15R - w15L)`. -/
theorem cyberaxe_d11_exact_identity
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15L w15R : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15L a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15R a15R e15R) :
    D11_expr a15L a15R a14L a14R a13L a13R a12L a12R
      a11L a11R a10L a10R a9L a9R a8L a8R
      e14L e14R e13L e13R e12L e12R =
      (a7R - a7L) + (w15R - w15L) := by
  rcases h11L with ⟨ha11L, he11L⟩
  rcases h11R with ⟨ha11R, he11R⟩
  rcases h15L with ⟨ha15L, _⟩
  rcases h15R with ⟨ha15R, _⟩
  unfold D11_expr
  have h15_t1 : (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L) =
      ((e11R - e11L) + (w15R - w15L)) +
        ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L)) := by
    rw [ha15R, ha15L, bv_add_sub_add,
        bv_add_sub_add (S0 a14R) (maj a14R a13R a12R) (S0 a14L) (maj a14L a13L a12L),
        bv_sub_sub, bv_add_sub_cancel]
    rw [bv_add_sub_add, bv_add_sub_add_right, bv_add_sub_add, bv_add_sub_add]
    rw [BitVec.add_assoc (e11R - e11L) (S1 e14R - S1 e14L) (ch e14R e13R e12R - ch e14L e13L e12L)]
    rw [BitVec.add_assoc (e11R - e11L),
        BitVec.add_comm ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L)) (w15R - w15L),
        ← BitVec.add_assoc]
  rw [h15_t1, bv_add_sub_cancel]
  have h11_cancel : (e11R - e11L) +
      ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L)) - (a11R - a11L) =
      a7R - a7L := by
    rw [he11R, he11L, ha11R, ha11L,
        bv_add_sub_add a7R _ a7L _,
        bv_add_sub_add _ (S0 a10R + maj a10R a9R a8R) _ (S0 a10L + maj a10L a9L a8L),
        bv_add_sub_add (S0 a10R) (maj a10R a9R a8R) (S0 a10L) (maj a10L a9L a8L)]
    rw [BitVec.add_assoc (a7R - a7L), bv_add_sub_cancel]
  rw [BitVec.add_comm (e11R - e11L) (w15R - w15L), BitVec.add_assoc (w15R - w15L),
      bv_sub_sub_add_right, h11_cancel, BitVec.add_comm]

/-- **Theorem 2b (Cyberaxe's `D11 == 0 ↔ dA7 == 0` Zero-`dW15` Equivalence):**
    Whenever `w15R = w15L` (`dW15 = 0`, as in all standard `b = 31` 39-round trails),
    `D11 = 0 ↔ a7R - a7L = 0 ↔ a7R = a7L`. -/
theorem cyberaxe_d11_zero_iff_dA7_zero
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15 : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15 a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15 a15R e15R) :
    D11_expr a15L a15R a14L a14R a13L a13R a12L a12R
      a11L a11R a10L a10R a9L a9R a8L a8R
      e14L e14R e13L e13R e12L e12R = 0#32 ↔ a7R = a7L := by
  have hid := cyberaxe_d11_exact_identity
    a15L a15R a14L a14R a13L a13R a12L a12R
    a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
    e15L e15R e14L e14R e13L e13R e12L e12R
    e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
    w11L w11R w15 w15 h11L h11R h15L h15R
  rw [hid, BitVec.sub_self, BitVec.add_zero]
  exact bv_sub_eq_zero_iff a7R a7L

/-- **Theorem 2c (Step-15 `dE15` Link Equivalence):**
    The Step-15 update `E15 = A11 + T1_15` yields `(e15R - e15L) - (a11R - a11L) = dA15 - dT2_15`,
    giving the equivalent `dE15` cancellation law. -/
theorem cyberaxe_d11_e15_link_identity
    (a15L a15R a14L a14R a13L a13R a12L a12R
     a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
     e15L e15R e14L e14R e13L e13R e12L e12R
     e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
     w11L w11R w15L w15R : BitVec 32)
    (h11L : Sha256Round a10L a9L a8L a7L e10L e9L e8L e7L K11 w11L a11L e11L)
    (h11R : Sha256Round a10R a9R a8R a7R e10R e9R e8R e7R K11 w11R a11R e11R)
    (h15L : Sha256Round a14L a13L a12L a11L e14L e13L e12L e11L K15 w15L a15L e15L)
    (h15R : Sha256Round a14R a13R a12R a11R e14R e13R e12R e11R K15 w15R a15R e15R) :
    ((e15R - e15L) - (a11R - a11L) =
      (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L)) ∧
    ((e15R - e15L) - ((S1 e14R - S1 e14L) + (ch e14R e13R e12R - ch e14L e13L e12L))
      + ((S0 a10R - S0 a10L) + (maj a10R a9R a8R - maj a10L a9L a8L))
      - (a11R - a11L) - (a11R - a11L) = (a7R - a7L) + (w15R - w15L)) := by
  have hid := cyberaxe_d11_exact_identity
    a15L a15R a14L a14R a13L a13R a12L a12R
    a11L a11R a10L a10R a9L a9R a8L a8R a7L a7R
    e15L e15R e14L e14R e13L e13R e12L e12R
    e11L e11R e10L e10R e9L e9R e8L e8R e7L e7R
    w11L w11R w15L w15R h11L h11R h15L h15R
  rcases h15L with ⟨ha15L, he15L⟩
  rcases h15R with ⟨ha15R, he15R⟩
  have hlink : (e15R - e15L) - (a11R - a11L) =
      (a15R - a15L) - (S0 a14R - S0 a14L) - (maj a14R a13R a12R - maj a14L a13L a12L) := by
    rw [he15R, he15L, ha15R, ha15L]
    rw [bv_add_sub_add a11R _ a11L _, bv_add_sub_cancel_left]
    rw [bv_add_sub_add _ (S0 a14R + maj a14R a13R a12R) _ (S0 a14L + maj a14L a13L a12L),
        bv_add_sub_add (S0 a14R) (maj a14R a13R a12R) (S0 a14L) (maj a14L a13L a12L),
        bv_sub_sub, bv_add_sub_cancel]
  refine ⟨hlink, ?_⟩
  unfold D11_expr at hid
  rw [← hlink] at hid
  rw [← hid]
  have hmove : ∀ u v w : BitVec 32, (u - v) + w = (u + w) - v := by
    intro u v w
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-v) w,
        ← BitVec.add_assoc]
  have hsub2 : ∀ u v w : BitVec 32, (u - v) - w = (u - w) - v := by
    intro u v w
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.add_comm (-v) (-w), ← BitVec.add_assoc]
  rw [hsub2 (e15R - e15L) (a11R - a11L), hmove _ (a11R - a11L)]

/-- **Theorem 2d (Concrete `190324` (`E8-SUPER #2`) & `86c0f3e0` (`E8-HYPER`) Witness Verification):**
    Verifies both FIPS-180-4 Step 11 & Step 15 rounds, `D11 = 0`, `dA7 = 0`, and `|S12| = 23 ≥ 16 = |dCh_12|`
    on the concrete `190324` (`E8-SUPER #2`) and `86c0f3e0` (`E8-HYPER`) verified cores. -/
theorem cyberaxe_d11_190324_concrete_witness :
    -- Canonical 190324 (E8-SUPER #2) Step 11 & Step 15 + D11 = 0
    (Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f877b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0x93b081f8#32 0xcd3ac9d8#32
      K11 0x54cc4406#32 0x9e572c06#32 0xd1bddb6a#32 ∧
     Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f877b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x13b081f8#32 0xcd3ac9d8#32
      K11 0x40c80eae#32 0x9e572c06#32 0xae95ddea#32 ∧
     Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa720efdc#32 0x16df6319#32 0x2d875805#32 ∧
     Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa720efdc#32 0x36d36159#32 0x0d875805#32 ∧
     D11_expr 0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32) ∧
    -- E8-HYPER (86c0f3e0) Step 11 & Step 15 + D11 = 0 + S12 = 23 >= 16 = |dCh12|
    (Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f837b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0xd2b083b0#32 0x84f2cd17#32
      K11 0x9e144107#32 0x9e572c06#32 0xd1bddb6a#32 ∧
     Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f837b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x52b083b0#32 0x84f2cd17#32
      K11 0x8a100baf#32 0x9e572c06#32 0xae95ddea#32 ∧
     Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa7212fdc#32 0x16dfa319#32 0x2d879805#32 ∧
     Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa7212fdc#32 0x36d3a159#32 0x0d879805#32 ∧
     D11_expr 0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 ∧
     popcount32 (ch 0xae95ddea#32 0xe636123e#32 0xa3c41100#32 ^^^
       ch 0xd1bddb6a#32 0x78c59f89#32 0xb2d3f140#32) = 16 ∧
     popcount32 (S12 0xd1bddb6a#32 (0xd1bddb6a#32 ^^^ 0xae95ddea#32)
       (0x78c59f89#32 ^^^ 0xe636123e#32) (0xb2d3f140#32 ^^^ 0xa3c41100#32)) = 23) := by
  have ha11L : Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f877b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0x93b081f8#32 0xcd3ac9d8#32
      K11 0x54cc4406#32 0x9e572c06#32 0xd1bddb6a#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha11R : Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f877b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x13b081f8#32 0xcd3ac9d8#32
      K11 0x40c80eae#32 0x9e572c06#32 0xae95ddea#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha15L : Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa720efdc#32 0x16df6319#32 0x2d875805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have ha15R : Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa720efdc#32 0x36d36159#32 0x0d875805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have haD11 : D11_expr 0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 :=
    (cyberaxe_d11_zero_iff_dA7_zero
      0x16df6319#32 0x36d36159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f877b9#32 0xc4f877b9#32
      0xf0b4f3e8#32 0xf0b4f3e8#32
      0x2d875805#32 0x0d875805#32 0xab3e0ba8#32 0xab3e0ba9#32
      0x5bf933d9#32 0x0f8005c9#32 0x08c72183#32 0x81432182#32
      0xd1bddb6a#32 0xae95ddea#32 0x78c59f89#32 0xe636123e#32
      0xb2d3f140#32 0xa3c41100#32 0x93b081f8#32 0x13b081f8#32
      0xcd3ac9d8#32 0xcd3ac9d8#32
      0x54cc4406#32 0x40c80eae#32 0xa720efdc#32 ha11L ha11R ha15L ha15R).2 rfl
  have hb11L : Sha256Round 0x6158f41e#32 0x73c8d62f#32 0x44f837b9#32 0xf0b4f3e8#32
      0x78c59f89#32 0xb2d3f140#32 0xd2b083b0#32 0x84f2cd17#32
      K11 0x9e144107#32 0x9e572c06#32 0xd1bddb6a#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb11R : Sha256Round 0x6158f41f#32 0x84bcf3ef#32 0xc4f837b9#32 0xf0b4f3e8#32
      0xe636123e#32 0xa3c41100#32 0x52b083b0#32 0x84f2cd17#32
      K11 0x8a100baf#32 0x9e572c06#32 0xae95ddea#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb15L : Sha256Round 0x305a4209#32 0x56d038ae#32 0xd2390199#32 0x9e572c06#32
      0xab3e0ba8#32 0x5bf933d9#32 0x08c72183#32 0xd1bddb6a#32
      K15 0xa7212fdc#32 0x16dfa319#32 0x2d879805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hb15R : Sha256Round 0xb0524249#32 0x044330b9#32 0xdbb90199#32 0x9e572c06#32
      0xab3e0ba9#32 0x0f8005c9#32 0x81432182#32 0xae95ddea#32
      K15 0xa7212fdc#32 0x36d3a159#32 0x0d879805#32 := ⟨by decide +kernel, by decide +kernel⟩
  have hbD11 : D11_expr 0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xab3e0ba8#32 0xab3e0ba9#32 0x5bf933d9#32 0x0f8005c9#32
      0x08c72183#32 0x81432182#32 = 0#32 :=
    (cyberaxe_d11_zero_iff_dA7_zero
      0x16dfa319#32 0x36d3a159#32 0x305a4209#32 0xb0524249#32
      0x56d038ae#32 0x044330b9#32 0xd2390199#32 0xdbb90199#32
      0x9e572c06#32 0x9e572c06#32 0x6158f41e#32 0x6158f41f#32
      0x73c8d62f#32 0x84bcf3ef#32 0x44f837b9#32 0xc4f837b9#32
      0xf0b4f3e8#32 0xf0b4f3e8#32
      0x2d879805#32 0x0d879805#32 0xab3e0ba8#32 0xab3e0ba9#32
      0x5bf933d9#32 0x0f8005c9#32 0x08c72183#32 0x81432182#32
      0xd1bddb6a#32 0xae95ddea#32 0x78c59f89#32 0xe636123e#32
      0xb2d3f140#32 0xa3c41100#32 0xd2b083b0#32 0x52b083b0#32
      0x84f2cd17#32 0x84f2cd17#32
      0x9e144107#32 0x8a100baf#32 0xa7212fdc#32 hb11L hb11R hb15L hb15R).2 rfl
  have hch : ch 0xae95ddea#32 0xe636123e#32 0xa3c41100#32 ^^^
      ch 0xd1bddb6a#32 0x78c59f89#32 0xb2d3f140#32 = 0xd593ab22#32 := by decide +kernel
  have hs12 : S12 0xd1bddb6a#32 (0xd1bddb6a#32 ^^^ 0xae95ddea#32)
      (0x78c59f89#32 ^^^ 0xe636123e#32) (0xb2d3f140#32 ^^^ 0xa3c41100#32) = 0xffbbafa2#32 := by decide +kernel
  refine ⟨⟨ha11L, ha11R, ha15L, ha15R, haD11⟩,
    ⟨hb11L, hb11R, hb15L, hb15R, hbD11, ?_, ?_⟩⟩
  · rw [hch]; decide +kernel
  · rw [hs12]; decide +kernel

/-! ## Part 3: Exact `b = 31` Algebraic `c31` Recovery Theorem -/

/-- **Theorem 3a (Exact MSB `Ch` Differential Identity for `b = 31`):**
    Flipping bit 31 of `e8L` changes `ch e8L e7 e6` modulo `2^32` by exactly `(e7 ^^^ e6) &&& 2^31`. -/
theorem b31_ch_msb_flip_diff (e8L e7 e6 : BitVec 32) :
    ch (e8L ^^^ 0x80000000#32) e7 e6 - ch e8L e7 e6 = (e7 ^^^ e6) &&& 0x80000000#32 := by
  rw [show (0x80000000#32 : BitVec 32) = H31 from rfl, b31_ch_flip_eq, flip_H31_sub_eq]

/-- **Theorem 3b (`lift_dc_pruned` `derive_b31_c31_bit` Exact Universal Soundness):**
    For ALL `2^224` inputs `(a5, e5, e6, e7, e8L, w9L, dw9) : (BitVec 32)^7` with
    `e8R = e8L ^^^ 0x80000000#32`, `w9R = w9L + dw9`, and FIPS-180-4 Step-9 `e9L, e9R`:
    `((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31)`. -/
theorem lift_dc_pruned_b31_c31_recovery
    (a5 e5 e6 e7 e8L w9L dw9 : BitVec 32) :
    let e8R := e8L ^^^ 0x80000000#32
    let w9R := w9L + dw9
    let e9L := a5 + e5 + S1 e8L + ch e8L e7 e6 + K9 + w9L
    let e9R := a5 + e5 + S1 e8R + ch e8R e7 e6 + K9 + w9R
    ((e9R - e9L - (S1 e8R - S1 e8L) - dw9) >>> 31) = ((e7 ^^^ e6) >>> 31) := by
  intro e8R w9R e9L e9R
  have hcancel : e9R - e9L - (S1 e8R - S1 e8L) - dw9 = ch e8R e7 e6 - ch e8L e7 e6 := by
    simp only [e9R, e9L, w9R]
    rw [bv_add_sub_add, bv_add_sub_cancel_left, bv_add_sub_add_right,
        bv_add_sub_add, bv_add_sub_add_left]
    rw [bv_sub_sub, BitVec.add_comm (S1 e8R - S1 e8L) (ch e8R e7 e6 - ch e8L e7 e6),
        BitVec.add_assoc (ch e8R e7 e6 - ch e8L e7 e6), bv_add_sub_cancel]
  rw [hcancel, show e8R = e8L ^^^ 0x80000000#32 from rfl, b31_ch_msb_flip_diff]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · have hge : 32 ≤ 31 + i := by omega
    simp [bv_getLsbD_of_ge _ hge]

/-! ## Part 4: Safe 4-Bitplane `sign_only` Soundness Theorem -/

/-- Semantics of a 4-bitplane mask `m : BitVec 4`: bit `(lb + 2*rb)` allows `(L, R) = (lb, rb)`. -/
def allows4bp (m : BitVec 4) (lb rb : Bool) : Bool :=
  m.getLsbD (lb.toNat + 2 * rb.toNat)

/-- Safe `sign_only` widening: widens concrete equal-bit masks `{0 (1), 1 (8), - (9)} -> '-' (9)`
    while preserving `'?'` (`0xF`) and all partial / active masks. -/
def safe_sign_only (m : BitVec 4) : BitVec 4 :=
  if m == 1#4 || m == 8#4 || m == 9#4 then 9#4 else m

/-- Buggy `sign_only` that collapses any mask intersecting `0x9` down to `0x9`, dropping active pairs. -/
def buggy_sign_only (m : BitVec 4) : BitVec 4 :=
  if (m &&& 9#4) != 0#4 then 9#4 else m

/-- **Theorem 4a (Monotone Over-Approximation of `safe_sign_only`):**
    For all `m : BitVec 4`, `m ⊆ safe_sign_only m` (`(m &&& safe_sign_only m) = m`),
    so `safe_sign_only` NEVER drops any satisfying bit-pair and NEVER introduces false UNSAT. -/
theorem safe_sign_only_monotone (m : BitVec 4) :
    (m &&& safe_sign_only m) = m := by
  revert m; decide +kernel

/-- **Theorem 4b (Semantic Soundness of `safe_sign_only` on `(L, R)` Pairs):** -/
theorem safe_sign_only_sound_semantics (m : BitVec 4) (lb rb : Bool) :
    allows4bp m lb rb = true → allows4bp (safe_sign_only m) lb rb = true := by
  revert m lb rb; decide +kernel

/-- **Theorem 4c (Strict Preservation of `'?'` (`0xF`), Partial Masks, and Idempotence):** -/
theorem safe_sign_only_preserves_open_partial_and_idempotent :
    safe_sign_only 0xF#4 = 0xF#4 ∧
    safe_sign_only 0#4 = 0#4 ∧
    (∀ m : BitVec 4, (m &&& 6#4) ≠ 0#4 → safe_sign_only m = m) ∧
    (∀ m : BitVec 4, safe_sign_only (safe_sign_only m) = safe_sign_only m) := by
  decide +kernel

/-- **Theorem 4d (Counterexample & Exact Violation Characterization of `buggy_sign_only`):**
    `buggy_sign_only` violates monotonicity on `'?'` (`0xF#4`, dropping `(true, false)` and `(false, true)`),
    and fails on EXACTLY the 9 masks with `(m &&& 9#4) ≠ 0#4 ∧ (m &&& 6#4) ≠ 0#4` —
    namely `0xF#4` (`'?'`) together with all 8 strict partial masks `{3, 5, 7, 10, 11, 12, 13, 14}`. -/
theorem buggy_sign_only_counterexample_and_exact_violations :
    ((0xF#4 &&& buggy_sign_only 0xF#4) ≠ 0xF#4 ∧
     allows4bp 0xF#4 true false = true ∧
     allows4bp (buggy_sign_only 0xF#4) true false = false) ∧
    (∀ m : BitVec 4,
      (m &&& buggy_sign_only m) ≠ m ↔ ((m &&& 9#4) ≠ 0#4 ∧ (m &&& 6#4) ≠ 0#4)) ∧
    ((List.finRange 16).filter (fun i =>
      let m := BitVec.ofNat 4 i.val; (m &&& buggy_sign_only m) != m)).length = 9 ∧
    ((List.finRange 16).filter (fun i =>
      let m := BitVec.ofNat 4 i.val; m != 0xF#4 && (m &&& buggy_sign_only m) != m)).length = 8 := by
  decide +kernel

-- Axiom audit (`SuperconductorAndD11`)
#print axioms lamb_s12_ch_support_mask_containment
#print axioms lamb_s12_ch_bit_characterization
#print axioms lamb_s12_ch_popcount_le
#print axioms lamb_b31_step9_exact_ctz6
#print axioms lamb_b31_xA10_zero_dE11_ctz_ge_6
#print axioms lamb_b31_ctz6_sharpness_witnesses
#print axioms cyberaxe_d11_exact_identity
#print axioms cyberaxe_d11_zero_iff_dA7_zero
#print axioms cyberaxe_d11_e15_link_identity
#print axioms cyberaxe_d11_190324_concrete_witness
#print axioms b31_ch_msb_flip_diff
#print axioms lift_dc_pruned_b31_c31_recovery
#print axioms safe_sign_only_monotone
#print axioms safe_sign_only_sound_semantics
#print axioms safe_sign_only_preserves_open_partial_and_idempotent
#print axioms buggy_sign_only_counterexample_and_exact_violations

end SuperconductorAndD11

namespace Bit13SuperMother

-- ============================================================================
-- Section 0: Pure-Kernel `BitVec 32` Group, Bit-Mask, and Rotation Helpers
-- ============================================================================

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_neg_add {w : Nat} (x y : BitVec w) : -(x + y) = (-x) + (-y) := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : x - y + y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_neg_add_self, BitVec.add_zero]

private theorem bv_eq_of_sub_eq_zero {w : Nat} {x y : BitVec w} (h : x - y = 0#w) : x = y := by
  have h1 : x = (x - y) + y := (bv_sub_add_cancel x y).symm
  rw [h1, h, BitVec.zero_add]

private theorem bv_xor_cancel_right {w : Nat} (x y : BitVec w) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_rotR_rotL_cancel (x : BitVec 32) (n : Nat) :
    (x.rotateRight n).rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  have hlt : n % 32 < 32 := Nat.mod_lt n (by omega)
  by_cases h1 : i < n % 32
  · have h2 : ¬ (32 - n % 32 + i < 32 - n % 32) := by omega
    have h3 : 32 - n % 32 + i < 32 := by omega
    simp [hi, h1, h2, h3]
  · have h2 : i - n % 32 < 32 - n % 32 := by omega
    have h3 : n % 32 + (i - n % 32) = i := by omega
    simp [hi, h1, h2, h3]

private theorem bv_and_one_eq_one_iff (x : BitVec 32) :
    (x &&& 1#32 = 1#32) ↔ x.getLsbD 0 = true := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
      simpa using h
    · simp [BitVec.getLsbD_one, hi0]

private theorem bv_and_one_eq_zero_iff (x : BitVec 32) :
    (x &&& 1#32 = 0#32) ↔ x.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      simpa using h
    · simp [BitVec.getLsbD_one, hi0]

private theorem bv_getLsbD_zero_eq_mod2 (x : BitVec 32) :
    x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  simp [BitVec.getLsbD, Nat.testBit_zero]

private theorem bv_sub_getLsbD_zero (x y : BitVec 32) :
    (x - y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  rw [bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2]
  have hsub : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := BitVec.toNat_sub x y
  have hy : y.toNat < 2 ^ 32 := y.isLt
  rw [hsub]
  have hmod : ((2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32) % 2 =
      (2 ^ 32 - y.toNat + x.toNat) % 2 := by omega
  rw [hmod]
  by_cases hx1 : x.toNat % 2 = 1 <;> by_cases hy1 : y.toNat % 2 = 1 <;>
    simp [hx1, hy1] <;> omega

private theorem bv_add_getLsbD_zero (x y : BitVec 32) :
    (x + y).getLsbD 0 = xor (x.getLsbD 0) (y.getLsbD 0) := by
  rw [bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2, bv_getLsbD_zero_eq_mod2]
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add x y
  rw [hadd]
  have hmod : ((x.toNat + y.toNat) % 2 ^ 32) % 2 = (x.toNat + y.toNat) % 2 := by omega
  rw [hmod]
  by_cases hx1 : x.toNat % 2 = 1 <;> by_cases hy1 : y.toNat % 2 = 1 <;>
    simp [hx1, hy1] <;> omega

private theorem bv_neg_getLsbD_zero (x : BitVec 32) :
    (-x).getLsbD 0 = x.getLsbD 0 := by
  have h : (-x) = 0#32 - x := by rw [bv_sub_eq, BitVec.zero_add]
  rw [h, bv_sub_getLsbD_zero]
  simp

private theorem bv_toNat_mod_eq_of_low_bits {k : Nat} (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · have := h i hi
    simp only [BitVec.getLsbD] at this
    simp [hi, this]
  · simp [hi]

private theorem bv_sub_low_bits_zero_of_eq {k : Nat} (hk : k ≤ 32) (x y : BitVec 32)
    (h : ∀ i, i < k → x.getLsbD i = y.getLsbD i) :
    ∀ i, i < k → (x - y).getLsbD i = false := by
  have hmod : x.toNat % 2 ^ k = y.toNat % 2 ^ k := bv_toNat_mod_eq_of_low_bits x y h
  have hdiv : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  rcases hdiv with ⟨q, hq⟩
  have hsub : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := BitVec.toNat_sub x y
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have hx0 : x.toNat = x.toNat / 2 ^ k * 2 ^ k + x.toNat % 2 ^ k := (Nat.div_add_mod' _ _).symm
  have hy0 : y.toNat = y.toNat / 2 ^ k * 2 ^ k + y.toNat % 2 ^ k := (Nat.div_add_mod' _ _).symm
  have hdvd_diff : 2 ^ k ∣ (2 ^ 32 - y.toNat + x.toNat) := by
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hq_eq : 2 ^ 32 = q * 2 ^ k := by rw [hq, Nat.mul_comm]
    have hqy : y.toNat / 2 ^ k ≤ q := by
      have : y.toNat / 2 ^ k * 2 ^ k ≤ q * 2 ^ k := by
        calc y.toNat / 2 ^ k * 2 ^ k ≤ y.toNat := Nat.div_mul_le_self _ _
          _ ≤ 2 ^ 32 := Nat.le_of_lt hy
          _ = q * 2 ^ k := hq_eq
      exact Nat.le_of_mul_le_mul_right this hpow_pos
    have hsum : 2 ^ 32 - y.toNat + x.toNat =
        (q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k := by
      rw [Nat.add_mul, Nat.sub_mul, ← hq_eq]
      omega
    exact ⟨q - y.toNat / 2 ^ k + x.toNat / 2 ^ k, by rw [Nat.mul_comm, ← hsum]⟩
  have hsub_mod : (x - y).toNat % 2 ^ k = 0 := by
    rw [hsub]
    have hdvd_32 : 2 ^ k ∣ 2 ^ 32 := ⟨q, hq⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdvd_32).mpr hdvd_diff)
  intro i hi
  have htb : ((x - y).toNat % 2 ^ k).testBit i = (x - y).toNat.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  rw [hsub_mod, Nat.zero_testBit] at htb
  simp only [BitVec.getLsbD]
  exact htb.symm

private theorem bv_and_mask_eq_imp_bits {k : Nat} {mask x y : BitVec 32}
    (hmask : ∀ i, i < k → mask.getLsbD i = true)
    (heq : x &&& mask = y &&& mask) :
    ∀ i, i < k → x.getLsbD i = y.getLsbD i := by
  intro i hi
  have h := congrArg (fun v : BitVec 32 => v.getLsbD i) heq
  simpa [BitVec.getLsbD_and, hmask i hi] using h

private theorem bv_and_mask_eq_zero_of_bits {k : Nat} {mask z : BitVec 32}
    (hmask_hi : ∀ i, i < 32 → k ≤ i → mask.getLsbD i = false)
    (hz : ∀ i, i < k → z.getLsbD i = false) :
    z &&& mask = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hz i hik]
  · simp [hmask_hi i hi (Nat.le_of_not_lt hik)]

private theorem mask13_bit_true : ∀ i, i < 13 → (0x1fff#32).getLsbD i = true := by
  intro i hi
  have h : (0x1fff#32).toNat = 2 ^ 13 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem mask13_bit_false : ∀ i, i < 32 → 13 ≤ i → (0x1fff#32).getLsbD i = false := by
  intro i _ hi2
  have h : (0x1fff#32).toNat = 2 ^ 13 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

private theorem mask22_bit_true : ∀ i, i < 22 → (0x3fffff#32).getLsbD i = true := by
  intro i hi
  have h : (0x3fffff#32).toNat = 2 ^ 22 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem mask22_bit_false : ∀ i, i < 32 → 22 ≤ i → (0x3fffff#32).getLsbD i = false := by
  intro i _ hi2
  have h : (0x3fffff#32).toNat = 2 ^ 22 - 1 := rfl
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

private theorem bv_single_bit_getLsbD_ne (a : BitVec 32) (k : Nat) (hk : k < 32) :
    (a ^^^ (1#32 <<< k)).getLsbD k = !(a.getLsbD k) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  simp [hk]

private theorem bv_single_bit_getLsbD_other (a : BitVec 32) (k i : Nat)
    (hi : i < 32) (hne : i ≠ k) :
    (a ^^^ (1#32 <<< k)).getLsbD i = a.getLsbD i := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases hle : k ≤ i
  · have hsub_ne : i - k ≠ 0 := by omega
    simp [hi, BitVec.getLsbD_one, hsub_ne]
  · have hlt : i < k := by omega
    simp [hi, hlt]

-- ============================================================================
-- Section 1: Part A — SHA-256 `Sigma0`, `Maj`, Step 11 `dE11`, and Wave 42 Laws
-- ============================================================================

/-- FIPS-180-4 SHA-256 `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`. -/
def Sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- FIPS-180-4 SHA-256 majority function `Maj(a, b, c) = (a ∧ b) ⊕ (a ∧ c) ⊕ (b ∧ c)`. -/
def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- SHA-256 Step 11 `E₁₁` expressed via `A₁₁, D₁₀ (= A₇), A₁₀, A₉, A₈`:
    since `A₁₁ = T₁ + Σ₀(A₁₀) + Maj(A₁₀, A₉, A₈)` and `E₁₁ = D₁₀ + T₁`,
    `E₁₁ = A₁₁ + D₁₀ - Σ₀(A₁₀) - Maj(A₁₀, A₉, A₈)`. -/
def step11E (a11 a10 a9 a8 d10 : BitVec 32) : BitVec 32 :=
  a11 + d10 - Sigma0 a10 - Maj a10 a9 a8

/-- Step 11 modular difference `dE₁₁ = E₁₁R - E₁₁L`. -/
def step11_dE (a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L : BitVec 32) : BitVec 32 :=
  step11E a11R a10R a9R a8R d10R - step11E a11L a10L a9L a8L d10L

private theorem sigma0_bit0 (x : BitVec 32) :
    (Sigma0 x).getLsbD 0 = xor (xor (x.getLsbD 2) (x.getLsbD 13)) (x.getLsbD 22) := by
  simp [Sigma0]

private theorem sigma0_flip_rot_bit_odd (a : BitVec 32) (k : Nat)
    (hk : k = 2 ∨ k = 13 ∨ k = 22) :
    ((Sigma0 (a ^^^ (1#32 <<< k)) - Sigma0 a) &&& 1#32) = 1#32 := by
  rw [bv_and_one_eq_one_iff, bv_sub_getLsbD_zero, sigma0_bit0, sigma0_bit0]
  rcases hk with rfl | rfl | rfl
  · rw [bv_single_bit_getLsbD_ne a 2 (by omega),
        bv_single_bit_getLsbD_other a 2 13 (by omega) (by omega),
        bv_single_bit_getLsbD_other a 2 22 (by omega) (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl
  · rw [bv_single_bit_getLsbD_other a 13 2 (by omega) (by omega),
        bv_single_bit_getLsbD_ne a 13 (by omega),
        bv_single_bit_getLsbD_other a 13 22 (by omega) (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl
  · rw [bv_single_bit_getLsbD_other a 22 2 (by omega) (by omega),
        bv_single_bit_getLsbD_other a 22 13 (by omega) (by omega),
        bv_single_bit_getLsbD_ne a 22 (by omega)]
    cases a.getLsbD 2 <;> cases a.getLsbD 13 <;> cases a.getLsbD 22 <;> rfl

private theorem maj_bit_congr {aR aL bR bL cR cL : BitVec 32} {i : Nat}
    (ha : aR.getLsbD i = aL.getLsbD i)
    (hb : bR.getLsbD i = bL.getLsbD i)
    (hc : cR.getLsbD i = cL.getLsbD i) :
    (Maj aR bR cR).getLsbD i = (Maj aL bL cL).getLsbD i := by
  simp [Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb, hc]

/-- **Exact Step 11 `dE₁₁` Modular Expansion:**
    `dE₁₁ = -(Σ₀(A₁₀R) - Σ₀(A₁₀L)) - (Maj(A₁₀R, A₉R, A₈R) - Maj(A₁₀L, A₉L, A₈L)) + (A₁₁R - A₁₁L) + (D₁₀R - D₁₀L)`. -/
theorem step11_dE_decomp (a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L : BitVec 32) :
    step11_dE a11R a11L a10R a10L a9R a9L a8R a8L d10R d10L =
      -(Sigma0 a10R - Sigma0 a10L)
      - (Maj a10R a9R a8R - Maj a10L a9L a8L)
      + (a11R - a11L)
      + (d10R - d10L) := by
  simp only [step11_dE, step11E, bv_sub_eq, bv_neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Wave 42 `xA10 = 0x2000` (`1 << 13`) Odd-`dΣ₀` Theorem:**
    For ALL `a : BitVec 32`, flipping bit 13 flips bit 0 of `Σ₀(a)` via `ROTR¹³`,
    so `(Σ₀(a ⊕ 0x2000) - Σ₀(a)) ∧ 1 = 1` unconditionally. -/
theorem bit13_sigma0_bit0_odd (a : BitVec 32) :
    ((Sigma0 (a ^^^ 0x2000#32) - Sigma0 a) &&& 1#32) = 1#32 := by
  have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
  rw [hmask]
  exact sigma0_flip_rot_bit_odd a 13 (Or.inr (Or.inl rfl))

/-- **Wave 42 `xA10 = 0x2000` (`1 << 13`) Low-13-Bit Zero-`dMaj` Theorem:**
    Whenever `A₉` and `A₈` agree on bits `0..12` (`&&& 0x1fff`), flipping bit 13
    of `A₁₀` induces ZERO carry/difference in `Maj(A₁₀, A₉, A₈)` across ALL
    13 low bits `0..12`. -/
theorem bit13_maj_low13_zero (a a9R a9L a8R a8L : BitVec 32)
    (h9 : a9R &&& 0x1fff#32 = a9L &&& 0x1fff#32)
    (h8 : a8R &&& 0x1fff#32 = a8L &&& 0x1fff#32) :
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L) &&& 0x1fff#32) = 0#32 := by
  have h9b := bv_and_mask_eq_imp_bits mask13_bit_true h9
  have h8b := bv_and_mask_eq_imp_bits mask13_bit_true h8
  have hmaj : ∀ i, i < 13 → (Maj (a ^^^ 0x2000#32) a9R a8R).getLsbD i = (Maj a a9L a8L).getLsbD i := by
    intro i hi
    have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
    have ha : (a ^^^ 0x2000#32).getLsbD i = a.getLsbD i := by
      rw [hmask]
      exact bv_single_bit_getLsbD_other a 13 i (by omega) (by omega)
    exact maj_bit_congr ha (h9b i hi) (h8b i hi)
  have hzero := bv_sub_low_bits_zero_of_eq (k := 13) (by omega) _ _ hmaj
  exact bv_and_mask_eq_zero_of_bits mask13_bit_false hzero

/-- **Wave 42 `xA10 = 0x2000` Guarantees `ctz(dE₁₁) = 0` (Even Spine Parity Form):**
    Even under arbitrary spine differences `(dA₁₁, dD₁₀)` with even sum parity
    and matching bit 0 on `(A₉, A₈)`, flipping bit 13 of `A₁₀` forces `dE₁₁` odd. -/
theorem bit13_ctz_dE11_zero_of_even_spine
    (a11R a11L a a9R a9L a8R a8L d10R d10L : BitVec 32)
    (h9 : a9R &&& 1#32 = a9L &&& 1#32)
    (h8 : a8R &&& 1#32 = a8L &&& 1#32)
    (hspine : (((a11R - a11L) + (d10R - d10L)) &&& 1#32) = 0#32) :
    (step11_dE a11R a11L (a ^^^ 0x2000#32) a a9R a9L a8R a8L d10R d10L &&& 1#32) = 1#32 := by
  have hs0 : (Sigma0 (a ^^^ 0x2000#32) - Sigma0 a).getLsbD 0 = true :=
    (bv_and_one_eq_one_iff _).mp (bit13_sigma0_bit0_odd a)
  have h9_0 : a9R.getLsbD 0 = a9L.getLsbD 0 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h9
    simpa [BitVec.getLsbD_and] using this
  have h8_0 : a8R.getLsbD 0 = a8L.getLsbD 0 := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) h8
    simpa [BitVec.getLsbD_and] using this
  have ha_0 : (a ^^^ 0x2000#32).getLsbD 0 = a.getLsbD 0 := by
    have hmask : (0x2000#32 : BitVec 32) = 1#32 <<< 13 := rfl
    rw [hmask]
    exact bv_single_bit_getLsbD_other a 13 0 (by omega) (by omega)
  have hmaj_0 : (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L).getLsbD 0 = false := by
    rw [bv_sub_getLsbD_zero, maj_bit_congr ha_0 h9_0 h8_0]
    exact Bool.xor_self _
  have hsp_0 : ((a11R - a11L) + (d10R - d10L)).getLsbD 0 = false :=
    (bv_and_one_eq_zero_iff _).mp hspine
  rw [step11_dE_decomp, bv_and_one_eq_one_iff]
  have hrearr :
      -(Sigma0 (a ^^^ 0x2000#32) - Sigma0 a)
        - (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L)
        + (a11R - a11L) + (d10R - d10L) =
      (-(Sigma0 (a ^^^ 0x2000#32) - Sigma0 a)
        - (Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L))
      + ((a11R - a11L) + (d10R - d10L)) := by
    simp only [bv_sub_eq]; ac_rfl
  rw [hrearr, bv_add_getLsbD_zero, bv_sub_getLsbD_zero, bv_neg_getLsbD_zero, hs0, hmaj_0, hsp_0]
  rfl

/-- **Wave 42 `xA10 = 0x2000` Guarantees `ctz(dE₁₁) = 0` (`dA₁₁ = dD₁₀ = 0` Form):**
    Combining `bit13_sigma0_bit0_odd` and `bit13_maj_low13_zero`, whenever `A₁₁`
    and `D₁₀ (= A₇)` match and `A₉, A₈` agree on bits `0..12`, `dE₁₁` is
    unconditionally odd (`dE₁₁ ∧ 1 = 1`, i.e. `ctz(dE₁₁) = 0`). -/
theorem bit13_guarantees_ctz_dE11_zero
    (a11 a a9R a9L a8R a8L d10 : BitVec 32)
    (h9 : a9R &&& 0x1fff#32 = a9L &&& 0x1fff#32)
    (h8 : a8R &&& 0x1fff#32 = a8L &&& 0x1fff#32) :
    (step11_dE a11 a11 (a ^^^ 0x2000#32) a a9R a9L a8R a8L d10 d10 &&& 1#32) = 1#32 := by
  have h9_0 : a9R &&& 1#32 = a9L &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hb := bv_and_mask_eq_imp_bits mask13_bit_true h9 0 (by omega)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hb]
    · simp [BitVec.getLsbD_one, hi0]
  have h8_0 : a8R &&& 1#32 = a8L &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hb := bv_and_mask_eq_imp_bits mask13_bit_true h8 0 (by omega)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hb]
    · simp [BitVec.getLsbD_one, hi0]
  have hsp : (((a11 - a11) + (d10 - d10)) &&& 1#32) = 0#32 := by
    simp [BitVec.sub_self]
  exact bit13_ctz_dE11_zero_of_even_spine a11 a11 a a9R a9L a8R a8L d10 d10 h9_0 h8_0 hsp

/-- **Wave 42 `xA10 = 0x00400000` (`1 << 22`) Super-Mother Sister Theorem:**
    Flipping bit 22 flips bit 0 of `Σ₀(a)` via `ROTR²²` unconditionally AND
    leaves `Maj(A₁₀, A₉, A₈)` difference identically zero across ALL 22 low bits
    `0..21` (`&&& 0x3fffff = 0`) whenever `A₉, A₈` agree on bits `0..21`. -/
theorem bit22_sigma0_bit0_odd_and_maj_low22_zero (a a9R a9L a8R a8L : BitVec 32)
    (h9 : a9R &&& 0x3fffff#32 = a9L &&& 0x3fffff#32)
    (h8 : a8R &&& 0x3fffff#32 = a8L &&& 0x3fffff#32) :
    ((Sigma0 (a ^^^ 0x00400000#32) - Sigma0 a) &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x00400000#32) a9R a8R - Maj a a9L a8L) &&& 0x3fffff#32) = 0#32 := by
  have hmask : (0x00400000#32 : BitVec 32) = 1#32 <<< 22 := rfl
  refine ⟨?_, ?_⟩
  · rw [hmask]
    exact sigma0_flip_rot_bit_odd a 22 (Or.inr (Or.inr rfl))
  · have h9b := bv_and_mask_eq_imp_bits mask22_bit_true h9
    have h8b := bv_and_mask_eq_imp_bits mask22_bit_true h8
    have hmaj : ∀ i, i < 22 →
        (Maj (a ^^^ 0x00400000#32) a9R a8R).getLsbD i = (Maj a a9L a8L).getLsbD i := by
      intro i hi
      have ha : (a ^^^ 0x00400000#32).getLsbD i = a.getLsbD i := by
        rw [hmask]
        exact bv_single_bit_getLsbD_other a 22 i (by omega) (by omega)
      exact maj_bit_congr ha (h9b i hi) (h8b i hi)
    have hzero := bv_sub_low_bits_zero_of_eq (k := 22) (by omega) _ _ hmaj
    exact bv_and_mask_eq_zero_of_bits mask22_bit_false hzero

/-- **Wave 42 `xA10 = 0x00400000` Guarantees `ctz(dE₁₁) = 0` (`dA₁₁ = dD₁₀ = 0` Form):**
    Bit-22 companion to `bit13_guarantees_ctz_dE11_zero`. -/
theorem bit22_guarantees_ctz_dE11_zero
    (a11 a a9R a9L a8R a8L d10 : BitVec 32)
    (h9 : a9R &&& 0x3fffff#32 = a9L &&& 0x3fffff#32)
    (h8 : a8R &&& 0x3fffff#32 = a8L &&& 0x3fffff#32) :
    (step11_dE a11 a11 (a ^^^ 0x00400000#32) a a9R a9L a8R a8L d10 d10 &&& 1#32) = 1#32 := by
  have hboth := bit22_sigma0_bit0_odd_and_maj_low22_zero a a9R a9L a8R a8L h9 h8
  have hs0 : (Sigma0 (a ^^^ 0x00400000#32) - Sigma0 a).getLsbD 0 = true :=
    (bv_and_one_eq_one_iff _).mp hboth.1
  have hmaj_0 : (Maj (a ^^^ 0x00400000#32) a9R a8R - Maj a a9L a8L).getLsbD 0 = false := by
    have := congrArg (fun v : BitVec 32 => v.getLsbD 0) hboth.2
    simpa [BitVec.getLsbD_and, mask22_bit_true 0 (by omega)] using this
  rw [step11_dE_decomp, bv_and_one_eq_one_iff]
  simp only [BitVec.sub_self, BitVec.add_zero]
  rw [bv_sub_getLsbD_zero, bv_neg_getLsbD_zero, hs0, hmaj_0]
  rfl

/-- **Why `1 << 13` and `1 << 22` Strictly Dominate `1 << 2`:**
    Flipping bit 2 (`0x00000004`) also guarantees odd `dΣ₀` via `ROTR²` for ALL
    `a : BitVec 32`, BUT injects nonzero `dMaj` already at bit 2
    (witnessed by `a = 0, a9 = 4, a8 = 0`). -/
theorem bit2_sigma0_bit0_odd_but_maj_bit2_nonzero :
    (∀ a : BitVec 32, ((Sigma0 (a ^^^ 0x00000004#32) - Sigma0 a) &&& 1#32) = 1#32) ∧
    (∃ a a9 a8 : BitVec 32,
      ((Maj (a ^^^ 0x00000004#32) a9 a8 - Maj a a9 a8) &&& 0x00000004#32) ≠ 0#32) := by
  refine ⟨?_, ⟨0#32, 4#32, 0#32, by decide⟩⟩
  intro a
  have hmask : (0x00000004#32 : BitVec 32) = 1#32 <<< 2 := rfl
  rw [hmask]
  exact sigma0_flip_rot_bit_odd a 2 (Or.inl rfl)

/-- **Syzygy Zero-Propagation Law:**
    Whenever `dW₁₈ - dW₂₇ = 0`, vanishing of `dW₁₈` is equivalent to vanishing of `dW₂₇`. -/
theorem syz_zero_kills_dW27_for_free (dW18 dW27 : BitVec 32)
    (h : dW18 - dW27 = 0#32) :
    dW18 = 0#32 ↔ dW27 = 0#32 := by
  have heq : dW18 = dW27 := bv_eq_of_sub_eq_zero h
  subst heq
  exact Iff.rfl

/-- **Part A Concrete Non-Vacuous Witness Theorem:**
    Verifies concrete inputs for `1 << 13` (with `A₉, A₈` agreeing on bits `0..12`
    yet differing at bits `13` and `15`), `1 << 22` (agreeing on `0..21` yet
    differing at bits `22` and `24`), and `1 << 2` (nonzero bit-2 `dMaj`). -/
theorem partA_super_mother_witness_nonvacuous :
    let a := 0x12345678#32
    let a9L := 0x00001234#32
    let a9R := 0x00003234#32
    let a8L := 0x00000567#32
    let a8R := 0x00008567#32
    let b9L := 0x00123456#32
    let b9R := 0x00523456#32
    let b8L := 0x00056789#32
    let b8R := 0x01056789#32
    a9R ≠ a9L ∧
    a8R ≠ a8L ∧
    (step11_dE 0x99887766#32 0x99887766#32 (a ^^^ 0x2000#32) a a9R a9L a8R a8L
      0x55443322#32 0x55443322#32 &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L) &&& 0x1fff#32) = 0#32 ∧
    ((Maj (a ^^^ 0x2000#32) a9R a8R - Maj a a9L a8L)) ≠ 0#32 ∧
    b9R ≠ b9L ∧
    b8R ≠ b8L ∧
    (step11_dE 0x99887766#32 0x99887766#32 (a ^^^ 0x00400000#32) a b9R b9L b8R b8L
      0x55443322#32 0x55443322#32 &&& 1#32) = 1#32 ∧
    ((Maj (a ^^^ 0x00400000#32) b9R b8R - Maj a b9L b8L) &&& 0x3fffff#32) = 0#32 ∧
    ((Maj (a ^^^ 0x00400000#32) b9R b8R - Maj a b9L b8L)) ≠ 0#32 ∧
    ((Maj (0#32 ^^^ 4#32) 4#32 0#32 - Maj 0#32 4#32 0#32) &&& 4#32) = 4#32 := by
  decide

-- Axiom audit (`Bit13SuperMother`)
#print axioms step11_dE_decomp
#print axioms bit13_sigma0_bit0_odd
#print axioms bit13_maj_low13_zero
#print axioms bit13_ctz_dE11_zero_of_even_spine
#print axioms bit13_guarantees_ctz_dE11_zero
#print axioms bit22_sigma0_bit0_odd_and_maj_low22_zero
#print axioms bit22_guarantees_ctz_dE11_zero
#print axioms bit2_sigma0_bit0_odd_but_maj_bit2_nonzero
#print axioms syz_zero_kills_dW27_for_free
#print axioms partA_super_mother_witness_nonvacuous

end Bit13SuperMother

end Sha256R39SuperconductorBit13AndD11

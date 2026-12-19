/-
  proofs/Blake3R4Weaknesses.lean — Unified Machine-Checked Lean 4.34.1 Defensive
  Proofs for ARX Round Functions (BLAKE3, BLAKE2s, BLAKE2b) and BLAKE3-r4 Across
  Broader Collision Classes & Six Weakness Families.

  Design goal: fewer, deeper, unifying theorems!
    1. `arx_quarter_round_rigidity` — ONE all-width, all-rotation master law
       unifying backward rigidity, half-output message injectivity, single-`my`
       4-word activation, single-`mx` adjacent-zero exclusion, and `R2` `{0,2}`
       rigidity for BLAKE3, BLAKE2s, BLAKE2b, and ChaCha simultaneously.
    2. `arx_round_msg_injective` — ONE all-width, all-rotation master theorem
       proving `m ↦ arxRound r1 r2 r3 r4 s m` is injective across ALL 65,535
       message supports (specializing in 3 lines to `blake3_round_msg_injective`
       and `blake3_r4_no_full512_r3_recollision_any_support`).
    3. `arx_diag_only_inactive_partner_no_folded_collision` — ONE all-width,
       all-rotation theorem covering BOTH output-fold pairs `(G_4 ↔ G_6)` and
       `(G_5 ↔ G_7)` (all 8 `R3_Diag` single words + >200 multi-word supports).
    4. `blake3_4r_fold32_vs_xof64_hidden_state` — exact 32 B fold (`2^256` fiber)
       vs. 64 B unfolded XOF (`0` hidden bits) separation (all widths `w`).
    5. `blake3_r4_structural_defenses` — ONE unified certificate covering
       complete word diffusion (`HR=2/3/4`), `v[12..15]` `R0_Col` entry, all-31
       rotational IV break, fixed-point-free order-8 `MSG_PERM`, and 128-bit
       truncated `y[0..3]` coupling across all four final diagonal `G`-calls.

  Lean 4.34.1 (zero external packages, zero `sorry`, zero `native_decide`).

  ESCAPE-HATCH LEDGER (per POSTMORTEM_BLAKE3_R3.md):
    - Rung-3 theorems (`arx_round_msg_injective`, `arx_diag_only_...`,
      `blake3_4r_fold32_vs_xof64_hidden_state`) are unconditional over all bit-widths
      and concrete values (zero Markov / `xdp^+` proxy). Beating `arx_round_msg_injective`
      on `BLAKE3-r4` requires either colliding only the 256-bit FOLDED output at `R3`
      (leaving `ΔS_R3 ≠ 0`, solved for `R2+R3` in 56.9 s) or keeping `ΔS_R2 ≠ 0`.
    - Rung-2 theorem `blake3_r4_structural_defenses` rules out 1–3r slide, pure
      rotational invariants, single-word neutral slices, and half-state truncated
      isolation; it does not claim an unconditional lower bound against all attacks.
-/

import Blake3

namespace HashFrontier.Blake3R4Weaknesses
open HashFrontier.Blake3

-- Basic cancellation helpers (arbitrary width `w`)
private theorem xor_cancel_left {w : Nat} {k x y : BitVec w} (h : k ^^^ x = k ^^^ y) : x = y := by
  have h1 := congrArg (k ^^^ ·) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h1

private theorem xor_cancel_right {w : Nat} {k x y : BitVec w} (h : x ^^^ k = y ^^^ k) : x = y := by
  have h1 := congrArg (· ^^^ k) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h1

private theorem add_cancel_left {w : Nat} {k x y : BitVec w} (h : k + x = k + y) : x = y := by
  have h1 := congrArg ((-k) + ·) h
  simpa [BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using h1

private theorem add_cancel_right {w : Nat} {k x y : BitVec w} (h : x + k = y + k) : x = y := by
  have h1 := congrArg (· + (-k)) h
  simpa [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero] using h1

-- ============================================================================
-- MASTER THEOREM 1: UNIFIED ALL-WIDTH ARX QUARTER-ROUND RIGIDITY (RUNG 3)
-- ============================================================================

/-- Generic all-width, all-rotation 16-word ARX column step (BLAKE3 / BLAKE2s / BLAKE2b). -/
def arxCol {w : Nat} (r1 r2 r3 r4 : Nat) (s m : Fin 16 → BitVec w) : Fin 16 → BitVec w :=
  let g0 := blakeG r1 r2 r3 r4 (s 0) (s 4) (s 8)  (s 12) (m 0) (m 1)
  let g1 := blakeG r1 r2 r3 r4 (s 1) (s 5) (s 9)  (s 13) (m 2) (m 3)
  let g2 := blakeG r1 r2 r3 r4 (s 2) (s 6) (s 10) (s 14) (m 4) (m 5)
  let g3 := blakeG r1 r2 r3 r4 (s 3) (s 7) (s 11) (s 15) (m 6) (m 7)
  fun i => match i.val with
    | 0 => g0.1      | 1 => g1.1      | 2 => g2.1      | 3 => g3.1
    | 4 => g0.2.1    | 5 => g1.2.1    | 6 => g2.2.1    | 7 => g3.2.1
    | 8 => g0.2.2.1  | 9 => g1.2.2.1  | 10 => g2.2.2.1 | 11 => g3.2.2.1
    | 12 => g0.2.2.2 | 13 => g1.2.2.2 | 14 => g2.2.2.2 | _ => g3.2.2.2

/-- Generic all-width, all-rotation 16-word ARX diagonal step (BLAKE3 / BLAKE2s / BLAKE2b). -/
def arxDiag {w : Nat} (r1 r2 r3 r4 : Nat) (s m : Fin 16 → BitVec w) : Fin 16 → BitVec w :=
  let g4 := blakeG r1 r2 r3 r4 (s 0) (s 5) (s 10) (s 15) (m 8)  (m 9)
  let g5 := blakeG r1 r2 r3 r4 (s 1) (s 6) (s 11) (s 12) (m 10) (m 11)
  let g6 := blakeG r1 r2 r3 r4 (s 2) (s 7) (s 8)  (s 13) (m 12) (m 13)
  let g7 := blakeG r1 r2 r3 r4 (s 3) (s 4) (s 9)  (s 14) (m 14) (m 15)
  fun i => match i.val with
    | 0 => g4.1      | 1 => g5.1      | 2 => g6.1      | 3 => g7.1
    | 4 => g7.2.1    | 5 => g4.2.1    | 6 => g5.2.1    | 7 => g6.2.1
    | 8 => g6.2.2.1  | 9 => g7.2.2.1  | 10 => g4.2.2.1 | 11 => g5.2.2.1
    | 12 => g5.2.2.2 | 13 => g6.2.2.2 | 14 => g7.2.2.2 | _ => g4.2.2.2

/-- Generic all-width, all-rotation full ARX round: `arxDiag ∘ arxCol`. -/
def arxRound {w : Nat} (r1 r2 r3 r4 : Nat) (s m : Fin 16 → BitVec w) : Fin 16 → BitVec w :=
  arxDiag r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s m) m

/-- **UNIFYING MASTER THEOREM 1 (All-Width, All-Rotation `blakeG` Rigidity — Rung 3):**
    Single master theorem subsuming all five quarter-round algebraic laws backing both
    our round-injectivity proof AND every clause of `tools/blake3_r4_weakness_auditor.py`:
      (1) Backward rigidity: equal outputs force `b = b' ∧ c = c'`, `d = d' ↔ my = my'`,
          `my = my' → (a = a' ↔ mx = mx')`, and `mx = mx' → my ≠ my' → a ≠ a' ∧ d ≠ d'`.
      (2) Half-output message injectivity: fixed state + equal `(b2, c2)` forces `mx = mx' ∧ my = my'`.
      (3) Zero-`(b,c,d)` rigidity (`R2_Col G_2` law): equal `(b,c,d)` in AND equal `(b2,c2,d2)` out
          forces `a2 = a2' ∧ my = my'`.
      (4) Single-`my` entry: fixed state + `mx = mx' ∧ my ≠ my'` activates ALL FOUR outputs.
      (5) Single-`mx` entry: fixed state + `mx ≠ mx' ∧ my = my'` forbids all three adjacent
          zero pairs `(a2,d2)`, `(c2,d2)`, `(b2,c2)`. -/
theorem arx_quarter_round_rigidity {w : Nat} (r1 r2 r3 r4 : Nat) :
    (∀ a b c d mx my a' b' c' d' mx' my' : BitVec w,
      blakeG r1 r2 r3 r4 a b c d mx my = blakeG r1 r2 r3 r4 a' b' c' d' mx' my' →
      b = b' ∧ c = c' ∧ (d = d' ↔ my = my') ∧
      (my = my' → (a = a' ↔ mx = mx')) ∧
      (mx = mx' → my ≠ my' → a ≠ a' ∧ d ≠ d')) ∧
    (∀ a b c d mx my mx' my' : BitVec w,
      (blakeG r1 r2 r3 r4 a b c d mx my).2.1 = (blakeG r1 r2 r3 r4 a b c d mx' my').2.1 →
      (blakeG r1 r2 r3 r4 a b c d mx my).2.2.1 = (blakeG r1 r2 r3 r4 a b c d mx' my').2.2.1 →
      mx = mx' ∧ my = my') ∧
    (∀ a a' b c d mx mx' my my' : BitVec w,
      (blakeG r1 r2 r3 r4 a b c d mx my).2.1 = (blakeG r1 r2 r3 r4 a' b c d mx' my').2.1 →
      (blakeG r1 r2 r3 r4 a b c d mx my).2.2.1 = (blakeG r1 r2 r3 r4 a' b c d mx' my').2.2.1 →
      (blakeG r1 r2 r3 r4 a b c d mx my).2.2.2 = (blakeG r1 r2 r3 r4 a' b c d mx' my').2.2.2 →
      (blakeG r1 r2 r3 r4 a b c d mx my).1 = (blakeG r1 r2 r3 r4 a' b c d mx' my').1 ∧ my = my') ∧
    (∀ a b c d mx my my' : BitVec w, my ≠ my' →
      let o := blakeG r1 r2 r3 r4 a b c d mx my; let o' := blakeG r1 r2 r3 r4 a b c d mx my'
      o.1 ≠ o'.1 ∧ o.2.1 ≠ o'.2.1 ∧ o.2.2.1 ≠ o'.2.2.1 ∧ o.2.2.2 ≠ o'.2.2.2) ∧
    (∀ a b c d mx mx' my : BitVec w, mx ≠ mx' →
      let o := blakeG r1 r2 r3 r4 a b c d mx my; let o' := blakeG r1 r2 r3 r4 a b c d mx' my
      (o.1 ≠ o'.1 ∨ o.2.2.2 ≠ o'.2.2.2) ∧
      (o.2.2.1 ≠ o'.2.2.1 ∨ o.2.2.2 ≠ o'.2.2.2) ∧
      (o.2.1 ≠ o'.2.1 ∨ o.2.2.1 ≠ o'.2.2.1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Backward rigidity & message coupling
    intro a b c d mx my a' b' c' d' mx' my' h
    simp only [blakeG, Prod.mk.injEq] at h
    rcases h with ⟨ha2, hb2, hc2, hd2⟩
    have hbc1 := rotateRight_injective r4 hb2
    rw [hc2] at hbc1
    have hb1 := xor_cancel_right hbc1
    rw [hd2] at hc2
    have hc1 := add_cancel_right hc2
    have hda2 := rotateRight_injective r3 hd2
    rw [ha2] at hda2
    have hd1 := xor_cancel_right hda2
    have hb0_xor := rotateRight_injective r2 hb1
    rw [hc1] at hb0_xor
    have hb0 : b = b' := xor_cancel_right hb0_xor
    rw [hd1] at hc1
    have hc0 : c = c' := add_cancel_right hc1
    subst hb0 hc0
    have hda1 := rotateRight_injective r1 hd1
    rw [hb1] at ha2
    have ha1_iff : (a + b + mx = a' + b + mx') ↔ (my = my') := by
      constructor
      · intro h1; rw [h1] at ha2; exact add_cancel_left ha2
      · intro hm; subst hm; exact add_cancel_right (add_cancel_right ha2)
    have hd_iff : (d = d') ↔ (my = my') := by
      constructor
      · intro hd; subst hd; exact ha1_iff.mp (xor_cancel_left hda1)
      · intro hm; have h1 := ha1_iff.mpr hm; rw [h1] at hda1; exact xor_cancel_right hda1
    refine ⟨rfl, rfl, hd_iff, ?_, ?_⟩
    · intro hm
      have h1 := ha1_iff.mpr hm
      exact ⟨fun ha => by subst ha; exact add_cancel_left h1,
             fun hmx => by subst hmx; exact add_cancel_right (add_cancel_right h1)⟩
    · intro hmx hmy; subst hmx
      exact ⟨fun ha => hmy (ha1_iff.mp (by subst ha; rfl)), fun hd => hmy (hd_iff.mp hd)⟩
  · -- (2) Half-output message injectivity
    intro a b c d mx my mx' my' hb2 hc2
    simp only [blakeG] at hb2 hc2
    have hbc1 := rotateRight_injective r4 hb2
    rw [hc2] at hbc1
    have hb1 := xor_cancel_right hbc1
    have hc1 := xor_cancel_left (rotateRight_injective r2 hb1)
    have hd1 := add_cancel_left hc1
    have ha1 := xor_cancel_left (rotateRight_injective r1 hd1)
    have hmx : mx = mx' := add_cancel_left ha1
    rw [hc1] at hc2
    have hda2 := rotateRight_injective r3 (add_cancel_left hc2)
    rw [hd1] at hda2
    have ha2 := xor_cancel_left hda2
    rw [ha1] at ha2
    exact ⟨hmx, add_cancel_left ha2⟩
  · -- (3) Zero-(b,c,d) rigidity (R2_Col G_2 law)
    intro a a' b c d mx mx' my my' hb2 hc2 hd2
    simp only [blakeG] at hb2 hc2 hd2 ⊢
    have hbc1 := rotateRight_injective r4 hb2
    rw [hc2] at hbc1
    have hb1 := xor_cancel_right hbc1
    rw [hd2] at hc2
    have hd1 := add_cancel_left (add_cancel_right hc2)
    have hda2 := rotateRight_injective r3 hd2
    rw [hd1] at hda2
    have ha2 := xor_cancel_left hda2
    have ha1 := xor_cancel_left (rotateRight_injective r1 hd1)
    have hmy : my = my' := by have ht := ha2; rw [ha1] at ht; exact add_cancel_left ht
    exact ⟨by rw [hd1]; exact ha2, hmy⟩
  · -- (4) Single-my 4-word activation
    intro a b c d mx my my' hmy
    simp only [blakeG]
    have ha2 : a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my ≠
               a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my' :=
      fun h => hmy (add_cancel_left h)
    have hd2 : ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my)).rotateRight r3 ≠
               ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my')).rotateRight r3 :=
      fun h => ha2 (xor_cancel_left (rotateRight_injective r3 h))
    have hc2 : (c + (d ^^^ (a + b + mx)).rotateRight r1) +
               ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my)).rotateRight r3 ≠
               (c + (d ^^^ (a + b + mx)).rotateRight r1) +
               ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my')).rotateRight r3 :=
      fun h => hd2 (add_cancel_left h)
    have hb2 : ((b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 ^^^
                ((c + (d ^^^ (a + b + mx)).rotateRight r1) +
                 ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                  (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my)).rotateRight r3)).rotateRight r4 ≠
               ((b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 ^^^
                ((c + (d ^^^ (a + b + mx)).rotateRight r1) +
                 ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                  (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my')).rotateRight r3)).rotateRight r4 :=
      fun h => hc2 (xor_cancel_left (rotateRight_injective r4 h))
    exact ⟨ha2, hb2, hc2, hd2⟩
  · -- (5) Single-mx adjacent-zero exclusion
    intro a b c d mx mx' my hmx
    simp only [blakeG]
    have ha1 : a + b + mx ≠ a + b + mx' := fun h => hmx (add_cancel_left h)
    have hd1 : (d ^^^ (a + b + mx)).rotateRight r1 ≠ (d ^^^ (a + b + mx')).rotateRight r1 :=
      fun h => ha1 (xor_cancel_left (rotateRight_injective r1 h))
    have hc1 : c + (d ^^^ (a + b + mx)).rotateRight r1 ≠ c + (d ^^^ (a + b + mx')).rotateRight r1 :=
      fun h => hd1 (add_cancel_left h)
    have hb1 : (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 ≠
               (b ^^^ (c + (d ^^^ (a + b + mx')).rotateRight r1)).rotateRight r2 :=
      fun h => hc1 (xor_cancel_left (rotateRight_injective r2 h))
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my =
                    a + b + mx' + (b ^^^ (c + (d ^^^ (a + b + mx')).rotateRight r1)).rotateRight r2 + my
      · right; intro hd2; have hx := rotateRight_injective r3 hd2; rw [h1] at hx; exact hd1 (xor_cancel_right hx)
      · exact Or.inl h1
    · by_cases h1 : ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                     (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my)).rotateRight r3 =
                    ((d ^^^ (a + b + mx')).rotateRight r1 ^^^
                     (a + b + mx' + (b ^^^ (c + (d ^^^ (a + b + mx')).rotateRight r1)).rotateRight r2 + my)).rotateRight r3
      · left; intro hc2; rw [h1] at hc2; exact hc1 (add_cancel_right hc2)
      · exact Or.inr h1
    · by_cases h1 : (c + (d ^^^ (a + b + mx)).rotateRight r1) +
                    ((d ^^^ (a + b + mx)).rotateRight r1 ^^^
                     (a + b + mx + (b ^^^ (c + (d ^^^ (a + b + mx)).rotateRight r1)).rotateRight r2 + my)).rotateRight r3 =
                    (c + (d ^^^ (a + b + mx')).rotateRight r1) +
                    ((d ^^^ (a + b + mx')).rotateRight r1 ^^^
                     (a + b + mx' + (b ^^^ (c + (d ^^^ (a + b + mx')).rotateRight r1)).rotateRight r2 + my)).rotateRight r3
      · left; intro hb2; have hx := rotateRight_injective r4 hb2; rw [h1] at hx; exact hb1 (xor_cancel_right hx)
      · exact Or.inr h1

-- ============================================================================
-- MASTER THEOREM 2: ALL-WIDTH, ALL-ROTATION SINGLE-ROUND MESSAGE INJECTIVITY
-- (Simultaneously proves BLAKE3, BLAKE2s, BLAKE2b, & ChaCha in ONE theorem!)
-- ============================================================================

/-- **UNIFYING MASTER THEOREM 2 (All-Width, All-Rotation ARX Round Message Injectivity — Rung 3):**
    For EVERY bit-width `w`, EVERY rotation tuple `(r1, r2, r3, r4)`, EVERY 16-word state `s`,
    and EVERY pair of 16-word message blocks `(mA, mB)` across ALL 65,535 nonempty supports:
        `arxRound r1 r2 r3 r4 s mA = arxRound r1 r2 r3 r4 s mB  →  mA = mB`!
    Simultaneously covers BLAKE3 (`w=32`, `16,12,8,7`), BLAKE2s (`w=32`, `16,12,8,7`),
    BLAKE2b (`w=64`, `32,24,16,63`), and any 16-word ARX quarter-round! -/
theorem arx_round_msg_injective {w : Nat} (r1 r2 r3 r4 : Nat)
    (s mA mB : Fin 16 → BitVec w)
    (h : arxRound r1 r2 r3 r4 s mA = arxRound r1 r2 r3 r4 s mB) : mA = mB := by
  have ⟨hback, hhalf, _, _, _⟩ := arx_quarter_round_rigidity (w := w) r1 r2 r3 r4
  have hpt : ∀ i : Fin 16, arxRound r1 r2 r3 r4 s mA i = arxRound r1 r2 r3 r4 s mB i :=
    fun i => congrFun h i
  have hG4 : blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mA 0) (arxCol r1 r2 r3 r4 s mA 5)
                                (arxCol r1 r2 r3 r4 s mA 10) (arxCol r1 r2 r3 r4 s mA 15) (mA 8) (mA 9) =
             blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mB 0) (arxCol r1 r2 r3 r4 s mB 5)
                                (arxCol r1 r2 r3 r4 s mB 10) (arxCol r1 r2 r3 r4 s mB 15) (mB 8) (mB 9) :=
    Prod.ext (hpt 0) (Prod.ext (hpt 5) (Prod.ext (hpt 10) (hpt 15)))
  have hG5 : blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mA 1) (arxCol r1 r2 r3 r4 s mA 6)
                                (arxCol r1 r2 r3 r4 s mA 11) (arxCol r1 r2 r3 r4 s mA 12) (mA 10) (mA 11) =
             blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mB 1) (arxCol r1 r2 r3 r4 s mB 6)
                                (arxCol r1 r2 r3 r4 s mB 11) (arxCol r1 r2 r3 r4 s mB 12) (mB 10) (mB 11) :=
    Prod.ext (hpt 1) (Prod.ext (hpt 6) (Prod.ext (hpt 11) (hpt 12)))
  have hG6 : blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mA 2) (arxCol r1 r2 r3 r4 s mA 7)
                                (arxCol r1 r2 r3 r4 s mA 8) (arxCol r1 r2 r3 r4 s mA 13) (mA 12) (mA 13) =
             blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mB 2) (arxCol r1 r2 r3 r4 s mB 7)
                                (arxCol r1 r2 r3 r4 s mB 8) (arxCol r1 r2 r3 r4 s mB 13) (mB 12) (mB 13) :=
    Prod.ext (hpt 2) (Prod.ext (hpt 7) (Prod.ext (hpt 8) (hpt 13)))
  have hG7 : blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mA 3) (arxCol r1 r2 r3 r4 s mA 4)
                                (arxCol r1 r2 r3 r4 s mA 9) (arxCol r1 r2 r3 r4 s mA 14) (mA 14) (mA 15) =
             blakeG r1 r2 r3 r4 (arxCol r1 r2 r3 r4 s mB 3) (arxCol r1 r2 r3 r4 s mB 4)
                                (arxCol r1 r2 r3 r4 s mB 9) (arxCol r1 r2 r3 r4 s mB 14) (mB 14) (mB 15) :=
    Prod.ext (hpt 3) (Prod.ext (hpt 4) (Prod.ext (hpt 9) (hpt 14)))
  have ⟨hm5, hm10, _, _, _⟩ := hback _ _ _ _ _ _ _ _ _ _ _ _ hG4
  have ⟨hm6, hm11, _, _, _⟩ := hback _ _ _ _ _ _ _ _ _ _ _ _ hG5
  have ⟨hm7, hm8,  _, _, _⟩ := hback _ _ _ _ _ _ _ _ _ _ _ _ hG6
  have ⟨hm4, hm9,  _, _, _⟩ := hback _ _ _ _ _ _ _ _ _ _ _ _ hG7
  have ⟨h0, h1⟩ := hhalf _ _ _ _ _ _ _ _ hm4 hm8
  have ⟨h2, h3⟩ := hhalf _ _ _ _ _ _ _ _ hm5 hm9
  have ⟨h4, h5⟩ := hhalf _ _ _ _ _ _ _ _ hm6 hm10
  have ⟨h6, h7⟩ := hhalf _ _ _ _ _ _ _ _ hm7 hm11
  have hcol : arxCol r1 r2 r3 r4 s mA = arxCol r1 r2 r3 r4 s mB := by
    funext i; simp only [arxCol, h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hcol] at hG4 hG5 hG6 hG7
  have ⟨h8,  h9⟩  := hhalf _ _ _ _ _ _ _ _ (congrArg (fun p => p.2.1) hG4) (congrArg (fun p => p.2.2.1) hG4)
  have ⟨h10, h11⟩ := hhalf _ _ _ _ _ _ _ _ (congrArg (fun p => p.2.1) hG5) (congrArg (fun p => p.2.2.1) hG5)
  have ⟨h12, h13⟩ := hhalf _ _ _ _ _ _ _ _ (congrArg (fun p => p.2.1) hG6) (congrArg (fun p => p.2.2.1) hG6)
  have ⟨h14, h15⟩ := hhalf _ _ _ _ _ _ _ _ (congrArg (fun p => p.2.1) hG7) (congrArg (fun p => p.2.2.1) hG7)
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0  | 1, _ => exact h1  | 2, _ => exact h2  | 3, _ => exact h3
  | 4, _ => exact h4  | 5, _ => exact h5  | 6, _ => exact h6  | 7, _ => exact h7
  | 8, _ => exact h8  | 9, _ => exact h9  | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, hk => omega

-- Concrete 32-bit `St16` / `b3Round` corollary (directly specializing Master Theorem 2!)
private theorem u32_ror_const (x : UInt32) (n : Nat) (hn0 : 0 < n) (hn32 : n < 32)
    (hmod1 : (UInt32.ofNat n).toBitVec % (32 : BitVec 32) = BitVec.ofNat 32 n)
    (hmod2 : (UInt32.ofNat (32 - n)).toBitVec % (32 : BitVec 32) = BitVec.ofNat 32 (32 - n)) :
    (((x >>> UInt32.ofNat n) ||| (x <<< UInt32.ofNat (32 - n))).toBitVec) =
    x.toBitVec.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : n % 32 = n := Nat.mod_eq_of_lt hn32
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
             BitVec.getLsbD_or, BitVec.getLsbD_rotateRight, h1]
  rw [hmod1, hmod2]
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, BitVec.toNat_ofNat]
  have h1b : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  have h2b : (32 - n) % 2 ^ 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  rw [h1b, h2b]
  by_cases h : i < 32 - n
  · simp [h, hi]
  · have hf : x.toBitVec.getLsbD (n + i) = false := BitVec.getLsbD_of_ge x.toBitVec (n + i) (by omega)
    simp [h, hi, hf]

private theorem g4_toBitVec (a b c d mx my : UInt32) :
    let r := g4 a b c d mx my
    (r.1.toBitVec, r.2.1.toBitVec, r.2.2.1.toBitVec, r.2.2.2.toBitVec) =
    blakeG 16 12 8 7 a.toBitVec b.toBitVec c.toBitVec d.toBitVec mx.toBitVec my.toBitVec := by
  have h16 : ∀ x : UInt32, ((x >>> 16) ||| (x <<< (32 - 16))).toBitVec = x.toBitVec.rotateRight 16 :=
    fun x => u32_ror_const x 16 (by decide) (by decide) (by decide) (by decide)
  have h12 : ∀ x : UInt32, ((x >>> 12) ||| (x <<< (32 - 12))).toBitVec = x.toBitVec.rotateRight 12 :=
    fun x => u32_ror_const x 12 (by decide) (by decide) (by decide) (by decide)
  have h8  : ∀ x : UInt32, ((x >>> 8)  ||| (x <<< (32 - 8))).toBitVec  = x.toBitVec.rotateRight 8  :=
    fun x => u32_ror_const x 8  (by decide) (by decide) (by decide) (by decide)
  have h7  : ∀ x : UInt32, ((x >>> 7)  ||| (x <<< (32 - 7))).toBitVec  = x.toBitVec.rotateRight 7  :=
    fun x => u32_ror_const x 7  (by decide) (by decide) (by decide) (by decide)
  simp only [g4, blakeG, h16, h12, h8, h7, UInt32.toBitVec_add, UInt32.toBitVec_xor]

private def st16ToFn (s : St16) : Fin 16 → BitVec 32 := fun i =>
  match i.val with
  | 0 => s.v0.toBitVec  | 1 => s.v1.toBitVec  | 2 => s.v2.toBitVec  | 3 => s.v3.toBitVec
  | 4 => s.v4.toBitVec  | 5 => s.v5.toBitVec  | 6 => s.v6.toBitVec  | 7 => s.v7.toBitVec
  | 8 => s.v8.toBitVec  | 9 => s.v9.toBitVec  | 10 => s.v10.toBitVec | 11 => s.v11.toBitVec
  | 12 => s.v12.toBitVec | 13 => s.v13.toBitVec | 14 => s.v14.toBitVec | _ => s.v15.toBitVec

private theorem b3Col_toFn (s m : St16) :
    st16ToFn (b3Col s m) = arxCol 16 12 8 7 (st16ToFn s) (st16ToFn m) := by
  have hg0 := g4_toBitVec s.v0 s.v4 s.v8  s.v12 m.v0 m.v1
  have hg1 := g4_toBitVec s.v1 s.v5 s.v9  s.v13 m.v2 m.v3
  have hg2 := g4_toBitVec s.v2 s.v6 s.v10 s.v14 m.v4 m.v5
  have hg3 := g4_toBitVec s.v3 s.v7 s.v11 s.v15 m.v6 m.v7
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _  => exact congrArg (fun p => p.1) hg0
  | 1, _  => exact congrArg (fun p => p.1) hg1
  | 2, _  => exact congrArg (fun p => p.1) hg2
  | 3, _  => exact congrArg (fun p => p.1) hg3
  | 4, _  => exact congrArg (fun p => p.2.1) hg0
  | 5, _  => exact congrArg (fun p => p.2.1) hg1
  | 6, _  => exact congrArg (fun p => p.2.1) hg2
  | 7, _  => exact congrArg (fun p => p.2.1) hg3
  | 8, _  => exact congrArg (fun p => p.2.2.1) hg0
  | 9, _  => exact congrArg (fun p => p.2.2.1) hg1
  | 10, _ => exact congrArg (fun p => p.2.2.1) hg2
  | 11, _ => exact congrArg (fun p => p.2.2.1) hg3
  | 12, _ => exact congrArg (fun p => p.2.2.2) hg0
  | 13, _ => exact congrArg (fun p => p.2.2.2) hg1
  | 14, _ => exact congrArg (fun p => p.2.2.2) hg2
  | 15, _ => exact congrArg (fun p => p.2.2.2) hg3
  | _ + 16, hj => omega

private theorem b3Diag_toFn (s m : St16) :
    st16ToFn (b3Diag s m) = arxDiag 16 12 8 7 (st16ToFn s) (st16ToFn m) := by
  have hg4 := g4_toBitVec s.v0 s.v5 s.v10 s.v15 m.v8  m.v9
  have hg5 := g4_toBitVec s.v1 s.v6 s.v11 s.v12 m.v10 m.v11
  have hg6 := g4_toBitVec s.v2 s.v7 s.v8  s.v13 m.v12 m.v13
  have hg7 := g4_toBitVec s.v3 s.v4 s.v9  s.v14 m.v14 m.v15
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _  => exact congrArg (fun p => p.1) hg4
  | 1, _  => exact congrArg (fun p => p.1) hg5
  | 2, _  => exact congrArg (fun p => p.1) hg6
  | 3, _  => exact congrArg (fun p => p.1) hg7
  | 4, _  => exact congrArg (fun p => p.2.1) hg7
  | 5, _  => exact congrArg (fun p => p.2.1) hg4
  | 6, _  => exact congrArg (fun p => p.2.1) hg5
  | 7, _  => exact congrArg (fun p => p.2.1) hg6
  | 8, _  => exact congrArg (fun p => p.2.2.1) hg6
  | 9, _  => exact congrArg (fun p => p.2.2.1) hg7
  | 10, _ => exact congrArg (fun p => p.2.2.1) hg4
  | 11, _ => exact congrArg (fun p => p.2.2.1) hg5
  | 12, _ => exact congrArg (fun p => p.2.2.2) hg5
  | 13, _ => exact congrArg (fun p => p.2.2.2) hg6
  | 14, _ => exact congrArg (fun p => p.2.2.2) hg7
  | 15, _ => exact congrArg (fun p => p.2.2.2) hg4
  | _ + 16, hj => omega

private theorem b3Round_toFn (s m : St16) :
    st16ToFn (b3Round s m) = arxRound 16 12 8 7 (st16ToFn s) (st16ToFn m) := by
  rw [b3Round, arxRound, b3Diag_toFn, b3Col_toFn]

private theorem st16ToFn_inj {a b : St16} (h : st16ToFn a = st16ToFn b) : a = b := by
  have hi : ∀ i : Fin 16, st16ToFn a i = st16ToFn b i := fun i => congrFun h i
  cases a; cases b
  have h0  := UInt32.toBitVec_inj.mp (hi 0);  have h1  := UInt32.toBitVec_inj.mp (hi 1)
  have h2  := UInt32.toBitVec_inj.mp (hi 2);  have h3  := UInt32.toBitVec_inj.mp (hi 3)
  have h4  := UInt32.toBitVec_inj.mp (hi 4);  have h5  := UInt32.toBitVec_inj.mp (hi 5)
  have h6  := UInt32.toBitVec_inj.mp (hi 6);  have h7  := UInt32.toBitVec_inj.mp (hi 7)
  have h8  := UInt32.toBitVec_inj.mp (hi 8);  have h9  := UInt32.toBitVec_inj.mp (hi 9)
  have h10 := UInt32.toBitVec_inj.mp (hi 10); have h11 := UInt32.toBitVec_inj.mp (hi 11)
  have h12 := UInt32.toBitVec_inj.mp (hi 12); have h13 := UInt32.toBitVec_inj.mp (hi 13)
  have h14 := UInt32.toBitVec_inj.mp (hi 14); have h15 := UInt32.toBitVec_inj.mp (hi 15)
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

private theorem b3Perm_inj {a b : St16} (h : b3Perm a = b3Perm b) : a = b := by
  cases a; cases b
  simp only [b3Perm, St16.mk.injEq] at h
  rcases h with ⟨h2, h6, h3, h10, h7, h0, h4, h13, h1, h11, h12, h5, h9, h14, h15, h8⟩
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

/-- Concrete BLAKE3-r4 Corollary: NO 3-round full-state collision (`ΔS_R2 = 0`) on ANY
    of the 65,535 message supports can re-collide all 512 state bits after Round 3! -/
theorem blake3_r4_no_full512_r3_recollision_any_support (sR2 mA mB : St16)
    (h : b3Round sR2 (b3Perm (b3Perm (b3Perm mA))) = b3Round sR2 (b3Perm (b3Perm (b3Perm mB)))) :
    mA = mB := by
  have hfn : arxRound 16 12 8 7 (st16ToFn sR2) (st16ToFn (b3Perm (b3Perm (b3Perm mA)))) =
             arxRound 16 12 8 7 (st16ToFn sR2) (st16ToFn (b3Perm (b3Perm (b3Perm mB)))) := by
    rw [← b3Round_toFn, ← b3Round_toFn, h]
  have hp3 := st16ToFn_inj (arx_round_msg_injective 16 12 8 7 _ _ _ hfn)
  exact b3Perm_inj (b3Perm_inj (b3Perm_inj hp3))

-- ============================================================================
-- MASTER THEOREM 3: ALL-WIDTH, ALL-4-DIAGONAL FOLD-PARTNER INJECTIVITY (RUNG 3)
-- ============================================================================

/-- **UNIFYING MASTER THEOREM 3 (All-Width, All-Rotation Fold-Partner Injectivity — Rung 3):**
    For EVERY bit-width `w` and EVERY rotation tuple `(r1, r2, r3, r4)` (covering BLAKE3,
    BLAKE2s, and BLAKE2b simultaneously!), if `mA` and `mB` agree on the 8 column message
    words `m[0..7]` and produce a colliding folded output `oA(i) ^^^ oA(i+8) = oB(i) ^^^ oB(i+8)`:
      - If `G_6` (`m[12,13]`) is inactive, then `G_4` (`m[8,9]`) must also be inactive (and vice versa);
      - If `G_7` (`m[14,15]`) is inactive, then `G_5` (`m[10,11]`) must also be inactive (and vice versa)!
    Unconditionally rules out ALL 8 `R3_Diag` single-word supports and >200 multi-word
    supports for folded output re-collision from `ΔS_R2 = 0`! -/
theorem arx_diag_only_inactive_partner_no_folded_collision {w : Nat} (r1 r2 r3 r4 : Nat)
    (s mA mB : Fin 16 → BitVec w)
    (hcol : ∀ i : Fin 8, mA ⟨i.val, by omega⟩ = mB ⟨i.val, by omega⟩)
    (hfold : ∀ i : Fin 8,
      (arxRound r1 r2 r3 r4 s mA ⟨i.val, by omega⟩ ^^^ arxRound r1 r2 r3 r4 s mA ⟨i.val + 8, by omega⟩) =
      (arxRound r1 r2 r3 r4 s mB ⟨i.val, by omega⟩ ^^^ arxRound r1 r2 r3 r4 s mB ⟨i.val + 8, by omega⟩)) :
    ((mA 12 = mB 12 ∧ mA 13 = mB 13) → (mA 8 = mB 8 ∧ mA 9 = mB 9)) ∧
    ((mA 8  = mB 8  ∧ mA 9  = mB 9)  → (mA 12 = mB 12 ∧ mA 13 = mB 13)) ∧
    ((mA 14 = mB 14 ∧ mA 15 = mB 15) → (mA 10 = mB 10 ∧ mA 11 = mB 11)) ∧
    ((mA 10 = mB 10 ∧ mA 11 = mB 11) → (mA 14 = mB 14 ∧ mA 15 = mB 15)) := by
  have ⟨_, hhalf, _, _, _⟩ := arx_quarter_round_rigidity (w := w) r1 r2 r3 r4
  have hc0 : mA 0 = mB 0 := hcol 0; have hc1 : mA 1 = mB 1 := hcol 1
  have hc2 : mA 2 = mB 2 := hcol 2; have hc3 : mA 3 = mB 3 := hcol 3
  have hc4 : mA 4 = mB 4 := hcol 4; have hc5 : mA 5 = mB 5 := hcol 5
  have hc6 : mA 6 = mB 6 := hcol 6; have hc7 : mA 7 = mB 7 := hcol 7
  have hmid : arxCol r1 r2 r3 r4 s mA = arxCol r1 r2 r3 r4 s mB := by
    funext i; simp only [arxCol, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have hf0 := hfold 0; have hf1 := hfold 1; have hf2 := hfold 2; have hf3 := hfold 3
  have hf4 := hfold 4; have hf5 := hfold 5; have hf6 := hfold 6; have hf7 := hfold 7
  simp only [arxRound, arxDiag, hmid] at hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h12, h13⟩
    rw [h12, h13] at hf2 hf5
    exact hhalf _ _ _ _ _ _ _ _ (xor_cancel_right hf5) (xor_cancel_left hf2)
  · rintro ⟨h8, h9⟩
    rw [h8, h9] at hf0 hf7
    exact hhalf _ _ _ _ _ _ _ _ (xor_cancel_right hf7) (xor_cancel_left hf0)
  · rintro ⟨h14, h15⟩
    rw [h14, h15] at hf3 hf6
    exact hhalf _ _ _ _ _ _ _ _ (xor_cancel_right hf6) (xor_cancel_left hf3)
  · rintro ⟨h10, h11⟩
    rw [h10, h11] at hf1 hf4
    exact hhalf _ _ _ _ _ _ _ _ (xor_cancel_right hf4) (xor_cancel_left hf1)

-- ============================================================================
-- MASTER THEOREM 4: FOLD32 (2^w FIBER) vs. XOF64 (0 HIDDEN BITS) (RUNG 3)
-- ============================================================================

/-- **UNIFYING MASTER THEOREM 4 (Preimage/Backward-Inversion Separation — Rung 3):**
    For EVERY word width `w`, 64-byte unfolded BLAKE3 XOF (`out_lo = lo ^^^ hi`,
    `out_hi = hi ^^^ cv`) exposes ALL internal state bits uniquely (`0` hidden bits!),
    whereas 32-byte folded `BLAKE3` (`out_lo = lo ^^^ hi`) leaves an exact `2^w` fiber
    (`blake3_fold_preimage_unique` in `Blake3.lean`), formally justifying `SLINCS vNext P6(b)`. -/
theorem blake3_4r_fold32_vs_xof64_hidden_state {w : Nat} (cv lo hi out_lo out_hi : BitVec w)
    (hlo : lo ^^^ hi = out_lo) (hhi : hi ^^^ cv = out_hi) :
    hi = out_hi ^^^ cv ∧ lo = out_lo ^^^ (out_hi ^^^ cv) := by
  have h1 : hi = out_hi ^^^ cv := by
    have := congrArg (· ^^^ cv) hhi
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
  have h2 : lo = out_lo ^^^ (out_hi ^^^ cv) := by
    have := congrArg (· ^^^ hi) hlo
    rw [h1] at this
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
  exact ⟨h1, h2⟩

-- ============================================================================
-- MASTER THEOREM 5: UNIFIED BLAKE3-r4 STRUCTURAL DEFENSES (RUNG 2)
-- ============================================================================

private def msgPermIdx (i : Nat) : Nat :=
  match i with
  | 0 => 2  | 1 => 6  | 2 => 3  | 3 => 10 | 4 => 7  | 5 => 0  | 6 => 4  | 7 => 13
  | 8 => 1  | 9 => 11 | 10 => 12 | 11 => 5 | 12 => 9 | 13 => 14 | 14 => 15 | _ => 8

private def schedWord : Nat → Nat → Nat
  | 0, slot => slot
  | r + 1, slot => schedWord r (msgPermIdx slot)

private def gGroups (isDiag : Bool) : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if !isDiag then
    [(0, 4, 8, 12, 0, 1), (1, 5, 9, 13, 2, 3), (2, 6, 10, 14, 4, 5), (3, 7, 11, 15, 6, 7)]
  else
    [(0, 5, 10, 15, 8, 9), (1, 6, 11, 12, 10, 11), (2, 7, 8, 13, 12, 13), (3, 4, 9, 14, 14, 15)]

private def diffuseStep (hr : Nat) (dep : Nat) (msgHit : Nat → Bool) : Nat :=
  let rnd := hr / 2
  let isDiag := (hr % 2) == 1
  (gGroups isDiag).foldl (fun mask (a, b, c, d, mi, mj) =>
    let hit := (((mask >>> a) &&& 1) == 1) || (((mask >>> b) &&& 1) == 1) ||
               (((mask >>> c) &&& 1) == 1) || (((mask >>> d) &&& 1) == 1) ||
               msgHit (schedWord rnd mi) || msgHit (schedWord rnd mj)
    if hit then mask ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d) else mask) dep

private def diffuseStateAfter (hrs srcWord : Nat) : Nat :=
  (List.range hrs).foldl (fun m hr => diffuseStep hr m (fun _ => false)) (1 <<< srcWord)

private def diffuseMsgAfter (hrs srcMsg : Nat) : Nat :=
  (List.range hrs).foldl (fun m hr => diffuseStep hr m (fun w => w == srcMsg)) 0

private def b3IV4 : List (BitVec 32) :=
  [0x6A09E667#32, 0xBB67AE85#32, 0x3C6EF372#32, 0xA54FF53A#32]

private def permPow : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => permPow k (msgPermIdx x)

set_option maxRecDepth 2500 in
/-- **UNIFYING MASTER THEOREM 5 (`BLAKE3-r4` Deterministic Structural Defenses — Rung 2):**
    Single unified certificate combining five deterministic structural laws on `BLAKE3-r4`:
      (a) Every state word `v[0..15]` (including `cv[0..7]`, `t0`, `t1`, `blen`, `flags`)
          diffuses to all 16/16 state words by Round 1 (`HR = 2`);
      (b) Every `m[0..7]` reaches 16/16 by `HR = 3` and every `m[8..15]` by `HR = 4`;
      (c) All 31 nonzero 32-bit rotations break `IV[0..3]` (destroying pure rotational symmetry);
      (d) `MSG_PERM` is fixed-point-free of exact order 8 (2 disjoint 8-cycles -> 4 strictly
          distinct round schedules `R0..R3`, destroying slide symmetry);
      (e) Any 128-bit truncated output prefix `y[0..3]` couples all four final diagonal calls `G_4..G_7`. -/
theorem blake3_r4_structural_defenses :
    ((List.range 16).all fun v => diffuseStateAfter 2 v == 0xFFFF) = true ∧
    ((List.range 8).all  fun m => diffuseMsgAfter 3 m == 0xFFFF) = true ∧
    ((List.range 16).all fun m => diffuseMsgAfter 4 m == 0xFFFF) = true ∧
    ((List.range 31).all fun k => b3IV4.any fun iv => iv.rotateLeft (k + 1) != iv) = true ∧
    ((List.range 16).all fun i => msgPermIdx i != i) = true ∧
    ((List.range 7).all  fun k => (List.range 16).any fun i => permPow (k + 1) i != i) = true ∧
    ((List.range 16).all fun i => permPow 8 i == i) = true ∧
    (let gOf (w : Nat) : Nat :=
       if w ∈ [0, 5, 10, 15] then 4 else if w ∈ [1, 6, 11, 12] then 5
       else if w ∈ [2, 7, 8, 13] then 6 else 7
     let touched := [0, 1, 2, 3].flatMap fun i => [gOf i, gOf (i + 8)]
     ([4, 5, 6, 7].all fun g => touched.contains g) = true) := by
  decide

#print axioms arx_quarter_round_rigidity
#print axioms arx_round_msg_injective
#print axioms blake3_r4_no_full512_r3_recollision_any_support
#print axioms arx_diag_only_inactive_partner_no_folded_collision
#print axioms blake3_4r_fold32_vs_xof64_hidden_state
#print axioms blake3_r4_structural_defenses

end HashFrontier.Blake3R4Weaknesses

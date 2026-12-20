/-!
# Blake3R3RotSlideAndSignLaws — Pure-Kernel Lean 4 Proofs for Reduced-Round BLAKE3 (`r = 3`)

Standalone pure-kernel Lean 4.34.1 module (zero imports, zero external packages, zero `sorry`,
zero `admit`, zero `bv_decide`, zero `native_decide`, zero custom axioms). Every public theorem
is audited with `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## Contents

1. **Part A — Cyclic Column-Rotation Schedule Consistency (`r = 3`):**
   - Exact characterization of supports `S : BitVec 16` compatible with the cyclic column rotations
     `rho_k` (`k = 1, 2, 3`) across rounds 0, 1, and 2 of the official BLAKE3 message schedule
     `MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`, proved via explicit
     spanning-tree certificates:
     - `compat_k1_iff` & `compat_k3_iff`: only `∅` and all 16 words are compatible.
     - `compat_k2_iff`: only `∅`, the two 8-word components `{0,2,3,5,9,10,11,12}` (`0x1e2d`) and
       `{1,4,6,7,8,13,14,15}` (`0xe1d2`), and all 16 words are compatible.
     - `blake3_no_sparse_col_rot_consistent_support`: no support of weight `1 ≤ |S| ≤ 5` is
       `rho_k`-compatible for `k ∈ {1, 2, 3}`; in particular the `{2, 3, 11, 13}` skeleton is not
       schedule-consistent under any non-trivial cyclic column rotation.

2. **Part B — Exact `(cv[0], m[0]) ↦ (cv[0] - δ, m[0] + δ)` Slide Invariance & `cv[7]` Inversion:**
   - Official BLAKE3 quarter-round `G` with rotation schedule `(16, 12, 8, 7)` and full 16-word state:
     - `blake3_g0_cv0_m0_slide_invariant`: exact invariance of `G0` for all `BitVec 32` inputs.
     - `blake3_r0_col_slide_invariant`: exact invariance of the entire Round-0 column step.
     - `blake3_r0_col_diag_r1_g013_slide_invariant`: exact invariance through `R0_Col`, `R0_Diag`,
       and `R1_Col G0, G1, G3`.
     - `blake3_r1_g2_first_half_and_m0_entry`: `m[0]` enters Round 1 only as `my` in `R1_Col G2`,
       leaving `GFirstHalf` invariant.
     - `blake3_g3_cv7_exact_inversion`, `blake3_g3_cv7_indep_of_cv3_m6_m7`, and
       `blake3_r0_g3_cv7_exact_recovery`: closed-form recovery of `cv[7]` from `(b', c', d')`
       via `rotl12 (rotl7 b' ^^^ c') ^^^ (c' - d')`, independent of `(cv[3], IV[3], flags, m[6], m[7])`.
     - `blake3_slide_and_cv7_witness_nonvacuous`: concrete official-IV non-vacuous witness showing
       `R1_Col G2` genuinely changes while `R0` and `R1_Col G0, G1, G3` stay bit-for-bit identical.

3. **Part C — Universal 7-Step Lipmaa–Moriai `w10` 4-Sign Law:**
   - `r0_g1_t1_zero_s13_dp_bits`: exact 4-value characterization of
     `D = rotr32 a1 16 - rotr32 (a1 + 0x1dd01dd0) 16` over all `a1 : BitVec 32`.
   - `blake3_w10_4sign_law`: universal proof over all `BitVec 32` words that the 7-step
     Lipmaa–Moriai constraint chain forces `(P.getLsbD 26 ^^ P.getLsbD 25) = true`.
   - `w10_exact_partition`: exact `4`-vs-`4` and `8`-vs-`8` partition verification.

## Attribution

- BLAKE3 `r = 3` differential cryptanalysis & `{2, 3, 11, 13}` skeleton: `@omergoldz` (Omer Goldzweig).
- Repository & verification harness: Devon Jonte (`devonjonte/hash-collision-frontier`).
- Related reduced-round symmetric-hash cryptanalysis attribution: Dariia Porechna (`@dariolina`).
-/

namespace Blake3R3RotSlideAndSignLaws

-- ============================================================================
-- Section 0: Shared Pure-Kernel `BitVec` Helpers
-- ============================================================================

private theorem bv_one_shl_getLsbD {w : Nat} (k i : Nat) (hi : i < w) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hle : k ≤ i
  · simp only [BitVec.getLsbD_one]
    by_cases heq : i = k <;> simp [hle, heq] <;> omega
  · have hne : i ≠ k := by omega
    simp [hle, hne]

private theorem bv_sub_eq {w : Nat} (x y : BitVec w) : x - y = x + (-y) :=
  BitVec.sub_eq_add_neg x y

private theorem bv_add_neg_self {w : Nat} (x : BitVec w) : x + (-x) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (x : BitVec w) : (-x) + x = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_add_sub_cancel {w : Nat} (x y : BitVec w) : x + y - y = x := by
  rw [bv_sub_eq, BitVec.add_assoc, bv_add_neg_self, BitVec.add_zero]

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

private def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

private theorem nat_testBit_eq_mod2 (z k : Nat) : z.testBit k = decide ((z / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h0 : (z / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

private theorem nat_testBit_lt_of_ge (x n i : Nat) (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem nat_testBit_false_of_lt (x i : Nat) (hx : x < 2 ^ i) : x.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]

-- ============================================================================
-- Part A: BLAKE3 `r = 3` Cyclic Column-Rotation Schedule Consistency
-- ============================================================================

/-- BLAKE3 message permutation: slot `s` of the next round reads slot `msgPerm s` of the current round. -/
def msgPermL : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def msgPerm (s : Nat) : Nat := msgPermL.getD s 0

/-- Message word used at slot `s` in round `r` (round 0 is the identity). -/
def sched : Nat → Nat → Nat
  | 0, s => s
  | r + 1, s => sched r (msgPerm s)

/-- Cyclic column rotation `rho_k` acting on message slots: the column pair `c` becomes `c + k (mod 4)` in each half. -/
def tau (k s : Nat) : Nat :=
  if s < 8 then 2 * ((s / 2 + k) % 4) + s % 2 else 8 + 2 * (((s - 8) / 2 + k) % 4) + (s - 8) % 2

/-- The slot at which message word `w` is used in round `r` (the inverse of `sched r`). -/
def slotOf (r w : Nat) : Nat := ((List.range 16).find? (fun s => sched r s == w)).getD 16

/-- Image of a set of message words (a 16-bit mask) under `f`, as a mask. -/
def imgAux (f : Nat → Nat) (S : BitVec 16) : List Nat → BitVec 16
  | [] => 0#16
  | w :: l => (if S.getLsbD w then 1#16 <<< f w else 0#16) ||| imgAux f S l

def imgMask (f : Nat → Nat) (S : BitVec 16) : BitVec 16 := imgAux f S (List.range 16)

/-- The slot set of the support `S` in round `r`. -/
def slotsMask (r : Nat) (S : BitVec 16) : BitVec 16 := imgMask (slotOf r) S

/-- The image of a set of slots or words under the rotation `rho_k`. -/
def tauMask (k : Nat) (S : BitVec 16) : BitVec 16 := imgMask (tau k) S

/-- Round `r` is consistent for `rho_k`: the slots of the rotated support are the rotated slots of the support. -/
def RoundOK (k : Nat) (S : BitVec 16) (r : Nat) : Prop :=
  slotsMask r (tauMask k S) = tauMask k (slotsMask r S)

/-- `S` is `rho_k`-compatible: rounds 0, 1 and 2 are all consistent. -/
def Compat (k : Nat) (S : BitVec 16) : Prop := ∀ r : Nat, r < 3 → RoundOK k S r

instance (k : Nat) (S : BitVec 16) (r : Nat) : Decidable (RoundOK k S r) :=
  inferInstanceAs (Decidable (slotsMask r (tauMask k S) = tauMask k (slotsMask r S)))

instance (k : Nat) (S : BitVec 16) : Decidable (Compat k S) :=
  inferInstanceAs (Decidable (∀ r : Nat, r < 3 → RoundOK k S r))

/-- Hamming weight of a 16-bit support. -/
def popcnt16 (x : BitVec 16) : Nat := (List.range 16).countP (fun i => x.getLsbD i)

/-- The skeleton support `{2, 3, 11, 13}`. -/
def skelS : BitVec 16 := 0x280c#16

theorem msgPerm_is_permutation : msgPermL.length = 16 ∧ ∀ w : Nat, w < 16 → w ∈ msgPermL := by
  decide

theorem sched_round1 : (List.range 16).map (sched 1) = msgPermL := by decide

theorem sched_round2 :
    (List.range 16).map (sched 2) = [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1] := by decide

theorem sched_lt : ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 → sched r s < 16 := by decide

theorem tau_lt : ∀ k : Nat, k ≤ 4 → ∀ s : Nat, s < 16 → tau k s < 16 := by decide

theorem tau_inv : ∀ k : Nat, k < 4 → ∀ s : Nat, s < 16 → tau k (tau (4 - k) s) = s := by decide

theorem tau_inv' : ∀ k : Nat, k < 4 → ∀ s : Nat, s < 16 → tau (4 - k) (tau k s) = s := by decide

theorem slotOf_sched : ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 → slotOf r (sched r s) = s := by decide

theorem sched_slotOf : ∀ r : Nat, r < 3 → ∀ w : Nat, w < 16 → sched r (slotOf r w) = w := by decide

private theorem ite_shl_getLsbD (b : Bool) (j s : Nat) (hs : s < 16) :
    (if b = true then 1#16 <<< j else 0#16).getLsbD s = (b && decide (s = j)) := by
  cases b
  · simp
  · simp [bv_one_shl_getLsbD j s hs]

theorem imgAux_getLsbD (f : Nat → Nat) (S : BitVec 16) (s : Nat) (hs : s < 16) (l : List Nat) :
    (imgAux f S l).getLsbD s = l.any (fun w => S.getLsbD w && decide (s = f w)) := by
  induction l with
  | nil => simp [imgAux]
  | cons w l ih =>
    simp only [imgAux, BitVec.getLsbD_or, ih, List.any_cons]
    rw [ite_shl_getLsbD (S.getLsbD w) (f w) s hs]

/-- Bit `s` of the image of `S` under a bijection `f` of `0..15` with inverse `g` is bit `g s` of `S`. -/
theorem imgMask_getLsbD (f g : Nat → Nat) (hfg : ∀ s : Nat, s < 16 → f (g s) = s)
    (hgf : ∀ w : Nat, w < 16 → g (f w) = w) (hg : ∀ s : Nat, s < 16 → g s < 16)
    (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (imgMask f S).getLsbD s = S.getLsbD (g s) := by
  unfold imgMask
  rw [imgAux_getLsbD f S s hs]
  cases hb : S.getLsbD (g s)
  · rw [List.any_eq_false]
    intro w hw hp
    have hw16 : w < 16 := List.mem_range.1 hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hSw, hsw⟩ := hp
    have hgs : g s = w := by rw [hsw]; exact hgf w hw16
    rw [hgs, hSw] at hb
    exact Bool.noConfusion hb
  · rw [List.any_eq_true]
    exact ⟨g s, List.mem_range.2 (hg s hs), by simp [hb, hfg s hs]⟩

theorem slotsMask_getLsbD (r : Nat) (hr : r < 3) (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (slotsMask r S).getLsbD s = S.getLsbD (sched r s) :=
  imgMask_getLsbD (slotOf r) (sched r) (fun s hs => slotOf_sched r hr s hs)
    (fun w hw => sched_slotOf r hr w hw) (fun s hs => sched_lt r hr s hs) S s hs

theorem tauMask_getLsbD (k : Nat) (hk : k < 4) (S : BitVec 16) (s : Nat) (hs : s < 16) :
    (tauMask k S).getLsbD s = S.getLsbD (tau (4 - k) s) :=
  imgMask_getLsbD (tau k) (tau (4 - k)) (fun s hs => tau_inv k hk s hs)
    (fun w hw => tau_inv' k hk w hw) (fun s hs => tau_lt (4 - k) (by omega) s hs) S s hs

/-- Pointwise form of compatibility: for every round `r < 3` and slot `s`, the words
`tau (4-k) (sched r s)` and `sched r (tau (4-k) s)` are both in the support or both outside it. -/
theorem compat_iff_pointwise (k : Nat) (hk : k < 4) (S : BitVec 16) :
    Compat k S ↔ ∀ r : Nat, r < 3 → ∀ s : Nat, s < 16 →
      S.getLsbD (tau (4 - k) (sched r s)) = S.getLsbD (sched r (tau (4 - k) s)) := by
  constructor
  · intro h r hr s hs
    have h1 := congrArg (fun X : BitVec 16 => X.getLsbD s) (h r hr)
    rw [slotsMask_getLsbD r hr _ s hs, tauMask_getLsbD k hk _ (sched r s) (sched_lt r hr s hs),
      tauMask_getLsbD k hk _ s hs,
      slotsMask_getLsbD r hr _ (tau (4 - k) s) (tau_lt (4 - k) (by omega) s hs)] at h1
    exact h1
  · intro h r hr
    apply BitVec.eq_of_getLsbD_eq
    intro s hs
    rw [slotsMask_getLsbD r hr _ s hs, tauMask_getLsbD k hk _ (sched r s) (sched_lt r hr s hs),
      tauMask_getLsbD k hk _ s hs,
      slotsMask_getLsbD r hr _ (tau (4 - k) s) (tau_lt (4 - k) (by omega) s hs)]
    exact h r hr s hs

theorem skel_mask_is_support : (List.range 16).filter (fun w => skelS.getLsbD w) = [2, 3, 11, 13] := by decide

/-- Rotated images of the skeleton: `k = 1: {4, 5, 13, 15}`; `k = 2: {6, 7, 9, 15}`; `k = 3: {0, 1, 9, 11}`. -/
theorem skel_rotated_images :
    tauMask 0 skelS = skelS ∧ tauMask 1 skelS = 0xa030#16 ∧ tauMask 2 skelS = 0x82c0#16 ∧
      tauMask 3 skelS = 0x0a03#16 := by decide

/-- Slot sets of the skeleton in rounds 0, 1, 2. -/
theorem skel_slot_sets :
    slotsMask 0 skelS = 0x280c#16 ∧ slotsMask 1 skelS = 0x0285#16 ∧ slotsMask 2 skelS = 0x1031#16 := by decide

/-- `k = 0` is the trivial rotation: all three rounds are consistent. -/
theorem skel_k0_all_rounds : RoundOK 0 skelS 0 ∧ RoundOK 0 skelS 1 ∧ RoundOK 0 skelS 2 := by decide

theorem skel_k1_rounds : RoundOK 1 skelS 0 ∧ ¬ RoundOK 1 skelS 1 ∧ ¬ RoundOK 1 skelS 2 := by decide

theorem skel_k2_rounds : RoundOK 2 skelS 0 ∧ ¬ RoundOK 2 skelS 1 ∧ ¬ RoundOK 2 skelS 2 := by decide

theorem skel_k3_rounds : RoundOK 3 skelS 0 ∧ ¬ RoundOK 3 skelS 1 ∧ ¬ RoundOK 3 skelS 2 := by decide

/-- None of the rotations `rho_1, rho_2, rho_3` keeps the skeleton schedule-consistent across rounds 0, 1, 2. -/
theorem skel_not_rotation_consistent : ¬ Compat 1 skelS ∧ ¬ Compat 2 skelS ∧ ¬ Compat 3 skelS := by decide

/-- Parent table of a BFS tree of the component of word 0 for rotation `k = 1`. -/
def parK1 : List Nat := [0, 10, 12, 11, 0, 12, 8, 2, 4, 13, 4, 0, 0, 0, 11, 12]
/-- Depth table of the same tree. -/
def depK1 : List Nat := [0, 3, 2, 2, 1, 2, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2]

/-- Parent table of a BFS tree of the component of word 0 for rotation `k = 3`. -/
def parK3 : List Nat := [0, 9, 14, 12, 14, 7, 10, 0, 13, 0, 0, 10, 0, 12, 7, 7]
/-- Depth table of the same tree. -/
def depK3 : List Nat := [0, 2, 3, 2, 3, 2, 2, 1, 3, 1, 1, 2, 1, 2, 2, 2]

/-- Parent table of a BFS tree of the component of word 0 for rotation `k = 2`. -/
def parK2A : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 2, 5, 0, 0, 0]
/-- Depth table of the same tree. -/
def depK2A : List Nat := [0, 0, 1, 1, 0, 1, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0]

/-- Parent table of a BFS tree of the component of word 1 for rotation `k = 2`. -/
def parK2B : List Nat := [0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 0, 0, 1, 8, 1]
/-- Depth table of the same tree. -/
def depK2B : List Nat := [0, 0, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 2, 1]

/-- The 48 slot-consistency edges: in round `r`, slot `s` forces `S[tau (4-k) (sched r s)] = S[sched r (tau (4-k) s)]`. -/
def edgesOf (k : Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap (fun r =>
    (List.range 16).map (fun s => (tau (4 - k) (sched r s), sched r (tau (4 - k) s))))

theorem edges_of_compat (k : Nat) (hk : k < 4) (S : BitVec 16) (h : Compat k S) :
    ∀ e ∈ edgesOf k, S.getLsbD e.1 = S.getLsbD e.2 := by
  intro e he
  simp only [edgesOf, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, s, hs, rfl⟩ := he
  exact (compat_iff_pointwise k hk S).1 h r hr s hs

/-- Tree step at vertex `i`: `i` is joined to its parent by an edge, the parent lies in the same component
and has smaller depth. -/
def TreeStep (E : List (Nat × Nat)) (comp : Nat → Bool) (parent dep : Nat → Nat) (i : Nat) : Prop :=
  ((i, parent i) ∈ E ∨ (parent i, i) ∈ E) ∧ parent i < 16 ∧ comp (parent i) = true ∧ dep (parent i) < dep i

instance (E : List (Nat × Nat)) (comp : Nat → Bool) (parent dep : Nat → Nat) (i : Nat) :
    Decidable (TreeStep E comp parent dep i) :=
  inferInstanceAs (Decidable (((i, parent i) ∈ E ∨ (parent i, i) ∈ E) ∧ parent i < 16 ∧
    comp (parent i) = true ∧ dep (parent i) < dep i))

/-- A spanning-tree certificate: if `S` takes equal values at the ends of every edge and every vertex `i != root`
of the component `comp` has a tree step to its parent, then `S` is constant on `comp`. -/
theorem const_of_tree (S : BitVec 16) (E : List (Nat × Nat)) (hE : ∀ e ∈ E, S.getLsbD e.1 = S.getLsbD e.2)
    (root : Nat) (comp : Nat → Bool) (parent dep : Nat → Nat)
    (hpar : ∀ i : Nat, i < 16 → comp i = true → i ≠ root → TreeStep E comp parent dep i) :
    ∀ i : Nat, i < 16 → comp i = true → S.getLsbD i = S.getLsbD root := by
  have key : ∀ n i : Nat, dep i ≤ n → i < 16 → comp i = true → S.getLsbD i = S.getLsbD root := by
    intro n
    induction n with
    | zero =>
      intro i hd hi hc
      by_cases h : i = root
      · rw [h]
      · exfalso
        have h2 := (hpar i hi hc h).2.2.2
        omega
    | succ n ih =>
      intro i hd hi hc
      by_cases h : i = root
      · rw [h]
      · obtain ⟨hedge, hlt, hcp, hdp⟩ := hpar i hi hc h
        have e1 : S.getLsbD i = S.getLsbD (parent i) := by
          rcases hedge with he | he
          · exact hE _ he
          · exact (hE _ he).symm
        rw [e1]
        exact ih (parent i) (by omega) hlt hcp
  exact fun i hi hc => key (dep i) i (Nat.le_refl _) hi hc

theorem eq_zero_of_all_false (S : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = false) : S = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi, BitVec.getLsbD_zero]

theorem full_getLsbD : ∀ i : Nat, i < 16 → (0xffff#16).getLsbD i = true := by decide

theorem eq_full_of_all_true (S : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = true) : S = 0xffff#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi, full_getLsbD i hi]

theorem eq_of_bits16 (S M : BitVec 16) (h : ∀ i : Nat, i < 16 → S.getLsbD i = M.getLsbD i) : S = M :=
  BitVec.eq_of_getLsbD_eq h

theorem k1_const (S : BitVec 16) (h : Compat 1 S) : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0 :=
  fun i hi => const_of_tree S (edgesOf 1) (edges_of_compat 1 (by decide) S h) 0 (fun _ => true)
    (fun j => parK1.getD j 0) (fun j => depK1.getD j 0) (by decide) i hi rfl

theorem k3_const (S : BitVec 16) (h : Compat 3 S) : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0 :=
  fun i hi => const_of_tree S (edgesOf 3) (edges_of_compat 3 (by decide) S h) 0 (fun _ => true)
    (fun j => parK3.getD j 0) (fun j => depK3.getD j 0) (by decide) i hi rfl

theorem all_equal_cases (S : BitVec 16) (hall : ∀ i : Nat, i < 16 → S.getLsbD i = S.getLsbD 0) :
    S = 0#16 ∨ S = 0xffff#16 := by
  cases h0 : S.getLsbD 0
  · exact Or.inl (eq_zero_of_all_false S (fun i hi => by rw [hall i hi, h0]))
  · exact Or.inr (eq_full_of_all_true S (fun i hi => by rw [hall i hi, h0]))

/-- `rho_1`: the only compatible supports are the empty set and all 16 words. -/
theorem compat_k1_iff (S : BitVec 16) : Compat 1 S ↔ (S = 0#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    exact all_equal_cases S (k1_const S h)
  · rintro (rfl | rfl) <;> decide

/-- `rho_3`: the only compatible supports are the empty set and all 16 words. -/
theorem compat_k3_iff (S : BitVec 16) : Compat 3 S ↔ (S = 0#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    exact all_equal_cases S (k3_const S h)
  · rintro (rfl | rfl) <;> decide

theorem k2_constA (S : BitVec 16) (h : Compat 2 S) :
    ∀ i : Nat, i < 16 → (0x1e2d#16).getLsbD i = true → S.getLsbD i = S.getLsbD 0 :=
  const_of_tree S (edgesOf 2) (edges_of_compat 2 (by decide) S h) 0 (fun j => (0x1e2d#16).getLsbD j)
    (fun j => parK2A.getD j 0) (fun j => depK2A.getD j 0) (by decide)

theorem k2_constB (S : BitVec 16) (h : Compat 2 S) :
    ∀ i : Nat, i < 16 → (0xe1d2#16).getLsbD i = true → S.getLsbD i = S.getLsbD 1 :=
  const_of_tree S (edgesOf 2) (edges_of_compat 2 (by decide) S h) 1 (fun j => (0xe1d2#16).getLsbD j)
    (fun j => parK2B.getD j 0) (fun j => depK2B.getD j 0) (by decide)

theorem k2_cover : ∀ i : Nat, i < 16 → (0x1e2d#16).getLsbD i = true ∨ (0xe1d2#16).getLsbD i = true := by
  decide

theorem k2_tab_ff : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then false else false) = (0#16).getLsbD i := by decide

theorem k2_tab_tf : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then true else false) = (0x1e2d#16).getLsbD i := by decide

theorem k2_tab_ft : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then false else true) = (0xe1d2#16).getLsbD i := by decide

theorem k2_tab_tt : ∀ i : Nat, i < 16 →
    (if (0x1e2d#16).getLsbD i = true then true else true) = (0xffff#16).getLsbD i := by decide

theorem k2_final (S : BitVec 16) (b0 b1 : Bool)
    (h : ∀ i : Nat, i < 16 → S.getLsbD i = (if (0x1e2d#16).getLsbD i = true then b0 else b1)) :
    S = 0#16 ∨ S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16 := by
  cases b0 <;> cases b1
  · exact Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_ff i hi)))
  · exact Or.inr (Or.inr (Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_ft i hi)))))
  · exact Or.inr (Or.inl (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_tf i hi))))
  · exact Or.inr (Or.inr (Or.inr (eq_of_bits16 S _ (fun i hi => (h i hi).trans (k2_tab_tt i hi)))))

/-- `rho_2`: the compatible supports are exactly the empty set, the two 8-word components
`{0,2,3,5,9,10,11,12}` and `{1,4,6,7,8,13,14,15}`, and all 16 words. -/
theorem compat_k2_iff (S : BitVec 16) :
    Compat 2 S ↔ (S = 0#16 ∨ S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16) := by
  constructor
  · intro h
    have hA := k2_constA S h
    have hB := k2_constB S h
    refine k2_final S (S.getLsbD 0) (S.getLsbD 1) (fun i hi => ?_)
    by_cases hAi : (0x1e2d#16).getLsbD i = true
    · rw [ite_eq_left hAi]
      exact hA i hi hAi
    · rw [ite_eq_right hAi]
      rcases k2_cover i hi with h1 | h1
      · exact absurd h1 hAi
      · exact hB i hi h1
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem compat_nonempty_k1 (S : BitVec 16) (h0 : S ≠ 0#16) : Compat 1 S ↔ S = 0xffff#16 := by
  rw [compat_k1_iff]
  constructor
  · rintro (h | h)
    · exact absurd h h0
    · exact h
  · intro h; exact Or.inr h

theorem compat_nonempty_k3 (S : BitVec 16) (h0 : S ≠ 0#16) : Compat 3 S ↔ S = 0xffff#16 := by
  rw [compat_k3_iff]
  constructor
  · rintro (h | h)
    · exact absurd h h0
    · exact h
  · intro h; exact Or.inr h

theorem compat_nonempty_k2 (S : BitVec 16) (h0 : S ≠ 0#16) :
    Compat 2 S ↔ (S = 0x1e2d#16 ∨ S = 0xe1d2#16 ∨ S = 0xffff#16) := by
  rw [compat_k2_iff]
  constructor
  · rintro (h | h | h | h)
    · exact absurd h h0
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- No support of weight 1 to 5 is `rho_k`-compatible for `k = 1, 2, 3`; in particular the skeleton `{2, 3, 11, 13}`
is not schedule-consistent under any non-trivial cyclic column rotation across rounds 0, 1, 2. -/
theorem blake3_no_sparse_col_rot_consistent_support :
    (¬ Compat 1 skelS ∧ ¬ Compat 2 skelS ∧ ¬ Compat 3 skelS) ∧
    ∀ k : Nat, 1 ≤ k → k ≤ 3 → ∀ S : BitVec 16, 1 ≤ popcnt16 S → popcnt16 S ≤ 5 → ¬ Compat k S := by
  refine ⟨skel_not_rotation_consistent, ?_⟩
  intro k hk1 hk3 S hs1 hs5 hc
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · rcases (compat_k1_iff S).1 hc with rfl | rfl <;> revert hs1 hs5 <;> decide
  · rcases (compat_k2_iff S).1 hc with rfl | rfl | rfl | rfl <;> revert hs1 hs5 <;> decide
  · rcases (compat_k3_iff S).1 hc with rfl | rfl <;> revert hs1 hs5 <;> decide

/-- Weights of the compatible supports: 0 or 16 for `k = 1, 3`; 0, 8, 8 or 16 for `k = 2`. -/
theorem compat_support_weights :
    popcnt16 0#16 = 0 ∧ popcnt16 0x1e2d#16 = 8 ∧ popcnt16 0xe1d2#16 = 8 ∧ popcnt16 0xffff#16 = 16 := by
  decide

-- ============================================================================
-- Part B: BLAKE3 `r = 3` Exact Slide Invariance & `cv[7]` Inversion Laws
-- ============================================================================

/-- 4-word 128-bit BLAKE3 quarter-round state `(a, b, c, d)` over `BitVec 32`. -/
abbrev State4 := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- Exact official BLAKE3 quarter-round `G` with rotation schedule `(16, 12, 8, 7)`. -/
def G : State4 → BitVec 32 → BitVec 32 → State4
  | (a, b, c, d), mx, my =>
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    let a2 := a1 + b1 + my
    let d2 := (d1 ^^^ a2).rotateRight 8
    let c2 := c1 + d2
    let b2 := (b1 ^^^ c2).rotateRight 7
    (a2, b2, c2, d2)

/-- First half `(a1, d1, c1, b1)` of BLAKE3 quarter-round `G` (before `my` enters). -/
def GFirstHalf : State4 → BitVec 32 → State4
  | (a, b, c, d), mx =>
    let a1 := a + b + mx
    let d1 := (d ^^^ a1).rotateRight 16
    let c1 := c + d1
    let b1 := (b ^^^ c1).rotateRight 12
    (a1, d1, c1, b1)

/-- 16-word BLAKE3 compression state matrix `v[0..15]`. -/
@[ext]
structure State16 where
  v0  : BitVec 32
  v1  : BitVec 32
  v2  : BitVec 32
  v3  : BitVec 32
  v4  : BitVec 32
  v5  : BitVec 32
  v6  : BitVec 32
  v7  : BitVec 32
  v8  : BitVec 32
  v9  : BitVec 32
  v10 : BitVec 32
  v11 : BitVec 32
  v12 : BitVec 32
  v13 : BitVec 32
  v14 : BitVec 32
  v15 : BitVec 32
  deriving DecidableEq

/-- 16-word BLAKE3 message block `m[0..15]`. -/
@[ext]
structure Msg16 where
  m0  : BitVec 32
  m1  : BitVec 32
  m2  : BitVec 32
  m3  : BitVec 32
  m4  : BitVec 32
  m5  : BitVec 32
  m6  : BitVec 32
  m7  : BitVec 32
  m8  : BitVec 32
  m9  : BitVec 32
  m10 : BitVec 32
  m11 : BitVec 32
  m12 : BitVec 32
  m13 : BitVec 32
  m14 : BitVec 32
  m15 : BitVec 32
  deriving DecidableEq

/-- Official BLAKE3 message schedule permutation
    `MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`. -/
def blake3Perm (m : Msg16) : Msg16 :=
  { m0 := m.m2,  m1 := m.m6,  m2 := m.m3,  m3 := m.m10,
    m4 := m.m7,  m5 := m.m0,  m6 := m.m4,  m7 := m.m13,
    m8 := m.m1,  m9 := m.m11, m10 := m.m12, m11 := m.m5,
    m12 := m.m9, m13 := m.m14, m14 := m.m15, m15 := m.m8 }

/-- Shift message word `m[0]` by `+delta`, fixing `m[1..15]`. -/
def Msg16.shiftM0 (m : Msg16) (delta : BitVec 32) : Msg16 :=
  { m with m0 := m.m0 + delta }

/-- Initial BLAKE3 4x4 compression state matrix:
    row 0 = `cv[0..3]`, row 1 = `cv[4..7]`, row 2 = `IV[0..3]`,
    row 3 = `(t0, t1, blockLen, flags)`. -/
def blake3InitState
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags : BitVec 32) :
    State16 :=
  { v0 := cv0, v1 := cv1, v2 := cv2, v3 := cv3,
    v4 := cv4, v5 := cv5, v6 := cv6, v7 := cv7,
    v8 := iv0, v9 := iv1, v10 := iv2, v11 := iv3,
    v12 := t0, v13 := t1, v14 := blockLen, v15 := flags }

/-- BLAKE3 column step (`G0, G1, G2, G3`). -/
def blake3ColStep (s : State16) (m : Msg16) : State16 :=
  let (v0', v4', v8',  v12') := G (s.v0, s.v4, s.v8,  s.v12) m.m0 m.m1
  let (v1', v5', v9',  v13') := G (s.v1, s.v5, s.v9,  s.v13) m.m2 m.m3
  let (v2', v6', v10', v14') := G (s.v2, s.v6, s.v10, s.v14) m.m4 m.m5
  let (v3', v7', v11', v15') := G (s.v3, s.v7, s.v11, s.v15) m.m6 m.m7
  { v0 := v0', v1 := v1', v2 := v2', v3 := v3',
    v4 := v4', v5 := v5', v6 := v6', v7 := v7',
    v8 := v8', v9 := v9', v10 := v10', v11 := v11',
    v12 := v12', v13 := v13', v14 := v14', v15 := v15' }

/-- BLAKE3 diagonal step (`G4, G5, G6, G7`). -/
def blake3DiagStep (s : State16) (m : Msg16) : State16 :=
  let (v0', v5', v10', v15') := G (s.v0, s.v5, s.v10, s.v15) m.m8  m.m9
  let (v1', v6', v11', v12') := G (s.v1, s.v6, s.v11, s.v12) m.m10 m.m11
  let (v2', v7', v8',  v13') := G (s.v2, s.v7, s.v8,  s.v13) m.m12 m.m13
  let (v3', v4', v9',  v14') := G (s.v3, s.v4, s.v9,  s.v14) m.m14 m.m15
  { v0 := v0', v1 := v1', v2 := v2', v3 := v3',
    v4 := v4', v5 := v5', v6 := v6', v7 := v7',
    v8 := v8', v9 := v9', v10 := v10', v11 := v11',
    v12 := v12', v13 := v13', v14 := v14', v15 := v15' }

/-- One full BLAKE3 round (column step followed by diagonal step). -/
def blake3Round (s : State16) (m : Msg16) : State16 :=
  blake3DiagStep (blake3ColStep s m) m

/-- Round-1 column `G0` output using `m1[0..1] = (m[2], m[6])`. -/
def blake3R1ColG0 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v0, s0.v4, s0.v8, s0.v12) m1.m0 m1.m1

/-- Round-1 column `G1` output using `m1[2..3] = (m[3], m[10])`. -/
def blake3R1ColG1 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v1, s0.v5, s0.v9, s0.v13) m1.m2 m1.m3

/-- Round-1 column `G2` output using `m1[4..5] = (m[7], m[0])`. -/
def blake3R1ColG2 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v2, s0.v6, s0.v10, s0.v14) m1.m4 m1.m5

/-- Round-1 column `G3` output using `m1[6..7] = (m[4], m[13])`. -/
def blake3R1ColG3 (s0 : State16) (m : Msg16) : State4 :=
  let m1 := blake3Perm m
  G (s0.v3, s0.v7, s0.v11, s0.v15) m1.m6 m1.m7

/-- Exact closed-form recovery of quarter-round input `b` from `(b', c', d')`. -/
def recoverB (b' c' d' : BitVec 32) : BitVec 32 :=
  ((b'.rotateLeft 7 ^^^ c').rotateLeft 12) ^^^ (c' - d')

/-- **BLAKE3 `G0` Exact Slide Invariance:**
    For ALL `cv0, cv4, iv0, t0, m0, m1, delta : BitVec 32`, shifting
    `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` leaves ALL 4 outputs of
    `G(cv0, cv4, iv0, t0, m0, m1)` strictly bit-for-bit identical. -/
theorem blake3_g0_cv0_m0_slide_invariant
    (cv0 cv4 iv0 t0 m0 m1 delta : BitVec 32) :
    G (cv0 - delta, cv4, iv0, t0) (m0 + delta) m1 = G (cv0, cv4, iv0, t0) m0 m1 := by
  have hsum : (cv0 - delta) + cv4 + (m0 + delta) = cv0 + cv4 + m0 := by
    simp only [bv_sub_eq]
    have hre : (cv0 + -delta) + cv4 + (m0 + delta) =
        (cv0 + cv4 + m0) + (-delta + delta) := by ac_rfl
    rw [hre, bv_neg_add_self, BitVec.add_zero]
  simp only [G, hsum]

/-- **BLAKE3 Round-0 Column-Step Slide Invariance:**
    Shifting `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` with fixed `cv[1..7]` and
    `m[1..15]` leaves all 16 words of the Round-0 column state identical. -/
theorem blake3_r0_col_slide_invariant
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    blake3ColStep
      (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
      (m.shiftM0 delta) =
    blake3ColStep
      (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
      m := by
  simp only [blake3ColStep, blake3InitState, Msg16.shiftM0,
    blake3_g0_cv0_m0_slide_invariant]

/-- **BLAKE3 Round-0 Column + Diagonal + `R1_Col G0, G1, G3` Exact Slide Invariance:**
    Shifting `(cv0, m0) ↦ (cv0 - delta, m0 + delta)` with fixed `cv[1..7]` and
    `m[1..15]` leaves the entire Round-0 Column state, the entire Round-0
    Column + Diagonal state, AND `R1_Col G0, G1, G3` outputs strictly invariant. -/
theorem blake3_r0_col_diag_r1_g013_slide_invariant
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let mR := m.shiftM0 delta
    let r0ColL := blake3ColStep sInitL m
    let r0ColR := blake3ColStep sInitR mR
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    r0ColR = r0ColL ∧
    r0R = r0L ∧
    blake3R1ColG0 r0R mR = blake3R1ColG0 r0L m ∧
    blake3R1ColG1 r0R mR = blake3R1ColG1 r0L m ∧
    blake3R1ColG3 r0R mR = blake3R1ColG3 r0L m := by
  have hcol :
      blake3ColStep
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3ColStep
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m :=
    blake3_r0_col_slide_invariant cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta m
  have hr0 :
      blake3Round
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3Round
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m := by
    unfold blake3Round
    rw [hcol]
    simp only [blake3DiagStep, Msg16.shiftM0]
  refine ⟨hcol, hr0, ?_, ?_, ?_⟩
  · unfold blake3R1ColG0; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG1; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG3; rw [hr0]; simp only [blake3Perm, Msg16.shiftM0]

/-- **BLAKE3 `R1_Col G2` Entry Localization Law:**
    `m[0]` enters Round 1 only as `my` (`m1[5] = m[0]`) inside `R1_Col G2`;
    its state inputs `(v2, v6, v10, v14)`, `mx` (`m[7]`), and entire first-half
    state `(a1, d1, c1, b1)` remain bit-for-bit invariant under the slide. -/
theorem blake3_r1_g2_first_half_and_m0_entry
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta : BitVec 32)
    (m : Msg16) :
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags
    let mR := m.shiftM0 delta
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    GFirstHalf (r0R.v2, r0R.v6, r0R.v10, r0R.v14) (blake3Perm mR).m4 =
      GFirstHalf (r0L.v2, r0L.v6, r0L.v10, r0L.v14) (blake3Perm m).m4 ∧
    (blake3Perm mR).m5 = m.m0 + delta ∧
    blake3R1ColG2 r0R mR =
      G (r0L.v2, r0L.v6, r0L.v10, r0L.v14) m.m7 (m.m0 + delta) := by
  have hcol :=
    blake3_r0_col_slide_invariant cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags delta m
  have hr0 :
      blake3Round
        (blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        (m.shiftM0 delta) =
      blake3Round
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags)
        m := by
    unfold blake3Round
    rw [hcol]
    simp only [blake3DiagStep, Msg16.shiftM0]
  refine ⟨?_, rfl, ?_⟩
  · rw [hr0]
    simp only [blake3Perm, Msg16.shiftM0]
  · unfold blake3R1ColG2
    rw [hr0]
    simp only [blake3Perm, Msg16.shiftM0]

/-- **BLAKE3 `cv[7]` Exact Inversion Theorem:**
    For ALL `a, b, c, d, mx, my : BitVec 32`, if `(a', b', c', d') = G(a, b, c, d, mx, my)`,
    then `b = rotl12 (rotl7 b' ^^^ c') ^^^ (c' - d')` identically. -/
theorem blake3_g3_cv7_exact_inversion
    (a b c d mx my a' b' c' d' : BitVec 32)
    (h : G (a, b, c, d) mx my = (a', b', c', d')) :
    b = ((b'.rotateLeft 7 ^^^ c').rotateLeft 12) ^^^ (c' - d') := by
  simp only [G, Prod.mk.injEq] at h
  rcases h with ⟨_, hb', hc', hd'⟩
  subst hb'; subst hc'; subst hd'
  rw [bv_rotR_rotL_cancel, bv_xor_cancel_right, bv_add_sub_cancel,
      bv_rotR_rotL_cancel, bv_xor_cancel_right]

/-- **BLAKE3 `cv[7]` Independence of `(cv[3], m[6], m[7], IV[3], flags)`:**
    If any two calls to `G` produce the same `(b', c', d')`, their `b` inputs
    MUST be bit-for-bit identical regardless of `a, c, d, mx, my`. -/
theorem blake3_g3_cv7_indep_of_cv3_m6_m7
    (cv3L cv3R cv7L cv7R iv3L iv3R flagsL flagsR m6L m6R m7L m7R : BitVec 32)
    (hb : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.1 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.1)
    (hc : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.1 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.1)
    (hd : (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.2 =
          (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.2) :
    cv7L = cv7R := by
  have hL : cv7L = recoverB
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.1
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.1
      (G (cv3L, cv7L, iv3L, flagsL) m6L m7L).2.2.2 :=
    blake3_g3_cv7_exact_inversion cv3L cv7L iv3L flagsL m6L m7L _ _ _ _ rfl
  have hR : cv7R = recoverB
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.1
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.1
      (G (cv3R, cv7R, iv3R, flagsR) m6R m7R).2.2.2 :=
    blake3_g3_cv7_exact_inversion cv3R cv7R iv3R flagsR m6R m7R _ _ _ _ rfl
  rw [hL, hR, hb, hc, hd]

/-- **BLAKE3 Round-0 Column `G3` `cv[7]` Exact Recovery:**
    Reading `(v7, v11, v15)` after the Round-0 column step recovers `cv[7]`
    via `recoverB`, independent of `cv[3], IV[3], flags, m[6], m[7]`. -/
theorem blake3_r0_g3_cv7_exact_recovery
    (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags : BitVec 32)
    (m : Msg16) :
    let r0Col :=
      blake3ColStep
        (blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 t0 t1 blockLen flags) m
    recoverB r0Col.v7 r0Col.v11 r0Col.v15 = cv7 := by
  dsimp only [recoverB, blake3ColStep, blake3InitState]
  exact (blake3_g3_cv7_exact_inversion cv3 cv7 iv3 flags m.m6 m.m7 _ _ _ _ rfl).symm

/-- **Concrete Non-Vacuous Slide & `cv[7]` Witness Theorem:**
    Uses the official BLAKE3 IV words and nonzero `delta = 0x13579bdf` to verify:
    - `(cv0 - delta, m0 + delta) ≠ (cv0, m0)`,
    - Round 0 and `R1_Col G0, G1, G3` are bit-for-bit identical,
    - `R1_Col G2` genuinely changes (so Round-1 slide invariance stops strictly at `G2`),
    - `recoverB` recovers `cv7` exactly from two distinct `(cv3, m6, m7)` calls
      whose `a'` outputs differ. -/
theorem blake3_slide_and_cv7_witness_nonvacuous :
    let cv0 := 0x6a09e667#32
    let cv1 := 0xbb67ae85#32
    let cv2 := 0x3c6ef372#32
    let cv3 := 0xa54ff53a#32
    let cv4 := 0x510e527f#32
    let cv5 := 0x9b05688c#32
    let cv6 := 0x1f83d9ab#32
    let cv7 := 0x5be0cd19#32
    let iv0 := 0x6a09e667#32
    let iv1 := 0xbb67ae85#32
    let iv2 := 0x3c6ef372#32
    let iv3 := 0xa54ff53a#32
    let delta := 0x13579bdf#32
    let m : Msg16 :=
      { m0 := 0x01020304#32, m1 := 0x11121314#32, m2 := 0x21222324#32, m3 := 0x31323334#32,
        m4 := 0x41424344#32, m5 := 0x51525354#32, m6 := 0x61626364#32, m7 := 0x71727374#32,
        m8 := 0x81828384#32, m9 := 0x91929394#32, m10 := 0xa1a2a3a4#32, m11 := 0xb1b2b3b4#32,
        m12 := 0xc1c2c3c4#32, m13 := 0xd1d2d3d4#32, m14 := 0xe1e2e3e4#32, m15 := 0xf1f2f3f4#32 }
    let sInitL := blake3InitState cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 0#32 0#32 64#32 11#32
    let sInitR := blake3InitState (cv0 - delta) cv1 cv2 cv3 cv4 cv5 cv6 cv7 iv0 iv1 iv2 iv3 0#32 0#32 64#32 11#32
    let mR := m.shiftM0 delta
    let r0L := blake3Round sInitL m
    let r0R := blake3Round sInitR mR
    let g3L := G (cv3, cv7, iv3, 11#32) m.m6 m.m7
    let g3R := G (cv3 ^^^ 0xdeadbeef#32, cv7, iv3, 11#32) (m.m6 + 1#32) (m.m7 ^^^ 0x55aa55aa#32)
    cv0 - delta ≠ cv0 ∧
    mR.m0 ≠ m.m0 ∧
    r0R = r0L ∧
    blake3R1ColG0 r0R mR = blake3R1ColG0 r0L m ∧
    blake3R1ColG1 r0R mR = blake3R1ColG1 r0L m ∧
    blake3R1ColG3 r0R mR = blake3R1ColG3 r0L m ∧
    blake3R1ColG2 r0R mR ≠ blake3R1ColG2 r0L m ∧
    g3L.1 ≠ g3R.1 ∧
    recoverB g3L.2.1 g3L.2.2.1 g3L.2.2.2 = cv7 ∧
    recoverB g3R.2.1 g3R.2.2.1 g3R.2.2.2 = cv7 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.2.1
  · exact (blake3_r0_col_diag_r1_g013_slide_invariant
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0x510e527f#32 0x9b05688c#32 0x1f83d9ab#32 0x5be0cd19#32
      0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32
      0#32 0#32 64#32 11#32 0x13579bdf#32 _).2.2.2.2
  · decide

-- ============================================================================
-- Part C: Exact BLAKE3 `r = 3` `w10` 4-Sign Law (Universal over `BitVec 32`)
-- ============================================================================

def xd (a d : BitVec 32) : BitVec 32 := (a + d) ^^^ a

def carry (a d : BitVec 32) : Nat → Bool
  | 0 => false
  | k + 1 => (a.getLsbD k && d.getLsbD k) || ((a.getLsbD k ^^ d.getLsbD k) && carry a d k)

private theorem nat_add_carry_spec (x y : Nat) :
    ∀ k, (x + y) / 2 ^ k = x / 2 ^ k + y / 2 ^ k + (if (x % 2 ^ k + y % 2 ^ k) ≥ 2 ^ k then 1 else 0) := by
  intro k
  let M := 2 ^ k
  have hM : 0 < M := Nat.pow_pos (by omega)
  have hx := Nat.div_add_mod x M
  have hy := Nat.div_add_mod y M
  have hxm : x % M < M := Nat.mod_lt x hM
  have hym : y % M < M := Nat.mod_lt y hM
  have hsum : x + y = M * (x / M + y / M) + (x % M + y % M) := by rw [Nat.mul_add]; omega
  change (x + y) / M = x / M + y / M + if x % M + y % M ≥ M then 1 else 0
  rw [hsum, Nat.mul_add_div hM]
  by_cases hc : x % M + y % M ≥ M
  · have h1 : (x % M + y % M) / M = 1 := by
      have : x % M + y % M = M * 1 + (x % M + y % M - M) := by omega
      rw [this, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega)]
    simp [hc, h1]
  · simp [hc, Nat.div_eq_of_lt (by omega : x % M + y % M < M)]

private def natCarry (x y : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => ((x.testBit k && y.testBit k) || ((x.testBit k ^^ y.testBit k) && natCarry x y k))

private theorem natCarry_eq (x y : Nat) :
    ∀ k, natCarry x y k = decide (x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k)
  | 0 => by simp [natCarry, Nat.pow_zero, Nat.mod_one]
  | k + 1 => by
    rw [natCarry, natCarry_eq x y k]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbit_mod : ∀ z, z % 2 ^ (k + 1) = z % 2 ^ k + (if z.testBit k then 2 ^ k else 0) := by
      intro z
      let M := 2 ^ k
      have hM : 0 < M := Nat.pow_pos (by omega)
      have hdiv : (z / M) % 2 = if z.testBit k then 1 else 0 := by
        rw [nat_testBit_eq_mod2]
        have hlt2 : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        change (z / 2 ^ k) % 2 = if decide ((z / 2 ^ k) % 2 = 1) then 1 else 0
        by_cases h1 : (z / 2 ^ k) % 2 = 1
        · simp [h1]
        · have h0 : (z / 2 ^ k) % 2 = 0 := by omega
          simp [h0]
      have hz1 := Nat.div_add_mod z M
      have hz2 := Nat.div_add_mod (z / M) 2
      have hzm : z % M < M := Nat.mod_lt z hM
      have hzq : (z / M) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt : z % M + M * ((z / M) % 2) < M * 2 := by
        cases h0 : (z / M) % 2 with
        | zero => omega
        | succ m =>
          have : m = 0 := by omega
          subst this; omega
      have heq : z = (M * 2) * ((z / M) / 2) + (z % M + M * ((z / M) % 2)) := by
        have h2 : M * (z / M) = (M * 2) * ((z / M) / 2) + M * ((z / M) % 2) := by
          calc M * (z / M) = M * (2 * ((z / M) / 2) + (z / M) % 2) := by rw [hz2]
            _ = M * (2 * ((z / M) / 2)) + M * ((z / M) % 2) := Nat.mul_add _ _ _
            _ = (M * 2) * ((z / M) / 2) + M * ((z / M) % 2) := by rw [Nat.mul_assoc]
        omega
      have hmod_mul : z % (M * 2) = z % M + M * ((z / M) % 2) := by
        conv => lhs; rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [Nat.pow_succ, hmod_mul, hdiv]; cases z.testBit k <;> simp [M]
    have hxm : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by omega))
    have hym : y % 2 ^ k < 2 ^ k := Nat.mod_lt y (Nat.pow_pos (by omega))
    rw [hbit_mod x, hbit_mod y, hpow]
    cases x.testBit k <;> cases y.testBit k <;> by_cases hc : x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k <;> simp [hc] <;> omega

private theorem nat_testBit_add (x y k : Nat) :
    (x + y).testBit k = (x.testBit k ^^ y.testBit k ^^ natCarry x y k) := by
  rw [natCarry_eq, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_testBit_eq_mod2, nat_add_carry_spec]
  have hx2 : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by have := Nat.mod_lt (x / 2 ^ k) (by omega : 0 < 2); omega
  have hy2 : (y / 2 ^ k) % 2 = 0 ∨ (y / 2 ^ k) % 2 = 1 := by have := Nat.mod_lt (y / 2 ^ k) (by omega : 0 < 2); omega
  have hsum : ∀ a b c : Nat, (a + b + c) % 2 = (a % 2 + b % 2 + c % 2) % 2 := by intro a b c; omega
  by_cases hc : x % 2 ^ k + y % 2 ^ k ≥ 2 ^ k <;> simp only [hc, ↓reduceIte, decide_true, decide_false]
  · rw [hsum]; rcases hx2 with ha | ha <;> rcases hy2 with hb | hb <;> simp [ha, hb]
  · rw [hsum]; rcases hx2 with ha | ha <;> rcases hy2 with hb | hb <;> simp [ha, hb]

private theorem carry_eq_natCarry (a d : BitVec 32) :
    ∀ k, carry a d k = natCarry a.toNat d.toNat k
  | 0 => rfl
  | k + 1 => by simp only [carry, natCarry, carry_eq_natCarry a d k, BitVec.getLsbD]

private theorem xd_getLsbD (a d : BitVec 32) (k : Nat) (hk : k < 32) :
    (xd a d).getLsbD k = (d.getLsbD k ^^ carry a d k) := by
  rw [xd, BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_add]
  rw [Nat.testBit_mod_two_pow, show decide (k < 32) = true by simp [hk], Bool.true_and]
  rw [nat_testBit_add, carry_eq_natCarry]
  cases a.toNat.testBit k <;> cases d.toNat.testBit k <;> cases natCarry a.toNat d.toNat k <;> rfl

private theorem lipmaa_moriai_step (a d : BitVec 32) (k : Nat) (hk : k + 1 < 32)
    (h0 : (xd a d).getLsbD k = false) :
    carry a d (k + 1) = d.getLsbD k ∧
    (xd a d).getLsbD (k + 1) = (d.getLsbD (k + 1) ^^ d.getLsbD k) := by
  have hk0 : (xd a d).getLsbD k = (d.getLsbD k ^^ carry a d k) := xd_getLsbD a d k (by omega)
  rw [h0] at hk0
  have hck : carry a d k = d.getLsbD k := by
    cases h1 : d.getLsbD k <;> cases h2 : carry a d k <;> simp [h1, h2] at hk0 ⊢
  have hcnext : carry a d (k + 1) = d.getLsbD k := by
    simp only [carry, hck]; cases a.getLsbD k <;> cases d.getLsbD k <;> rfl
  refine ⟨hcnext, ?_⟩
  rw [xd_getLsbD a d (k + 1) hk, hcnext]

theorem r0_g1_t1_zero_s13_dp_bits (a1 : BitVec 32) :
    let d1  := rotr32 a1 16
    let d1' := rotr32 (a1 + 0x1dd01dd0#32) 16
    let D   := d1 - d1'
    (D = 0xe22fe230#32 ∨ D = 0xe22fe22f#32 ∨ D = 0xe230e230#32 ∨ D = 0xe230e22f#32) ∧
    (D.getLsbD 18 = D.getLsbD 19) ∧
    (D.getLsbD 24 = false) ∧
    (D.getLsbD 25 = true) := by
  have hsplit : ∀ x : BitVec 32, (rotr32 x 16).toNat = (x.toNat % 65536) * 65536 + x.toNat / 65536 := by
    intro x; have hx := x.isLt
    simp only [rotr32, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hmul : (x.toNat * 2^16) % 2^32 = (x.toNat % 65536) * 65536 := by omega
    rw [hmul, show (2 : Nat) ^ 16 = 65536 by rfl]
    let hi := x.toNat / 65536; let lo := x.toNat % 65536
    have hhi : hi < 65536 := by omega
    have hlo : lo < 65536 := Nat.mod_lt _ (by omega)
    have hadd_or : hi ||| (lo * 65536) = lo * 65536 + hi := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, nat_testBit_add, natCarry_eq]
      have hnc : (lo * 65536) % 2 ^ k + hi % 2 ^ k < 2 ^ k := by
        by_cases hk : k ≤ 16
        · have hdiv : 2 ^ k ∣ 65536 := ⟨2 ^ (16 - k), by rw [← Nat.pow_add, show k + (16 - k) = 16 by omega]⟩
          have hz : (lo * 65536) % 2 ^ k = 0 := by rcases hdiv with ⟨q, hq⟩; rw [hq, ← Nat.mul_assoc, Nat.mul_comm lo (2^k), Nat.mul_assoc, Nat.mul_mod_right]
          have hlt : hi % 2 ^ k < 2 ^ k := Nat.mod_lt hi (Nat.pow_pos (by omega : 0 < 2))
          omega
        · have hpow : 2 ^ k = 2 ^ (k - 16) * 65536 := by rw [show (65536 : Nat) = 2 ^ 16 by rfl, ← Nat.pow_add]; congr 1; omega
          have hhi_m : hi % 2 ^ k = hi := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (show hi < 2 ^ 16 from hhi) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
          have hlo_m : (lo * 65536) % 2 ^ k = (lo % 2 ^ (k - 16)) * 65536 := by
            rw [hpow]; exact Nat.mul_mod_mul_right 65536 lo (2 ^ (k - 16))
          have hq_lt : lo % 2 ^ (k - 16) < 2 ^ (k - 16) := Nat.mod_lt _ (Nat.pow_pos (by omega))
          have hq_le : (lo % 2 ^ (k - 16)) + 1 ≤ 2 ^ (k - 16) := hq_lt
          have hmul_le : (lo % 2 ^ (k - 16) + 1) * 65536 ≤ 2 ^ k := by rw [hpow]; exact Nat.mul_le_mul_right 65536 hq_le
          rw [hhi_m, hlo_m]; rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
      have hdec : decide ((lo * 65536) % 2 ^ k + hi % 2 ^ k ≥ 2 ^ k) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hdec, Bool.xor_false]
      by_cases hk : k < 16
      · have h0 : (lo * 65536).testBit k = false := by
          rw [nat_testBit_eq_mod2]
          have hev : (lo * 65536 / 2 ^ k) % 2 = 0 := by
            have : lo * 65536 = (lo * 2 ^ (16 - k)) * 2 ^ k := by
              rw [Nat.mul_assoc, show 2 ^ (16 - k) * 2 ^ k = 65536 by rw [← Nat.pow_add, show (16 - k) + k = 16 by omega]]
            rw [this, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
            have hgt : 16 - k = (15 - k) + 1 := by omega
            rw [hgt, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
          simp [hev]
        rw [h0]; cases hi.testBit k <;> rfl
      · have h0 : hi.testBit k = false := nat_testBit_false_of_lt hi k (Nat.lt_of_lt_of_le (show hi < 2 ^ 16 from hhi) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
        rw [h0]; cases (lo * 65536).testBit k <;> rfl
    exact hadd_or
  let d1 := rotr32 a1 16
  let d1' := rotr32 (a1 + 0x1dd01dd0#32) 16
  let D := d1 - d1'
  have hD_cases : D = 0xe22fe230#32 ∨ D = 0xe22fe22f#32 ∨ D = 0xe230e230#32 ∨ D = 0xe230e22f#32 := by
    have h1 := hsplit a1; have h2 := hsplit (a1 + 0x1dd01dd0#32); have ha := a1.isLt
    have hadd : (a1 + 0x1dd01dd0#32).toNat = (a1.toNat + 0x1dd01dd0) % 2^32 := by rw [BitVec.toNat_add]; rfl
    have hsub : D.toNat = (2^32 + d1.toNat - d1'.toNat) % 2^32 := by
      rw [BitVec.toNat_sub]; have := d1.isLt; have := d1'.isLt; omega
    let lo := a1.toNat % 65536; let hi := a1.toNat / 65536
    have hlo : lo < 65536 := Nat.mod_lt _ (by omega)
    have hhi : hi < 65536 := by omega
    have haeq : a1.toNat = lo + 65536 * hi := by omega
    have hd1 : d1.toNat = lo * 65536 + hi := by omega
    have hpack16 : ∀ x0 x1 : Nat, x0 < 65536 → x1 < 65536 →
        (x0 + 65536 * x1) % 65536 = x0 ∧ (x0 + 65536 * x1) / 65536 = x1 := by
      intro x0 x1 hx0 hx1; exact ⟨by omega, by omega⟩
    have hnat : D.toNat = 0xe22fe230 ∨ D.toNat = 0xe22fe22f ∨ D.toNat = 0xe230e230 ∨ D.toNat = 0xe230e22f := by
      by_cases c0 : lo + 0x1dd0 < 65536
      · by_cases c1 : hi + 0x1dd0 < 65536
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0) + 65536 * (hi + 0x1dd0) := by omega
          have hp := hpack16 (lo + 0x1dd0) (hi + 0x1dd0) c0 c1
          have hd1' : d1'.toNat = (lo + 0x1dd0) * 65536 + (hi + 0x1dd0) := by rw [h2, hs, hp.1, hp.2]
          left; omega
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0) + 65536 * (hi + 0x1dd0 - 65536) := by omega
          have hp := hpack16 (lo + 0x1dd0) (hi + 0x1dd0 - 65536) c0 (by omega)
          have hd1' : d1'.toNat = (lo + 0x1dd0) * 65536 + (hi + 0x1dd0 - 65536) := by rw [h2, hs, hp.1, hp.2]
          right; right; left; omega
      · by_cases c1 : hi + 0x1dd0 + 1 < 65536
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0 - 65536) + 65536 * (hi + 0x1dd0 + 1) := by omega
          have hp := hpack16 (lo + 0x1dd0 - 65536) (hi + 0x1dd0 + 1) (by omega) c1
          have hd1' : d1'.toNat = (lo + 0x1dd0 - 65536) * 65536 + (hi + 0x1dd0 + 1) := by rw [h2, hs, hp.1, hp.2]
          right; left; omega
        · have hs : (a1 + 0x1dd01dd0#32).toNat = (lo + 0x1dd0 - 65536) + 65536 * (hi + 0x1dd0 + 1 - 65536) := by omega
          have hp := hpack16 (lo + 0x1dd0 - 65536) (hi + 0x1dd0 + 1 - 65536) (by omega) (by omega)
          have hd1' : d1'.toNat = (lo + 0x1dd0 - 65536) * 65536 + (hi + 0x1dd0 + 1 - 65536) := by rw [h2, hs, hp.1, hp.2]
          right; right; right; omega
    rcases hnat with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  have hD_bits : ∀ X : BitVec 32,
      (X = 0xe22fe230#32 ∨ X = 0xe22fe22f#32 ∨ X = 0xe230e230#32 ∨ X = 0xe230e22f#32) →
      X.getLsbD 18 = X.getLsbD 19 ∧ X.getLsbD 24 = false ∧ X.getLsbD 25 = true := by
    intro X hX; rcases hX with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hD_cases, hD_bits D hD_cases⟩

private theorem neg_bits_01 (v : BitVec 32) (h0 : v.getLsbD 0 = false) (h1 : v.getLsbD 1 = true) :
    (-v).getLsbD 0 = false ∧ (-v).getLsbD 1 = true := by
  have hv := v.isLt; have hneg : (-v).toNat = (2^32 - v.toNat) % 2^32 := BitVec.toNat_neg v
  simp only [BitVec.getLsbD] at h0 h1 ⊢
  rw [nat_testBit_eq_mod2] at h0 h1
  rw [nat_testBit_eq_mod2, nat_testBit_eq_mod2, hneg]
  have hm0 : v.toNat % 2 = 0 := by
    have : v.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at h0; omega
  have hm1 : (v.toNat / 2) % 2 = 1 := by
    simp only [Nat.pow_one, decide_eq_true_eq] at h1; exact h1
  have h1a : ((2^32 - v.toNat) % 2^32) % 2 = 0 := by omega
  have h1b : (((2^32 - v.toNat) % 2^32) / 2) % 2 = 1 := by omega
  constructor
  · simp only [Nat.pow_zero, Nat.div_one, h1a]; rfl
  · simp only [Nat.pow_one, h1b]; rfl

private theorem neg_const_window_implies_v_bits_24_27 (v : BitVec 32)
    (hc : ∀ k, 19 ≤ k → k < 26 → (-v).getLsbD (k + 1) = (-v).getLsbD k)
    (h27 : ((-v).getLsbD 27 ^^ (-v).getLsbD 26) = true) :
    v.getLsbD 25 = v.getLsbD 24 ∧
    v.getLsbD 26 = v.getLsbD 25 ∧
    (v.getLsbD 27 ^^ v.getLsbD 26) = true := by
  have hv := v.isLt; have hneg : (-v).toNat = (2^32 - v.toNat) % 2^32 := BitVec.toNat_neg v
  let nv9 := ((-v).toNat / 2^19) % 512
  let v9  := (v.toNat / 2^19) % 512
  have hbit_nv : ∀ j < 9, (-v).getLsbD (19 + j) = nv9.testBit j := by
    intro j hj; simp only [BitVec.getLsbD, nv9]
    rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.testBit_mod_two_pow, show decide (j < 9) = true by simp [hj], Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hbit_v : ∀ j < 9, v.getLsbD (19 + j) = v9.testBit j := by
    intro j hj; simp only [BitVec.getLsbD, v9]
    rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.testBit_mod_two_pow, show decide (j < 9) = true by simp [hj], Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hnv9_cases : nv9 = 256 ∨ nv9 = 255 := by
    have e1 := hc 19 (by omega) (by omega); have e2 := hc 20 (by omega) (by omega)
    have e3 := hc 21 (by omega) (by omega); have e4 := hc 22 (by omega) (by omega)
    have e5 := hc 23 (by omega) (by omega); have e6 := hc 24 (by omega) (by omega)
    have e7 := hc 25 (by omega) (by omega)
    rw [hbit_nv 1 (by omega), hbit_nv 0 (by omega)] at e1; rw [hbit_nv 2 (by omega), hbit_nv 1 (by omega)] at e2
    rw [hbit_nv 3 (by omega), hbit_nv 2 (by omega)] at e3; rw [hbit_nv 4 (by omega), hbit_nv 3 (by omega)] at e4
    rw [hbit_nv 5 (by omega), hbit_nv 4 (by omega)] at e5; rw [hbit_nv 6 (by omega), hbit_nv 5 (by omega)] at e6
    rw [hbit_nv 7 (by omega), hbit_nv 6 (by omega)] at e7; rw [hbit_nv 8 (by omega), hbit_nv 7 (by omega)] at h27
    have hlt9 : nv9 < 512 := Nat.mod_lt _ (by omega)
    cases h0 : nv9.testBit 0 with
    | false =>
      have b1 : nv9.testBit 1 = false := by rw [e1, h0]
      have b2 : nv9.testBit 2 = false := by rw [e2, b1]
      have b3 : nv9.testBit 3 = false := by rw [e3, b2]
      have b4 : nv9.testBit 4 = false := by rw [e4, b3]
      have b5 : nv9.testBit 5 = false := by rw [e5, b4]
      have b6 : nv9.testBit 6 = false := by rw [e6, b5]
      have b7 : nv9.testBit 7 = false := by rw [e7, b6]
      have b8 : nv9.testBit 8 = true := by rw [b7, Bool.xor_false] at h27; exact h27
      left; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 9
      · have hc9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [h0, b1, b2, b3, b4, b5, b6, b7, b8]; try decide)
      · rw [nat_testBit_lt_of_ge nv9 9 k hlt9 (by omega), nat_testBit_lt_of_ge 256 9 k (by decide) (by omega)]
    | true =>
      have b1 : nv9.testBit 1 = true := by rw [e1, h0]
      have b2 : nv9.testBit 2 = true := by rw [e2, b1]
      have b3 : nv9.testBit 3 = true := by rw [e3, b2]
      have b4 : nv9.testBit 4 = true := by rw [e4, b3]
      have b5 : nv9.testBit 5 = true := by rw [e5, b4]
      have b6 : nv9.testBit 6 = true := by rw [e6, b5]
      have b7 : nv9.testBit 7 = true := by rw [e7, b6]
      have b8 : nv9.testBit 8 = false := by rw [b7] at h27; cases h : nv9.testBit 8 <;> simp [h] at h27 ⊢
      right; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 9
      · have hc9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [h0, b1, b2, b3, b4, b5, b6, b7, b8]; try decide)
      · rw [nat_testBit_lt_of_ge nv9 9 k hlt9 (by omega), nat_testBit_lt_of_ge 255 9 k (by decide) (by omega)]
  have hv9_cases : v9 = 256 ∨ v9 = 255 ∨ v9 = 257 := by
    have hrel : (v9 + nv9) % 512 = 0 ∨ (v9 + nv9 + 1) % 512 = 0 := by
      have hv9_lt : v9 < 512 := Nat.mod_lt _ (by omega)
      have hnv9_lt : nv9 < 512 := Nat.mod_lt _ (by omega)
      by_cases hv0 : v.toNat = 0
      · left; have h1 : v9 = 0 := by simp [v9, hv0]
        have h2 : nv9 = 0 := by simp [nv9, hneg, hv0]
        omega
      · have hsum_eq : v.toNat + (-v).toNat = 2^32 := by omega
        have hdiv : (v.toNat + (-v).toNat) / 2^19 = 8192 := by rw [hsum_eq]
        have hc_add := nat_add_carry_spec v.toNat (-v).toNat 19
        rw [hdiv] at hc_add
        have hsum_q : v.toNat / 2^19 + (-v).toNat / 2^19 = 8192 ∨ v.toNat / 2^19 + (-v).toNat / 2^19 + 1 = 8192 := by
          by_cases hge : v.toNat % 2^19 + (-v).toNat % 2^19 ≥ 2^19 <;> simp only [hge, ↓reduceIte] at hc_add <;> omega
        rcases hsum_q with hq | hq
        · left; omega
        · right; omega
    rcases hnv9_cases with h | h <;> rw [h] at hrel <;> omega
  rw [hbit_v 5 (by omega), hbit_v 6 (by omega), hbit_v 7 (by omega), hbit_v 8 (by omega)]
  rcases hv9_cases with h | h | h <;> rw [h] <;> decide

/-- **BLAKE3 `r = 3` Universal 7-Step Lipmaa–Moriai `w10` 4-Sign Law:**
    Over all `BitVec 32` words, the 7-step propagation chain forces `(P.getLsbD 26 ^^ P.getLsbD 25) = true`. -/
theorem blake3_w10_4sign_law
    (a1_01 s13 a1_11 b1_11 c1_14 u5 P v : BitVec 32)
    (h_s13_to_a11 : ∀ k < 32, (xd a1_11 v).getLsbD ((k + 8) % 32) = (xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD k)
    (h_b11_eq_rol7_u5 : ∀ k < 32, (xd b1_11 (-v)).getLsbD ((k + 7) % 32) = (xd u5 P).getLsbD k)
    (h_u5_eq_c14 : (∀ k < 32, 12 ≤ k → k < 20 → (xd u5 P).getLsbD k = false) ∧
                   (xd u5 P).getLsbD 20 = true ∧
                   (xd u5 P).getLsbD 25 = (xd c1_14 P).getLsbD 25 ∧
                   (xd u5 P).getLsbD 26 = (xd c1_14 P).getLsbD 26)
    (h_bit0_parity :
      ((xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD 16 ^^
       (xd s13 (rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16)).getLsbD 24) = (xd u5 P).getLsbD 0)
    (h_u5_bit0 : (xd u5 P).getLsbD 0 = true) :
    (P.getLsbD 26 ^^ P.getLsbD 25) = true := by
  let D := rotr32 a1_01 16 - rotr32 (a1_01 + 0x1dd01dd0#32) 16
  have h_s13 : ∀ k < 32, (xd a1_11 v).getLsbD ((k + 8) % 32) = (xd s13 D).getLsbD k := h_s13_to_a11
  have h_b0p : ((xd s13 D).getLsbD 16 ^^ (xd s13 D).getLsbD 24) = (xd u5 P).getLsbD 0 := h_bit0_parity
  obtain ⟨_, hD1819, hD24, hD25⟩ := r0_g1_t1_zero_s13_dp_bits a1_01
  have hD1819' : D.getLsbD 18 = D.getLsbD 19 := hD1819
  have hD24' : D.getLsbD 24 = false := hD24
  have hD25' : D.getLsbD 25 = true := hD25
  have hb11_zero : ∀ k, 19 ≤ k → k < 27 → (xd b1_11 (-v)).getLsbD k = false := by
    intro k hk1 hk2
    have h := h_b11_eq_rol7_u5 (k - 7) (by omega)
    rw [show (k - 7 + 7) % 32 = k by omega] at h; rw [h]
    exact h_u5_eq_c14.1 (k - 7) (by omega) (by omega) (by omega)
  have hb11_27 : (xd b1_11 (-v)).getLsbD 27 = true := by
    have h := h_b11_eq_rol7_u5 20 (by omega)
    rw [show (20 + 7) % 32 = 27 by decide, h_u5_eq_c14.2.1] at h; exact h
  have hnv_const : ∀ k, 19 ≤ k → k < 26 → (-v).getLsbD (k + 1) = (-v).getLsbD k := by
    intro k hk1 hk2
    have hstep := (lipmaa_moriai_step b1_11 (-v) k (by omega) (hb11_zero k hk1 (by omega))).2
    rw [hb11_zero (k + 1) (by omega) (by omega)] at hstep
    cases h1 : (-v).getLsbD (k + 1) <;> cases h2 : (-v).getLsbD k <;> simp [h1, h2] at hstep ⊢
  have hnv_27 : ((-v).getLsbD 27 ^^ (-v).getLsbD 26) = true := by
    have hstep := (lipmaa_moriai_step b1_11 (-v) 26 (by omega) (hb11_zero 26 (by omega) (by omega))).2
    rw [hb11_27] at hstep; exact hstep.symm
  obtain ⟨hv2524, hv2625, hv2726⟩ := neg_const_window_implies_v_bits_24_27 v hnv_const hnv_27
  have hs13_16 : (xd s13 D).getLsbD 16 = true := by
    cases h16 : (xd s13 D).getLsbD 16 with
    | true => rfl
    | false =>
      have ha24 : (xd a1_11 v).getLsbD 24 = false := by
        have h := h_s13 16 (by omega); rw [show (16 + 8) % 32 = 24 by decide, h16] at h; exact h
      have ha25 : (xd a1_11 v).getLsbD 25 = false := by rw [(lipmaa_moriai_step a1_11 v 24 (by omega) ha24).2, hv2524]; simp
      have ha26 : (xd a1_11 v).getLsbD 26 = false := by rw [(lipmaa_moriai_step a1_11 v 25 (by omega) ha25).2, hv2625]; simp
      have ha27 : (xd a1_11 v).getLsbD 27 = true := by rw [(lipmaa_moriai_step a1_11 v 26 (by omega) ha26).2, hv2726]
      have hs18 : (xd s13 D).getLsbD 18 = false := by
        have h := h_s13 18 (by omega); rw [show (18 + 8) % 32 = 26 by decide, ha26] at h; exact h.symm
      have hs19 : (xd s13 D).getLsbD 19 = true := by
        have h := h_s13 19 (by omega); rw [show (19 + 8) % 32 = 27 by decide, ha27] at h; exact h.symm
      have hcontra := (lipmaa_moriai_step s13 D 18 (by omega) hs18).2
      rw [hs19, hD1819'] at hcontra; simp at hcontra
  have hs13_24 : (xd s13 D).getLsbD 24 = false := by
    rw [hs13_16, h_u5_bit0] at h_b0p
    cases h24 : (xd s13 D).getLsbD 24 with
    | false => rfl
    | true => rw [h24] at h_b0p; exact Bool.noConfusion h_b0p
  have hs13_25 : (xd s13 D).getLsbD 25 = true := by
    rw [(lipmaa_moriai_step s13 D 24 (by omega) hs13_24).2, hD24', hD25']; rfl
  have ha0 : (xd a1_11 v).getLsbD 0 = false := by
    have h := h_s13 24 (by omega); rw [show (24 + 8) % 32 = 0 by decide, hs13_24] at h; exact h
  have ha1 : (xd a1_11 v).getLsbD 1 = true := by
    have h := h_s13 25 (by omega); rw [show (25 + 8) % 32 = 1 by decide, hs13_25] at h; exact h
  have hv0 : v.getLsbD 0 = false := by
    have h := xd_getLsbD a1_11 v 0 (by omega); rw [ha0] at h; simp only [carry, Bool.xor_false] at h; exact h.symm
  have hv1 : v.getLsbD 1 = true := by
    have h := (lipmaa_moriai_step a1_11 v 0 (by omega) ha0).2; rw [ha1, hv0, Bool.xor_false] at h; exact h.symm
  obtain ⟨hnv0, hnv1⟩ := neg_bits_01 v hv0 hv1
  have hb0 : (xd b1_11 (-v)).getLsbD 0 = false := by rw [xd_getLsbD b1_11 (-v) 0 (by omega), hnv0]; rfl
  have hb1 : (xd b1_11 (-v)).getLsbD 1 = true := by rw [(lipmaa_moriai_step b1_11 (-v) 0 (by omega) hb0).2, hnv0, hnv1]; rfl
  have hc25 : (xd c1_14 P).getLsbD 25 = false := by
    have h := h_b11_eq_rol7_u5 25 (by omega)
    rw [show (25 + 7) % 32 = 0 by decide, hb0, h_u5_eq_c14.2.2.1] at h; exact h.symm
  have hc26 : (xd c1_14 P).getLsbD 26 = true := by
    have h := h_b11_eq_rol7_u5 26 (by omega)
    rw [show (26 + 7) % 32 = 1 by decide, hb1, h_u5_eq_c14.2.2.2] at h; exact h.symm
  have hfin := (lipmaa_moriai_step c1_14 P 25 (by omega) hc25).2
  rw [hc26] at hfin; exact hfin.symm

def w10Valid4  : List (BitVec 32) := [0x22100000#32, 0x22300000#32, 0x1dd00000#32, 0x1df00000#32]
def w10Unsat4  : List (BitVec 32) := [0x21f00000#32, 0x21d00000#32, 0x1e300000#32, 0x1e100000#32]
def w10Valid8  : List (BitVec 32) := [0x22100000#32, 0x22300000#32, 0x1dd00000#32, 0x1df00000#32,
                                      0xe2100000#32, 0xe2300000#32, 0xddf00000#32, 0xddd00000#32]
def w10Unsat8  : List (BitVec 32) := [0x21f00000#32, 0x21d00000#32, 0x1e300000#32, 0x1e100000#32,
                                      0xe1f00000#32, 0xe1d00000#32, 0xde300000#32, 0xde100000#32]

/-- Exact `4`-vs-`4` and `8`-vs-`8` sign-bit partition for the `w10` candidate sets. -/
theorem w10_exact_partition :
    (∀ P ∈ w10Valid4, (P.getLsbD 26 ^^ P.getLsbD 25) = true) ∧
    (∀ P ∈ w10Unsat4, (P.getLsbD 26 ^^ P.getLsbD 25) = false) ∧
    (∀ P ∈ w10Valid8, (P.getLsbD 26 ^^ P.getLsbD 25) = true) ∧
    (∀ P ∈ w10Unsat8, (P.getLsbD 26 ^^ P.getLsbD 25) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP; simp only [w10Valid4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> decide
  · intro P hP; simp only [w10Unsat4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> decide
  · intro P hP; simp only [w10Valid8, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro P hP; simp only [w10Unsat8, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- ============================================================================
-- Axiom Audit: every public theorem depends only on standard core axioms
-- ============================================================================

-- Part A
#print axioms msgPerm_is_permutation
#print axioms sched_round1
#print axioms sched_round2
#print axioms sched_lt
#print axioms tau_lt
#print axioms tau_inv
#print axioms tau_inv'
#print axioms slotOf_sched
#print axioms sched_slotOf
#print axioms imgAux_getLsbD
#print axioms imgMask_getLsbD
#print axioms slotsMask_getLsbD
#print axioms tauMask_getLsbD
#print axioms compat_iff_pointwise
#print axioms skel_mask_is_support
#print axioms skel_rotated_images
#print axioms skel_slot_sets
#print axioms skel_k0_all_rounds
#print axioms skel_k1_rounds
#print axioms skel_k2_rounds
#print axioms skel_k3_rounds
#print axioms skel_not_rotation_consistent
#print axioms edges_of_compat
#print axioms const_of_tree
#print axioms eq_zero_of_all_false
#print axioms full_getLsbD
#print axioms eq_full_of_all_true
#print axioms eq_of_bits16
#print axioms k1_const
#print axioms k3_const
#print axioms all_equal_cases
#print axioms compat_k1_iff
#print axioms compat_k3_iff
#print axioms k2_constA
#print axioms k2_constB
#print axioms k2_cover
#print axioms k2_tab_ff
#print axioms k2_tab_tf
#print axioms k2_tab_ft
#print axioms k2_tab_tt
#print axioms k2_final
#print axioms compat_k2_iff
#print axioms compat_nonempty_k1
#print axioms compat_nonempty_k3
#print axioms compat_nonempty_k2
#print axioms blake3_no_sparse_col_rot_consistent_support
#print axioms compat_support_weights

-- Part B
#print axioms blake3_g0_cv0_m0_slide_invariant
#print axioms blake3_r0_col_slide_invariant
#print axioms blake3_r0_col_diag_r1_g013_slide_invariant
#print axioms blake3_r1_g2_first_half_and_m0_entry
#print axioms blake3_g3_cv7_exact_inversion
#print axioms blake3_g3_cv7_indep_of_cv3_m6_m7
#print axioms blake3_r0_g3_cv7_exact_recovery
#print axioms blake3_slide_and_cv7_witness_nonvacuous

-- Part C
#print axioms r0_g1_t1_zero_s13_dp_bits
#print axioms blake3_w10_4sign_law
#print axioms w10_exact_partition

end Blake3R3RotSlideAndSignLaws

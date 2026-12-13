# `hash-collision-frontier`

Machine-checked impossibility proofs (Lean `4.34.1`, `0 sorry`, `0 native_decide`), reproducible `drat-trim` UNSAT certifiers, standalone cryptanalytic tools, and KAT-verified collision/near-collision witnesses for four reduced-round collision-resistance targets:

- **`BLAKE3-r3`** (3-round `BLAKE3`, plus `BLAKE2s-r3` & all-width `BLAKE` generalizations)
- **`SHA256-r39`** and **`SHA256-r40`** (39- and 40-step `SHA-256`, plus 64-bit `SHA-512` generalizations)
- **`SHA3-256-r6`** (6-round FIPS 202 `SHA3-256`, plus `Keccak-f[1600]` / `Keccak-f[800]` generalizations)

Start with **[`GUIDE.md`](GUIDE.md)** for the concise cryptanalyst's map of **what is proved NOT to work**, **exact hypothesis boundaries**, and **which escape hatches remain open**.

---

## Quick Verification (Zero Trust Required)

```bash
./verify_all.sh              # Compiles all 7 Lean 4 proof modules (51 #print-axioms headline theorems, 0 sorry)
                             # + runs KAT & truth-table self-tests on all 4 Python tools & C sweeper
./verify_all.sh --with-sat   # Also replays live drat-trim UNSAT certificates + 4r SHA3-256 collisions
                             # (requires kissat/cadical and optionally drat-trim in PATH)
```

---

## Repository Contents

| Path | What it provides |
|---|---|
| [`GUIDE.md`](GUIDE.md) | Succinct cryptanalyst's field guide: proved dead ends, exact open escape hatches, and tool recipes |
| [`proofs/Blake3R3.lean`](proofs/Blake3R3.lean) | **6 headline `#print axioms` theorems (11 total decls):** all-width symbolic `G`-bijection & zero-`(a,b)` obstruction, exact 7-round `MSG_PERM` col-skip census, `{10,13}` obstruction, kernel-verified `2.0r` free-start full `512`-bit `BLAKE3` collision |
| [`proofs/Sha256R39R40.lean`](proofs/Sha256R39R40.lean) | **13 headline `#print axioms` theorems (42 total decls):** explicit `GF(2)` inverses proving `σ_1` bijective on **both** `SHA-256` (`2^{32}`) and `SHA-512` (`2^{64}`), exact max `15`-step quiet zone, `q = 14` forced re-ignition (`SHA-256` & `SHA-512`), period-3 `σ_1` eigen-loop, kernel-verified optimal `r39` (`NAF=3`) & `r40` (`15`-zero `NAF=6`) schedules, kernel-verified `23`-step `O(1)` full `SHA-256` collision |
| [`proofs/Sha2Lmin9AndSha512.lean`](proofs/Sha2Lmin9AndSha512.lean) | **3 headline `#print axioms` theorems (14 total decls, `0` `Classical.choice`):** **universal all-bit-width symbolic proof** (`sha2_all_width_no_lc_le_8`) that NO `SHA-2`-architecture local collision exists for `L <= 8` (`L_min == 9` across `SHA-256`, `SHA-512`, `SHA-224`, `SHA-384`), unique `hw = 2` `SHA-256` `s0` fixed point (`Δ = 0x00040001`), & kernel-verified `21`-step real fixed-IV full `512/512`-bit `SHA-512` collision + simultaneous `480/512`-bit `22`-step near-collision (deriving FIPS 180-4 `H0_512`/`K512` from integer prime roots!) |
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **10 headline `#print axioms` theorems (`0 sorry`, `0 native_decide`):** all-width disjoint-support modular `Ch` neutral-bit invariance (`ch_neutral_third_arg_mod_sub`), all-width exact 9-step Standard-IV connector (`sha2_all_width_9step_std_iv_connect`), full all-width Double-Claw `E[5]+E[6]+E[7]`-neutral absorb (`sha2_double_claw_e567_neutral_absorb`), exact `L_min = 9` tail corollary for `r40 s=17, q=15` (`sha2_r40_q15_s17_tail_lc_impossible`), exact `s = 9` `W_16` cancellation (`sha256_s9_w16_exact_cancel`) & non-degenerate `s = 9` free-word freedom (`sha2_s9_double_claw_free_words`), and universal all-channel Round-0 BLAKE3 `G` cancellation (`blakeG_all_channel_d_cancel` / `blake3_G_all_channel_d_cancel`) |
| [`docs/Q2B_R39_OPEN_PROBLEM.md`](docs/Q2B_R39_OPEN_PROBLEM.md) + [`datasets/q2b_r39_and_dead_ends.json`](datasets/q2b_r39_and_dead_ends.json) | **Open `Q2b` (`R = 39`, `k ∈ {3, 4, 5}`) SHA-256 giveaway & non-sensitive dead-end bounds:** exact `W_12/W_16/W_17` `GF(2)` subspaces, 72-state `EQ 11`-First automaton, 2 concrete `Steps 0..18` `GOLD` witnesses, exact `k = 5 mpp_p32` `w12free` stuck point, plus `BLAKE3-r2/r3` odd-`delta`/2-block & `SHA3-r6` multi-target `dA4'` dead ends |
| [`proofs/Sha3R6.lean`](proofs/Sha3R6.lean) | **8 headline `#print axioms` theorems (24 total decls):** `χ_5` Row-0 digest-zero iff `L4 = 1`, `0` `L = 2` `4`-bit RHO-cycles, `0/8` (`Keccak-f[1600]`) & `0/20` (`Keccak-f[800]`) triple-in-kernel anti-chaining, exhaustive `32,768`-branch `5`-round `6`-bit RHO-cycle obstruction, kernel-verified `135`-byte `4r` `SHA3-256` full collision, & kernel-verified `167`-byte `TurboSHAKE128` simultaneous `4r` full collision + `248/256`-bit `5r` near-collision |
| [`proofs/Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | **5 headline `#print axioms` theorems (6 total decls, `[propext]` only):** Universal `χ_5` Directional-Derivative Linearization Theorem — EVERY `hw(dx) >= 2` fiber `S(dx, dy)` (`296/316` nonzero fibers) makes `χ_5` `100%` affine-linear on all `5/5` output bits; `hw(dx) = 1` has `4/5` affine bits & unique quadratic bit `(k + 1) % 5`; exact `317`-fiber census |
| [`proofs/KeccakMagicLane.lean`](proofs/KeccakMagicLane.lean) | **6 headline `#print axioms` theorems (9 total decls, zero `Classical.choice`):** unique triangle lane `(3, 1)` (`α == 16` across all 64 bits via `8` disjoint `C_8^2` rings) for Keccak cube/algebraic cryptanalysis |
| [`tools/sha3_bilinear_connector.py`](tools/sha3_bilinear_connector.py) + [`tools/sha3_sweeper.c`](tools/sha3_sweeper.c) | **`2`-Round (`--mode 2r`) & `3`-Round-Locked (`--mode 3r`) Bilinear-Radical Connector:** `2^{112}` `R_0+R_1` subspace (`2^{-7.68}`, `334,714` `4r` `SHA3-256` col/s) AND `100.000000%` probability-`1` `O(1)` `R_0+R_1+R_2` subspaces (`SHA3-256` `2^5`, `SHA3-224` `2^8`, `TurboSHAKE128` `2^{75}` at `40.18M` col/s + `248/256`-bit `5r` near-collision!) |
| [`tools/sha3_w_inf_auditor.py`](tools/sha3_w_inf_auditor.py) | Weight-independent (`W = ∞`) 3-round Keccak `χ`/DDT SAT auditor + `drat-trim` certifier + multi-width (`w = 8..64`) RHO-cycle census |
| [`tools/sha2_naf_schedule_sat.py`](tools/sha2_naf_schedule_sat.py) | Exact concrete-pair `(W, W')` signed-modular NAF SAT solver + `drat-trim` certifier for `SHA-256` and `SHA-512` |
| [`tools/blake3_arx_sat.py`](tools/blake3_arx_sat.py) | Exact Lipmaa–Moriai `xdp^+` SAT solver + `drat-trim` certifier for `BLAKE3` and `BLAKE2s` |
| [`datasets/`](datasets/) | Machine-readable verified bounds, concrete witnesses, and reproducible `drat-trim` receipts (`drat_receipts.tsv`) |

## Requirements
- **Lean proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (standard library only); `kissat` or `cadical` (and optionally `drat-trim`) for SAT/UNSAT certification; `cc -O3 -fopenmp` for `tools/sha3_sweeper.c`.

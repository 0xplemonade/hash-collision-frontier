# Cryptanalyst's Field Guide: Frontier Scorecard, Proved Dead Ends, & Open Escape Hatches

This guide is built for a cryptanalyst who wants **the current state of the art without reading historical notes**: what is machine-proved impossible, the exact hypothesis each proof requires, our strongest concrete witnesses, and the highest-leverage open attack vectors. Every negative claim is backed by a zero-`sorry`, zero-`native_decide` **Lean `4.34.1`** theorem in `proofs/` or a reproducible **`drat-trim`** (`s VERIFIED`) command in `datasets/drat_receipts.tsv`.

---

## 0. Day-1 Frontier Scorecard

| Target | Key Proved Dead Ends (Lean 4 / `drat-trim`) | Current Best Live Record (Verified) | Highest-Leverage Open Vector | Start With This Command |
|---|---|---|---|---|
| **`BLAKE3-r3`** | `R2_Col` MSB full-state `W(R1+R2) ≤ 128` (`free R0`); `{10,13}` `W = ∞`; single-`G` MSB fold `hw ≤ 3` (`min 4`); col-skip `{8,11}` `W ≤ 28`; `TRUE FREE-CV` `2.0r` full `512`-bit `16/16` single-word MSB `UNSAT` | **Real fixed-IV (`62v63B`):** `1.5r` **full `256/256`** (`2^{224}` family), `2.0r` **`224/256`** (`hw = 32`, `2^{-120.36}`) + standalone `hw = 0` `G_4+G_6` fold cancel; **`FREE-16`:** `3.0r` full `512/512` + `3.5r` `238/256` | Non-MSB different-length (`62v63B`, `Δc3=Δc11=0`) + direct `G_4 ⊕ G_6` folded-output cancellation (`blake3_r1_diag_g4_g6_shared_fold_partition`) | `python3 tools/blake3_arx_sat.py --g-audit g-fold-floor --delta 1 --max-hw 0` |
| **`SHA256-r39` & `SHA256-r40`** | `16` consecutive zeros `⇒ W = W'` (all widths); `q = 14` forced re-ignition (all widths); `L_min = 9` (all widths); `r39 s=16 q=13` `NAF ≤ 2`; `r40 s=17 q=15` & `s=18 q=14` `NAF ≤ 5`; `s=17 q=15` tail `ΔIV=0` impossible (`L_min=9`); `s0` FP `tz ≤ 17` (`SHA-512 tz ≤ 7`) | **Real fixed-IV `SHA-256`:** `24`-step (`37.5%`) **full `256/256`** (`10/11` zero `dW[16..26]`, `dW[25]=dW[26]=0`, `2^{128}` family), det. `32/64`, `605.6σ` `33/64`; **`SHA-512`:** `21`-step full `512/512`, `502/512` `22`-step (`hw=10`), det. `29/80`, `1,846.7σ` `30/80`, `22.6σ` `31/80` | Two-sided short-quiet-zone (`q < 13`) local collisions + all-width Double-Claw `E[5..7]` neutral absorption (`3w + (w - hw(ΔE[9]))` free bits preserving `dW[16..17]`) | `python3 tools/sha2_domino_solver.py --demo-distinguisher --arch sha512 --rounds 30 --samples 256` |
| **`SHA3-256-r6`** | `χ_5` Row-0 digest-zero requires `L4 = 1` (`22/32` patterns impossible); ALL `1.28M` `hw(ΔB_4) ≤ 2` states `UNSAT` even at `W = ∞`; `0` `4`-bit & `0/8` (`f[1600]`), `0/20` (`f[800]`) triple-in-kernel `6`-bit RHO-cycles; `0 / 32,768` (`6`-bit) & `0 / 9.11M` (`8`-bit) `5r` RHO-cycle collisions | **Real `135` B FIPS 202 `SHA3-256`:** `2^{31}` prob-`1.0` `O(1)` `4r` **full `256/256`** (`55.8M` col/s) + exact `cyc[0]`-floor `5r` **`249/256`** (`hw = 7`, `2^{-212.38}`); **`TurboSHAKE128`:** `2^{240}` `O(1)` `4r` + `5r` **`249/256`**; `1`-blk (`d4 = 9` exact floor) & `2`-blk arbitrary-`C_1` `100%`-sym `A_2` | (1) `2`-block `32`-bit half-lane symmetric internal-diff + VOW (`RC[3]` weight-`1` → `sum_H2(A_5) = 4/128`); (2) Same-column `θ`-cancellation (`keccak_theta_same_column_xor_cancels_parity`); (3) Non-RHO-cycle `hw(ΔB_4) ≥ 3` trails with `--mode 3r --max-ddt2` / `--ddt4` | `python3 tools/sha3_bilinear_connector.py --profile sha3-256 --mode 3r --max-ddt2 42 --verify-live 64` |

---

## 1. `BLAKE3-r3` (`proofs/Blake3.lean`, `tools/blake3_arx_sat.py`)

### Proved dead ends (and exact hypotheses)
1. **Fixed-IV `R2_Col` MSB full-state backdoors fail past `128` bits (`drat-trim`):** While `Δm[13] = 0x80000000` yields an `O(1)` `3.0r` `FREE-16` full `512`-bit collision (`Blake3.blake3_3r_free16_full512_collision_and_3p5r_nearcol`), on real fixed IV (`Δv_0 = 0`) ALL `255` nonzero MSB patterns on `R2_Col` `{2,3,4,7,10,12,13,14}` targeting `Δv_{2.5} = 0` satisfy **`W(R1 + R2) ≤ 128 UNSAT [drat-trim 9.03 s]`** even with `W(R0) = 0` free (`BLAKE2s-r3`: `8.98 s`). Six singletons and `{10,12}, {10,13}, {12,13}` are `UNSAT` even at **`W = ∞`** because `Blake3.blake_G_zero_ab_forces_zero_cd` (all bit widths `w`, all rotations) forces `Δ(a,b) = 0` at both ends of a same-message `G` to kill `Δ(c,d)`.
2. **Column-skipping subspaces (`Blake3.blake3_col_skip_exact_census`):** `{8, 9, 11, 15}` are the exact `4` words skipping `Col 0..2`, `{8, 11}` the exact `2` skipping `Col 0..3`, and `0` skip `5`. On folded `BLAKE3-r3`: `{8, 11}` has **`W ≤ 28 UNSAT [drat-trim]`** (`≤ 36 UNSAT`); `{8, 9, 11, 15}` has **`W ≤ 20 UNSAT [drat-trim]`** (`≤ 28 UNSAT`).
3. **Single-`G` MSB vs non-MSB folding separation (`drat-trim`):** `G(a,b,c,d,mx,my)` vs `G(..., mx ⊕ 0x80000000, my)` has **exact folded floor `hw = 4`** (`hw ≤ 3 UNSAT [drat-trim 1.02 s]`), whereas non-MSB `Δmx = +1` hits **`hw = 0 SAT`** (`1.40 s`).
4. **`TRUE FREE-CV` (`Δv_0[8..15] = 0`) concrete-pair wall:** Fixing bottom words (`IV[0..3], counter, len, flags`) makes `3.0r` `m[13] = 0x80000000` (`W_xdp = 12`) concrete-pair **`UNSAT [drat-trim]`** and makes ALL `16/16` single-word MSB differences on `2.0r` full `512`-bit `UNSAT` (while `1.5r` `TRUE FREE-CV` full `512`-bit is kernel-verified in `Blake3.blake3_1p5r_freecv_official_iv_full512_collision`).

### Open escape hatches
- **Different-length non-MSB folding (`Blake3.blake3_difflen_general_1r_symbolic_family`):** For ANY chaining value and ANY disjoint-support lengths `lenB = lenA ⊕ d` (`((a + b + mx) & d) = 0`), `Δm[4] = +d, Δm[5] = -d` gives an exact prob-`1.0` `1.0r` full `512`-bit collision (`m[4]` → `R1_Col G_3`, `m[5]` → `R1_Diag G_5`).
  - At `1.5r`: solving `G_3` (`Δmx = +1`) for `hw = 0` yields **`Blake3.blake3_1p5r_real_iv_62v63_full256_collision`** (real official fixed-IV, `2^{224}` `O(1)` family).
  - At `2.0r`: **`Blake3.blake3_r1_diag_g4_g6_shared_fold_partition`** proves that zeroing `Δc3 = Δc11 = 0` kills `G_7`, isolates `{1,3,4,6}` to `G_5` (`Δmy = -1`, floor `4` bits), and aligns `G_4` & `G_6` on the **exact same four folded words `{0, 2, 5, 7}`** — admitting **exact `hw = 0` (`128/128`) pairwise-fold annihilation** (`Blake3.blake3_g3_c3c11_g4g6_exact_fold_annihilation`) and lifting real official fixed-IV `2.0r` `BLAKE3` (`62v63B`) to **`224 / 256` (`hw = 32`, `2^{-120.36}`)** (`Blake3.blake3_2r_real_iv_62v63_224bit_g4g6_nearcol`). Connecting `R0` directly to an `hw = 0` `G_4 ⊕ G_6` pair (`+304` spare bits on fixed IV) reaches `252 / 256` (`hw = 4`).
- **Keyed PRF boundary (`flags = 27`):** `62v63B` breaks `1.0r–2.0r` (`977σ–348σ`), while `2.5r` (`3.57σ`, `134.2M` pairs) and `3.0r` (`3.93σ`, `2^{26}` pairs) remain sealed.

---

## 2. `SHA256-r39`, `SHA256-r40`, & `SHA-512` (`proofs/Sha2ScheduleAndRecords.lean`, `proofs/Sha2DoubleClaw.lean`, `tools/sha2_*.py`)

### Proved dead ends (all bit widths `w` unless noted)
1. **Universal `16`-zero rigidity & `q = 14` forced re-ignition:** Explicit `GF(2)` inverses prove FIPS 180-4 `σ_1` strictly bijective on BOTH `SHA-256` (`2^{32}`) and `SHA-512` (`2^{64}`) (`Sha2.sha256_sigma1_injective`, `sha512_sigma1_injective`). Universal theorems `Sha2.sha2_16_zeros_forces_equal_fwd`/`_bwd` and `Sha2.sha2_q14_forced_reignition` then hold over ALL widths `w` for any injective `σ_1`: max quiet zone is `15`, and `14` zeros followed by `ΔW[s+14] ≠ 0` force `ΔW[s+16] ≠ 0`.
2. **Universal local-collision span floor `L_min = 9` (`Sha2.sha2_all_width_no_lc_le_8`):** Over ANY `BitVec w` and ANY `f1, f2(a, b, c)`, NO local collision exists for `L ≤ 8`. Corollary `Sha2DoubleClaw.sha2_r40_q15_s17_tail_lc_impossible`: the `s = 17, q = 15` (`r40`) trailing quiet-zone schedule reignites at Step `32`, leaving only `8` steps — so it **cannot** close a single-block (`ΔIV = 0`) local collision at Step `40`.
3. **Exact concrete-pair NAF lower bounds (`drat-trim` global optima):**
   - `SHA256-r39` (`s = 16, q = 13`): `NAF_tail ≤ 2 UNSAT [drat-trim 1.63 s]`; optimum `NAF_tail = 3` (`Sha2.wave65_r39_naf3_concrete_verified`).
   - `SHA256-r40` (`s = 17, q = 15` & `s = 18, q = 14`): `NAF_tail ≤ 5 UNSAT [drat-trim 19.24 s / 30.81 s]`; optimum `NAF_tail = 6` via self-quenching `σ_1` cycle (`Sha2.wave65_r40_max15_self_quench_verified`, `sha256_sigma1_period3_eigenloop`).
   - `32 → 64` reversal: `SHA-512` `σ_1` has **`0 / 128` `NAF = 1 → 1` transitions** (`drat-trim 0.204 s`, vs `18 / 64` on `SHA-256`).
4. **Universal `s_0` fixed-point trailing-zero ceiling (`Sha2.sha2_s0_fixed_point_tz_lt_max_rot`):** For ANY `r1 < r2 < w, s < r2`, NO nonzero `sha2Mix r1 r2 s` fixed point can have `tz(D) ≥ r2`, yielding **`SHA-512 tz ≤ 7`** (`sha512_s0_fixed_point_no_tz_ge_8`, `D1`-compat `hw ≥ 6`) and **`SHA-256 tz ≤ 17`** (`sha256_s0_fixed_point_no_tz_ge_18`).

### Open escape hatches & active engines
- **All-width Double-Claw Standard-IV connector & `E[5..7]`-neutral absorption (`proofs/Sha2DoubleClaw.lean`):** `sha2_all_width_9step_std_iv_connect` connects ANY `IV` to ANY 8-word Step-9 state; `sha2_double_claw_e567_neutral_absorb` yields `3w + (w - hw(ΔE[9]))` simultaneous neutral bits preserving all `ΔW[t]` (`t ≥ 9`) and reproducing Step `12+k` bit-exact; `sha2_double_claw_preserves_dw16_dw17` proves **`ΔW[16]` and `ΔW[17]` stay `100%` invariant** (filtering begins at `W[18]`).
- **`W[3..11]` Domino Collision Engine (`tools/sha2_domino_solver.py`):** Backed symbolically by `Sha2.sha2_all_width_w3_11_auto_dw25_zero` (free automatic `ΔW[25] = 0`) and `sha2_all_width_w24_linear_in_w10` (bijective `W[24] ↦ W[24] + δ` keeping `W[16,18,20,22]` invariant):
  - **`SHA-256`:** `Sha2.sha256_24step_full_collision_and_dw25_dw26_zero` (`24`-step full `256/256` collision, `10/11` zero `dW[16..26]`, `2^{128}` family → deterministic `32/64`, `605.6σ` `33/64`).
  - **`SHA-512`:** `Sha2.sha512_21step_full_and_22step_502bit_nearcol` (`502/512` `22`-step, `hw = 10`, `2^{-443.89}`) & `sha512_21step_full_collision_and_dw23_dw25_zero` (`7/10` zero `dW[16..25]` → deterministic `29/80`, `1,846.7σ` `30/80`, `22.6σ` `31/80`).

---

## 3. `SHA3-256-r6` & `TurboSHAKE128` (`proofs/Keccak.lean`, `proofs/Chi5DerivativeLinearization.lean`, `tools/sha3_*.{py,c}`)

### Proved dead ends (and exact hypotheses)
1. **Final-round `χ_5` Row-0 cancellation (`Keccak.sha3_256_chi5_valid_row0_patterns`):** Row 0 of `B_6` equals the main diagonal `x = y` of `θ(A_5)`. Only `10 / 32` Row-0 input diffs can zero `ΔA_6[0..3]`, and every nonzero valid pattern **must** activate lane `L4` (`sha3_256_valid_nonzero_requires_L4`).
2. **NO `3`-round target (`χ_3 → R_4 → R_5`) passes through ANY `hw(ΔB_4) ≤ 2` state, even at `W = ∞`:** Exhaustive across all `1,280,800` states (non-kernel included!): `hw(ΔB_4) ≤ 2` is **`UNSAT [drat-trim 42.20 s]`** (`tools/sha3_w_inf_auditor.py`; causally `SAT` at `hw = 4` in `0.79 s`).
3. **Triple-in-kernel `RHO`-cycle chaining is impossible (`0` across `4, 6, 8, 10` bits):** `keccak_f1600_no_l2_rho_cycle` (`0` axioms), `keccak_f1600_all_8_6bit_rhocycles_distinct_rows_and_tk_impossible` (`0/8`), and `keccak_f800_all_20_6bit_rhocycles_distinct_rows_and_tk_impossible` (`0/20`).
4. **NO `6`-bit or `8`-bit `RHO`-cycle hits a `5`-round `SHA3-256` collision via `χ_3`:** `keccak_f1600_5r_6bit_rhocycle_obstruction` proves `0 / 32,768` branches (`min hw = 6` on `c6[4]`, `7` on `c6[5]`); exhaustive C audit confirms `0 / 9,109,504` across all `139` `8`-bit cycles (`min hw = 7`).
5. **Unique magic cube lane `(3, 1)` (`Keccak.lane31_full64_alpha_le_16`, `lane31_unique_triangle_of_25`):** `24 / 25` lanes have triangle-free `χ_0` conflict graphs (`α ∈ [24, 30]`); uniquely lane `(3, 1)` splits into `8` disjoint `C_8^2` rings (`α = 16`).

### Open escape hatches & active engines
1. **Universal `χ_5` Derivative Linearization & `DDT == 4` Coverage (`proofs/Chi5DerivativeLinearization.lean`):** Every `hw(dx) ≥ 2` fiber (`296/316`) linearizes `χ_5` on all `5/5` output bits, AND **every `31/31` nonzero `dy` admits a `DDT == 4` (`3`-eq) `100%`-affine preimage** (`chi5_every_nonzero_dy_has_ddt4_affine_preimage`).
   - Drives `tools/sha3_bilinear_connector.py --mode 3r` + `tools/sha3_sweeper.c` (`HAS_DA3_L` `2×` fast path):
     - **FIPS 202 `SHA3-256` (`135` B):** `--max-ddt2 42` crosses the `107`-bit `Q_2` phase transition → **`2^{31}` prob-`1.0` `4r` collisions (`55.8M`/s)** + exact `cyc[0]`-floor `5r` **`249/256`** (`Keccak.fips202_sha3_256_4r_full_and_5r_249bit_cyc0_floor_witness`; pure `--ddt4` is `0.14 s` `UNSAT`).
     - **`SHA3-224` (`143` B):** `--ddt4` → **`2^{98}`** prob-`1.0` `4r` collisions (`0.61 s`).
     - **`TurboSHAKE128` (`167` B):** `--ddt4` → **`2^{240}`** prob-`1.0` `4r` collisions (`0.41 s`) + `5r` **`249/256`** (`Keccak.turboshake128_5r_249bit_near_collision`).
2. **2-block `32`-bit half-lane symmetric internal-differential + VOW:** `Keccak.keccak_theta_rho_pi_chi_preserves_halflane_sym` proves `ι` is the unique asymmetry source, and `keccak_rc3_halflane_asym_weight_one` proves `RC[3]` has weight-`1` asymmetry (`sum_H2(digAsym(A_5)) = 4/128` from any `100%`-sym `A_3`). Kernel-verified `1`-block (`d4 = 9` exact floor!) and `2`-block arbitrary-`C_1` `100%`-sym `A_2` witnesses exist for both `SHA3-256` and `TurboSHAKE128`.
3. **Same-column `θ`-cancellation (`Keccak.keccak_theta_same_column_xor_cancels_parity`):** For ANY lane width `w`, `θ(A) x y1 ⊕ θ(A) x y2 = A x y1 ⊕ A x y2` — collapsing `11`-bit (`10`-quadratic-monomial) Round-`r` pullbacks into `2` bits whenever two active `R_r` equations share column `(x, z)` of `A_r`.

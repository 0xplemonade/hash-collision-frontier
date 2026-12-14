# Cryptanalyst's Field Guide: Machine-Checked Obstructions, Exact Boundaries, and Open Escape Hatches for `BLAKE3-r3`, `SHA256-r39`, `SHA256-r40`, and `SHA3-256-r6`

This guide is written for skeptical cryptanalysts who want **independently checkable proofs** of what *cannot* work — and the exact hypotheses that must be bypassed to find collisions in four reduced-round targets (`BLAKE3-r3`, `SHA256-r39`, `SHA256-r40`, `SHA3-256-r6`). Every negative claim below is backed either by a zero-`sorry`, zero-`native_decide` **Lean `4.34.1`** theorem in `proofs/` or by a reproducible **SAT + `drat-trim`** (`s VERIFIED`) proof command in `tools/` and `datasets/drat_receipts.tsv`.

---

## 1. `BLAKE3-r3` (3-Round `BLAKE3`, 256-Bit Folded Output)

### What is proved NOT to work (and exact hypotheses)
1. **Free-start `R2_Col` Zero-`R2` backdoors do NOT survive real fixed IV (`>= +155`-bit separation).**
   - **Mechanism:** In `BLAKE3`'s schedule `MSG_PERM`, the four `mx` words of `R2_Col` are `{m[3], m[7], m[10], m[13]}` and none appear in `R1_Diag` or `R2_Diag` (`Blake3R3.blake3_zero_r2_mx_and_m10_m13_obstruction`). On free-start states, `Δm[13] = 0x80000000` yields a concrete `2.0`-round (`R1 + R2`) full 512-bit collision with probability `2^{-6.004}` (kernel-verified in `Blake3R3.blake3_2r_freestart_full512_collision`).
   - **Proved dead end on real fixed IV (`Δv_0 = 0`):** Restricting `Δm` to ANY of the `255` nonzero MSB patterns (`0x80000000`) on the `8` words of `R2_Col` (`{2,3,4,7,10,12,13,14}`) targeting `Δv_{2.5} = 0` (full 512-bit cancellation before `R2_Diag`) is **ruled out past `128` bits even when Round 0 is given infinite free weight (`W(R0) = 0`)**:
     - `W(R1 + R2) <= 128`: **`UNSAT [drat-trim]`** (`9.03 s`); `W(R1 + R2) <= 160`: `UNSAT` (`29.6 s`); `W(R0+R1+R2) <= 128`: **`UNSAT [drat-trim]`** (`3.69 s`).
   - **Exact algebraic obstruction (`W = ∞`):** Six of the eight singletons (`{3}, {7}, {10}, {12}, {13}, {14}`) and three pairs (`{10,12}, {10,13}, {12,13}`) are **`UNSAT` even at `W = ∞`** (`0.01 s`, `drat-trim`). Why: `Blake3R3.blake_G_zero_ab_forces_zero_cd` (proved symbolically for **all bit-widths `w`** and **all rotations**) shows that any `G`-call with identical message words whose top half `(a, b)` agrees at input and output forces the bottom half `(c, d)` to agree as well. Under fixed IV, `{m[10], m[13]}` leaves `G_0(0,4,8,12)` of `R1_Col` with `Δa = Δb = 0` at both ends, forcing `Δc = Δd = 0` and blocking cancellation.
   - **Generalization to `BLAKE2s-r3`:** Identical `drat-trim` barrier (`W(R1+R2) <= 128 UNSAT` in `8.98 s` even with `W(R0) = 0` free).
2. **Pure column-skipping message subspaces (`{m[8], m[11]}` and `{m[8], m[9], m[11], m[15]}`).**
   - `Blake3R3.blake3_col_skip_exact_census` proves `{8, 9, 11, 15}` are the exact `4` words skipping `Col 0..2`, `{8, 11}` are the exact `2` skipping `Col 0..3`, and **zero** words skip `5` column rounds.
   - On 256-bit folded `BLAKE3-r3` collisions (`Δv_3[i] = Δv_3[i+8]`): `{8, 11}` has **`W <= 28 UNSAT [drat-trim]`** (`W <= 36 UNSAT`), and `{8, 9, 11, 15}` has **`W <= 20 UNSAT [drat-trim]`** (`W <= 28 UNSAT`).
3. **1.5-round real fixed-IV tail floor across all `65,535` 16-word MSB patterns:** `W(R1_Diag + R2) <= 4` is `UNSAT` (`0.73 s`); exact minimum is `W = 5` (`{m[3], m[4], m[6], m[7]}` MSB).
4. **Sharp `TRUE FREE-CV` (`Δv_0[8..15] == 0`) concrete-pair vs `xdp^+` obstruction (Waves 77–78):**
   - While `FREE-16` (all 16 state words free) admits `O(1)` probability-`1.000` full `512/512`-bit collisions at `3.0` rounds (`BLAKE3-r3`, `m[13] = 0x80000000` + simultaneous `3.5`-round `238/256`-bit near-collision, kernel-verified in `Blake3R3.blake3_3r_free16_full512_collision_and_3p5r_nearcol`), fixing the bottom 8 words (`IV[0..3], counter, block_len, flags`, even just `>= 2/8` equal bottom words!) triggers a concrete-pair impossibility that independent-addition `xdp^+` misses:
     - `3.0r` `m[13] = 0x80000000 -> Δv_2 = {2: 0x80000000}` has `W_xdp(R1+R2) = 12` (`SAT`), yet bit-exact concrete-pair SAT proves it **`UNSAT [drat-trim 4.64 s]`** (`n_bot_eq = 0,1 SAT`, `2..8 UNSAT`!).
     - On `TRUE FREE-CV` `2.0r` full `512`-bit (`official IV`), **ALL `16/16` single-word MSB differences** (`3.61–5.39 s`) AND `{m3,m7,m10,m13}` MSB (`3.34 s`) AND arbitrary `32`-bit single-word `m[0]` (`4.99 s`) / `m[6]` (`7.15 s`, **`drat-trim s VERIFIED`**) are **`UNSAT`** (`1.5r` `TRUE FREE-CV` full `512`-bit is `SAT` in `0.64 s`, kernel-verified in `Blake3R3.blake3_1p5r_freecv_official_iv_full512_collision`).

### Exact open escape hatches for `BLAKE3-r3`
- **Different-length messages (`v[14]` = `block_len`, `LEN_A != LEN_B`, e.g., `62 vs 63` B — noted by `0xplemonade`, tested & formalized in Waves 79–80):**
  - `DifflenBlake3AndKeccakSym.blake3_difflen_62v63_1r_symbolic_family` proves symbolically for **ALL** chaining values and **ALL `2^{510}`** valid 62-byte messages satisfying `((cv2 + cv6 + m4) &&& 1) = 0` that `Δm[4] = +1, Δm[5] = -1` produces an **exact `O(1)` probability-`1.000` full `512/512`-bit `1.0`-round official `BLAKE3` collision** (`33,554,432 / 33,554,432` in `0.34 s` = `98.7M` col/s) AND a kernel-verified **`248/256`-bit (`hw = 8`) `1.5`-round real fixed-IV near-collision** (`DifflenBlake3AndKeccakSym.blake3_difflen_62v63_1p5r_248bit_nearcol`, `+40` matching bits over equal-length real-IV `1.5r`!).
  - **Keyed PRF boundary (`flags = 27`, Waves 80B–80C):** Under unknown 256-bit keys (`8` keys × `2^{20}`–`2^{24}` disjoint pairs), `62` B vs `63` B breaks `1.0r` (`977σ`), `1.5r` (`514σ`), and `2.0r` (`348σ`), yet **`2.5r` (`3.57σ` across `134.2M` pairs) and `3.0r` (`3.93σ` at `2^{26}` pairs) remain sealed** — showing `v[14]` different-length cancellation is a genuine `1.0r`/`1.5r` (and keyed `2.0r`) weapon while leaving `BLAKE3-r3` and `2.5r` keyed `BLAKE3` intact!
- **Non-MSB 32-bit differences** (`Δm` not restricted to `0x80000000`) allowing signed-modular carry cancellations inside `R0`/`R1`/`R2`.
- **Direct folded-output cancellation (`Δv_3[i] = Δv_3[i+8] ≠ 0`)** rather than full 512-bit state cancellation (`Δv_{2.5} = 0`): the `W(R1+R2) <= 128` proof targets full-state cancellation at `R2.5`, not nonzero-difference cancellation through the final XOR fold `v[0..7] ^ v[8..15]`.
- **Multi-message / neutral-bit / boomerangs** exploiting `R0_Col` degrees of freedom (`m[0..7]`) on unrestricted 16-word `Δm`.
- **Tool:** `tools/blake3_arx_sat.py` (supports arbitrary `--active-words`, `--target folded|full`, `--iv fixed|free`, `--free-r0`, and `--drat-out`).

---

## 2. `SHA256-r39` and `SHA256-r40` (39- and 40-Step `SHA-256`)

### What is proved NOT to work (and exact hypotheses)
1. **No message schedule pair can have `≥ 16` consecutive zero words (exact maximum quiet zone is `15`).**
   - `Sha256R39R40.sha256_sigma1_injective` proves FIPS 180-4 `σ_1` is strictly bijective over all `2^{32}` words via an explicit 32×32 `GF(2)` inverse matrix (and `Sha256R39R40.sha512_sigma1_injective` proves the exact 64-bit analogue for `SHA-512`).
   - `Sha256R39R40.sha256_16_zeros_forces_equal_fwd` and `_bwd` prove that 16 consecutive equal words `W[s..s+15] = W'[s..s+15]` force `W = W'` everywhere.
2. **Exact `q = 13` vs. `q = 14` phase boundary (why `r40` is structurally harder than `r39`).**
   - At `q = 13` (`ΔW[s..s+12] = 0`, `ΔW[s+13] ≠ 0`), step `t = s + 15` reads `W[t-16] = W[s-1]` (one step *outside* the quiet zone), so `δW[s-1] = -δσ_1(W[s+13])` cancels `σ_1` completely and yields `6` free extra zeros `ΔW[s+14..s+19] = 0`.
   - At `q = 14` (`ΔW[s..s+13] = 0`, `ΔW[s+14] ≠ 0`), `Sha256R39R40.sha256_q14_forced_reignition` (and `sha512_q14_forced_reignition`) proves **unconditionally** that `W[s+16] - W'[s+16] = σ_1(W[s+14]) - σ_1(W'[s+14]) ≠ 0`: `W[s]` is inside the quiet zone, so re-ignition at `s + 16` cannot be cancelled.
3. **Shift-independent modular `xdp^+` barrier on `SHA256-r40` `q = 14` quiet zones (`all 27/27 shifts`).**
   - Across ALL `27` placements `s ∈ {0..26}` of `ΔW[s..s+13] = 0`: `27/27` satisfy `W_xdp <= 20 UNSAT`; middle placements `s ∈ {6..13}` satisfy **`8/8 W_xdp <= 20 UNSAT [drat-trim]`** and `W_xdp <= 24 UNSAT`; at `s = 12`, **`W_xdp <= 36 UNSAT [drat-trim]`** (`+8` bits/step jump: `r38 q=12: <= 20`, `r39 q=13: <= 28`, `r40 q=14: <= 36`).
4. **Exact concrete-pair `(W, W')` signed-modular NAF lower bounds (`drat-trim` global optima!).**
   - **`SHA256-r39` (`s = 16, q = 13`):** `NAF_tail <= 2` is **`UNSAT [drat-trim 1.63 s]`**. Concrete optimum `NAF_tail = 3` (`20/23` zero expanded words `W[16..38]`, `δW[29] = -8, δW[36] = -8, δW[38] = +2^{16}`) is kernel-verified in `Sha256R39R40.wave65_r39_naf3_concrete_verified`.
   - **`SHA256-r40` (`s = 17, q = 15` max quiet zone):** `NAF_tail <= 5` is **`UNSAT [drat-trim 19.24 s]`**. Concrete optimum `NAF_tail = 6` (`ΔW[17..31] = 0`, using the self-quenching `σ_1` cycle `-2^{15} → -2^{28}-2^5 → -4 → +2^{15}`) is kernel-verified in `Sha256R39R40.wave65_r40_max15_self_quench_verified`.
   - **`SHA256-r40` (`s = 18, q = 14`):** `NAF_tail <= 5` is **`UNSAT [drat-trim 30.81 s]`** (`min NAF_tail = 6`).
   - **Broader `SHA-512` reversal:** While `SHA-256` `σ_1` admits `18/64` single-bit `NAF = 1 → 1` transitions and an infinite anti-periodic period-3 eigen-loop (`Sha256R39R40.sha256_sigma1_period3_eigenloop`, avg `4/3` signed bits/step), `SHA-512` `σ_1` has **`0/128` (`UNSAT [drat-trim 0.204 s]`, `min NAF_out = 2`)**, eliminating the `1 → 1 → 2 → 1` eigen-loop and raising `SHA-512` `r39 s=16 q=13` to `min NAF_tail = 4`.
5. **Universal all-bit-width `SHA-2` local-collision minimum span (`L_min == 9` — `Sha2Lmin9AndSha512.sha2_all_width_no_lc_le_8`)!**
   - Purely symbolic proof over ANY `BitVec w` and ANY step functions `f1, f2(a, b, c)` (simultaneously covering `SHA-256`, `SHA-512`, `SHA-224`, `SHA-384`): **NO local collision (`state 0 = state' 0`, `M ≠ M'`, `state L = state' L`) exists for ANY `L ≤ 8`!** (Maximality of `k_max` forces `e_{k+4} - a_{k+4} = d_{k+3} - f2(a_{k+3}, b_{k+3}, c_{k+3})` to pull `a_k = a'_k` all the way down to `0`.) `L = 9` is achieved in `0.13 s`.
   - **Concrete `SHA-512` witness & `5`-μs banded automaton:** Exploiting `s0_64 = ror(1) ^ ror(8) ^ shr(7)` having bandwidth `8` (`~1.3M` `64`-bit solves/sec on `64` cores), Wave 75 produced our first-ever **live `21`-step real fixed-IV full `512/512`-bit `SHA-512` collision (`2^{640}` family) + simultaneous `480/512`-bit `22`-step near-collision** — kernel-verified in `Sha2Lmin9AndSha512.sha512_21step_full_512bit_collision_and_22step_480bit_nearcol` (deriving FIPS 180-4 `H0_512`/`K512` from integer prime roots!).

### Exact open escape hatches for `SHA256-r39` and `SHA256-r40`
- **Two-sided local collisions (non-zero `ΔW` inside steps `0..15` AND short `q < 13` quiet zones)** combined with signed-bit state cancellations (Mendel–Nad–Schläffer / Li–Liu–Sun style): our `drat-trim` NAF optima fix a long trailing quiet zone starting at `s ∈ {16, 17, 18}`.
- **Exact all-width Double-Claw Standard-IV prefix & `E[5] + E[6] + E[7]`-neutral absorption (`proofs/Sha2DoubleClaw.lean`):**
  - `Sha2DoubleClaw.sha2_all_width_9step_std_iv_connect` proves symbolically over ALL bit widths `w` that explicit backward rewinding of `A[4..1]` + forward-solving of `W[0..8]` connects ANY chaining value `IV` to ANY target 8-word Step-9 state `(A[5..8], E[5..8])` with a free word `A[0]`.
  - `Sha2DoubleClaw.ch_neutral_third_arg_mod_sub` proves symbolically over ALL `w` that whenever `(E7' ^^^ E[7]) &&& (E_L[9] ^^^ E_R[9]) = 0`, modular `Ch` deltas agree identically across both lanes (`Ch(E_L[9], E[8], E7') - Ch(E_L[9], E[8], E[7]) = Ch(E_R[9], E[8], E7') - Ch(E_R[9], E[8], E[7])` mod `2^w`, zero borrow leakage).
  - `Sha2DoubleClaw.sha2_double_claw_e567_neutral_absorb` proves that perturbing `(A[0], E[5], E[6])` freely and `E[7]` on all `w - hw(E_L[9] ^^^ E_R[9])` neutral bits — absorbed via common modular shifts `(sh9, sh10, sh11)` on `W[9..11]` — preserves ALL modular differences `W_L[t] - W_R[t]` (`t ≥ 9`) AND reproduces `(A, E)` at Steps `9..10` and the full 8-word state at Steps `12 + k` bit-exact on BOTH lanes (`3w + (w - hw(ΔE[9]))` simultaneous free bits per `IV`, subject to downstream schedule-expansion filters on `W[16..27]`).
- **Correction on `s = 17, q = 15` (`r40`) trailing quiet-zone schedules (`Sha2DoubleClaw.sha2_r40_q15_s17_tail_lc_impossible`):**
  - Because `ΔW[17..31] = 0` first reignites at `W[32] ≠ W'[32]` (`δW[32] = -2^{15}` in `r40_s17_q15_naf6_global_opt`), only `8` steps (`32..39`) remain before Step `40`. By `L_min = 9` (`Sha2DoubleClaw.sha2_r40_q15_s17_tail_lc_impossible`), if `state 32 = state' 32` then `state 40 ≠ state' 40` — so `s = 17, q = 15` cannot close a single-block (`ΔIV = 0`) local collision at Step 40 (and both schedule-only NAF witnesses have `16/16` dense active words in `W[0..15]`, avg `~15.3` XOR bits/word); using `s = 17, q = 15` requires either a non-zero state across `17..31` or 2-block `ΔIV ≠ 0` feed-forward cancellation.
- **Tool:** `tools/sha2_naf_schedule_sat.py` (exact concrete-pair `(W, W')` NAF SAT + `drat-trim` for both `SHA-256` and `SHA-512`).

---

## 3. `SHA3-256-r6` (6-Round FIPS 202 `SHA3-256`, 1088-Bit Rate, 256-Bit Digest)

### What is proved NOT to work (and exact hypotheses)
1. **Final-round `χ_5` Row-0 cancellation is impossible for `22 / 32` patterns (`Sha3R6.sha3_256_chi5_valid_row0_patterns`).**
   - Under `π(x, y) = (y, (2x+3y) % 5)`, Row 0 of `B_6` equals the main diagonal `x = y` of `θ(A_5)` (`Sha3R6.keccak_pi_row0_iff_main_diag`).
   - A 5-bit Row-0 input difference `dx` can yield `ΔA_6[0..3] = 0` **if and only if** `dx ∈ {0, 16, 20, 21, 24, 26, 28, 29, 30, 31}` (`10/32`). Every nonzero valid pattern MUST activate the non-digest lane `L4` (`Sha3R6.sha3_256_valid_nonzero_requires_L4`).
2. **NO 3-round `SHA3-256` target collision (`χ_3 → R_4 → R_5`) can pass through ANY `1`-bit or `2`-bit `ΔB_4` at ANY probability (`W = ∞`!).**
   - **Proved dead end across ALL `C(1600, 1) + C(1600, 2) = 1,280,800` states (including every non-kernel pair!):** `hw(ΔB_4) <= 2` (`W = ∞`) is **`UNSAT [drat-trim 42.20 s]`** (`tools/sha3_w_inf_auditor.py`; causally verified `SAT` in `0.79 s` at `hw(ΔB_4) <= 4`). Every `6`-round trail with a 3-round connector must enter `B_4` with `hw(ΔB_4) >= 3`, or else use a `4`-round connector reaching `A_4`.
3. **Triple-in-kernel `RHO`-cycle chaining is algebraically impossible (`0` cycles across `4, 6, 8, 10` bits).**
   - **`4`-bit (`L = 2`):** `Sha3R6.keccak_f1600_no_l2_rho_cycle` proves `0` rectangle cycles exist (`0` axioms).
   - **`6`-bit (`L = 3`):** `Sha3R6.keccak_f1600_all_8_6bit_rhocycles_distinct_rows_and_tk_impossible` (and `_f800_`) proves that **ALL `8/8` `Keccak-f[1600]` cycles and ALL `20/20` `Keccak-f[800]` cycles** have an isolated self-bit under `π^{-1} ∘ ρ^{-1}` (because `π^{-1}` spreads every 5-bit row to 5 distinct columns, `keccak_inv_pi_spreads_row_to_five_distinct_cols`, and `DDT5[dx][e_x] > 0` forces `dx[x] = 1`, `ddt_single_out_forces_self_bit`), making `ΔA_3 ∈ ker(θ)` impossible. Exhaustive checks also find `0/139` (`8`-bit) and `0/13` (`10`-bit) triple-in-kernel cycles (and `0/1,858` across 200 random `RHO` tables).
4. **NO `6`-bit `RHO`-cycle reaches a `5`-round `SHA3-256` collision via `χ_3` (`0 / 32,768` branches!).**
   - `Sha3R6.keccak_f1600_5r_6bit_rhocycle_obstruction` proves exhaustively across all `8` cycles × all `4^6 = 4,096` `χ_3` outputs (`32,768` branches) that EVERY branch produces at least one forbidden `L4 = 0` Row-0 slice in `ΔB_4` (`min = 6` differing digest bits on `cyc[5]`, `7` on `cyc[0]`).

### Exact open escape hatches for `SHA3-256-r6` (and our `O(1)` `3`-round connector!)
- **Universal `χ_5` Directional-Derivative Linearization Theorem (`proofs/Chi5DerivativeLinearization.lean`):** For **EVERY** input difference `dx` with `hw(dx) >= 2` (all `26/31` non-single-bit nonzero `dx`, covering `296/316` nonzero fibers: all `120` `|S|=4` and all `176` `|S|=2` fibers), `χ_5` restricted to `S(dx, dy)` is **`100%` affine-linear on all `5/5` output bits**! Single-bit `dx = 1 << k` has `4/5` affine bits and a unique quadratic bit `(k + 1) % 5`.
- **Our `2`-Round & `3`-Round-Locked Bilinear-Radical Connector (`tools/sha3_bilinear_connector.py`):**
  - `--mode 2r`: Pulls ANY sparse `ΔB_1` back through `L^{-1}`, solves `R_0` + `χ_1` via `Kissat` (`0.4 s`), and extracts the exact bilinear radical (`rank = 4 / 126`) → **`2^{112}` (`SHA3-256`) / `2^{325}` (`TurboSHAKE128`)** `R_0 + R_1`-locked pairs (`2^{-7.68}`, `334,714` `4r` `SHA3-256` col/s, `244/256`-bit `5r` `SHA3-256` near-collision).
  - `--mode 3r`: Forbids `hw(ΔB_0[r]) == 1` on all `320` rows → **`bilin_rank = 0`**, **ALL `1,600` bits of `B_1` are `100%` affine-linear** (`dim = 64` `SHA3-256`, `98` `SHA3-224`, `194` `TurboSHAKE128`) → **ALL `1,600` bits of `B_2` have exact degree `<= 2`** → extracts a totally isotropic subspace locking **ALL THREE ROUNDS `R_0 + R_1 + R_2` with EXACT probability `1.000000` (`O(1)` `4`-round full `256`-bit collisions!!)**:
    - **`SHA3-256` (`135 B`):** `dim = 5` (`2^5 = 32` `100%`-colliding pairs); **`SHA3-224` (`143 B`):** `dim = 8` (`2^8 = 256` pairs); **`TurboSHAKE128` (`167 B`):** **`dim = 75` (`2^{75}` pairs via the `107`-bit `Q_2` linearization phase transition `194 - 107 - 12 = 75`!!)** → **`134,217,728 / 134,217,728` (`100.000000%`!) in `3.34 s` (`40.18M` col/s!)** + kernel-verified **`248/256`-bit (`hw = 8`) `5`-round (`5/12`) `TurboSHAKE128` near-collision** (`Sha3R6.turboshake128_5r_248bit_near_collision`).
  - **Defensive boundary:** `SHA3-512` (`576`-bit rate) and `512`-bit sponges are **`UNSAT [drat-trim 0.11–0.21 s]`**.
- **Open path to `5`-round and `6`-round `SHA3-256` collisions:**
  1. **2-block `32`-bit half-lane symmetric internal-differential + VOW attacks (noted by `0xplemonade`, tested & formalized in Waves 79–80):**
     - `DifflenBlake3AndKeccakSym.keccak_theta_rho_pi_chi_preserves_halflane_sym` proves symbolically for **ALL** lane widths `2*k` and ALL `(rho, pi)` tables that `χ ∘ π ∘ ρ ∘ θ` preserves half-lane symmetry identically — proving `ι` (`RC[ir]`) is the UNIQUE source of asymmetry.
     - On `1`-block `167` B `TurboSHAKE128`, `100%`-symmetric `A_1` is `UNSAT` (`0.10 s`), yet **`100%`-symmetric `A_2` (annihilating both `RC[0]` and `RC[1]`!) is `SAT` (`17.11 s`)**, kernel-verified in `DifflenBlake3AndKeccakSym.turboshake128_1blk_100pct_sym_a2_witness` (`dig_asym(R=1..6) = [47, 0, 5, 18, 67, 57]`, `110/128` symmetric digest bit-pairs at `4r`, while `SYM A_2 + DIG_SYM R=3,4` are `UNSAT` in `0.04–0.06 s`).
     - Multi-block (2-block) symmetric internal-differential + VOW attacks on `SHA3-256-r6` bypass our 1-block direct-differential barriers and are already publicly well below `2^{109}` on HashSmash.
  2. Target a **non-6-bit-RHO-cycle `ΔB_1`** (e.g., `hw(ΔB_4) >= 3` or QSLG multi-row `L4`-aligned patterns satisfying `VALID_ROW0_DIG0` at Round 5/6) with `tools/sha3_bilinear_connector.py --mode 3r`!
  3. Push the `2`-round differential `ΔM -> ΔA_1 -> L^{-1}(cyc[0])` below `rate_free` (`TurboSHAKE128` reached `eq0 + eq1 = 1,515` vs `1,336` free bits — `179` equations from a `1`-block `5r` full collision!).

---

## 4. Broader Cryptanalytic Results Included
- **`proofs/KeccakMagicLane.lean` (Cube / Algebraic Attacks on Keccak Sponges):** Proves that among all `25` lanes of `Keccak-f[1600]`, `24/25` have triangle-free Round-0 `χ_0` conflict graphs (yielding `24–30` mutually `χ_0`-independent bits, and `α >= 41` across two non-adjacent columns — enabling live `2^{33}` `6`-round `SHA3-256` / `TurboSHAKE128` distinguishers even when `ker(θ) ∩ adrs = {0}`!). **Uniquely, lane `(3, 1)` (`RHO = 55`, offsets `{8, 16}` with `8 + 8 = 16`) splits into `8` disjoint `C_8^2` rings**, proving exact `α = 16` across all `64` bits (`0` `Classical.choice`).
- **Cross-width `32 → 64`-bit reversals:** Both `BLAKE` (`G`-bijection symbolic for all `w`, `BLAKE2s`/`BLAKE3` `R2_Col`-MSB cliff) and `SHA-2` (`SHA-512` `σ_1` `0/128` `NAF = 1 → 1` vs `SHA-256` `18/64`, plus `SHA-512` `σ_1` injectivity in Lean 4) generalize cleanly across 32-bit and 64-bit families.

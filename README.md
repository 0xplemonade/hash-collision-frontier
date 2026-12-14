# `hash-collision-frontier`

Machine-checked impossibility proofs (Lean `4.34.1`, `0 sorry`, `0 native_decide`), reproducible `drat-trim` UNSAT certifiers, standalone cryptanalytic tools, and KAT-verified collision/near-collision witnesses for four reduced-round collision-resistance targets:

- **`BLAKE3-r3`** (3-round `BLAKE3`, plus `BLAKE2s-r3` & all-width `BLAKE` generalizations)
- **`SHA256-r39`** and **`SHA256-r40`** (39- and 40-step `SHA-256`, plus 64-bit `SHA-512` generalizations)
- **`SHA3-256-r6`** (6-round FIPS 202 `SHA3-256`, plus `Keccak-f[1600]` / `Keccak-f[800]` generalizations)

Start with **[`GUIDE.md`](GUIDE.md)** for the concise cryptanalyst's map of **what is proved NOT to work**, **exact hypothesis boundaries**, and **which escape hatches remain open**.

---

## Quick Verification (Zero Trust Required)

```bash
./verify_all.sh              # Compiles all 8 Lean 4.34.1 proof modules (76 #print-axioms headline theorems / 167 total decls, 0 sorry)
                             # + runs KAT & truth-table self-tests on all 4 Python tools & C sweeper
./verify_all.sh --with-sat   # Also replays live drat-trim UNSAT certificates + 4r SHA3-256 collisions
                             # (requires kissat/cadical and optionally drat-trim in PATH)
```

---

## Repository Contents

| Path | What it provides |
|---|---|
| [`GUIDE.md`](GUIDE.md) | Succinct cryptanalyst's field guide: proved dead ends, exact open escape hatches, and tool recipes |
| [`proofs/Blake3R3.lean`](proofs/Blake3R3.lean) | **8 headline `#print axioms` theorems (13 total decls):** all-width symbolic `G`-bijection & zero-`(a,b)` obstruction, exact 7-round `MSG_PERM` col-skip census, `{10,13}` obstruction, kernel-verified `2.0r` & `3.0r` (`BLAKE3-r3` + `3.5r` `238/256` near-col!) free-start full `512`-bit collisions, & kernel-verified `1.5r` `TRUE FREE-CV` (official prime-root `IV`) full `512`-bit collision |
| [`proofs/Sha256R39R40.lean`](proofs/Sha256R39R40.lean) | **15 headline `#print axioms` theorems (44 total decls):** explicit `GF(2)` inverses proving `σ_1` bijective on **both** `SHA-256` (`2^{32}`) and `SHA-512` (`2^{64}`), exact max `15`-step quiet zone, `q = 14` forced re-ignition (`SHA-256` & `SHA-512`), period-3 `σ_1` eigen-loop, kernel-verified optimal `r39` (`NAF=3`) & `r40` (`15`-zero `NAF=6`) schedules, `23`-step collision, & **kernel-verified world-record `24`-step (`37.5%`) real official fixed-IV full `256/256`-bit `SHA-256` collision (`sha256_24step_full_collision_and_dw25_dw26_zero`, `10/11` zero expanded words `dW[16..26]` with `dW[25]=dW[26]=0`, `2^{192}`/`2^{128}` `O(1)` families, prime-root `K32_25`!)** |
| [`proofs/Sha2Lmin9AndSha512.lean`](proofs/Sha2Lmin9AndSha512.lean) | **10 headline `#print axioms` theorems (23 total decls, 0 `sorry`, 0 `native_decide`):** **universal all-width symbolic proofs** (`sha2_all_width_no_lc_le_8`: `L_min == 9`; `sha2_all_width_w3_11_auto_dw25_zero` & `sha2_all_width_w24_linear_in_w10`: automatic `ΔW[25]=0` & bijective `W[24]` linearity in `W[10]`; **`sha2_s0_fixed_point_tz_lt_max_rot`** + `sha512_s0_fixed_point_no_tz_ge_8` & `sha256_s0_fixed_point_no_tz_ge_18`: exact trailing-zero ceiling `tz < r2` across ALL `SHA-2` schedule maps!), unique `hw = 2` `SHA-256` `s0` fixed point, & kernel-verified **`21`-step full `512/512`-bit `SHA-512` collisions** + **`502/512`-bit (`hw = 10`, `2^{-443.89}`) `22`-step near-collision** + **`7/10` zero expanded words `dW[16..20]=dW[23]=dW[25]=0`** witness powering our `31/80`-step `SHA-512` break! |
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **6 headline `#print axioms` theorems (25 total decls, `0 sorry`, `0 native_decide`):** all-width disjoint-support modular `Ch` neutral-bit invariance (`ch_neutral_third_arg_mod_sub`), all-width exact 9-step Standard-IV connector (`sha2_all_width_9step_std_iv_connect`), full all-width Double-Claw `E[5]+E[6]+E[7]`-neutral absorb (`sha2_double_claw_e567_neutral_absorb`), **all-width `dW[16]` & `dW[17]` modular-difference invariance (`sha2_double_claw_preserves_dw16_dw17`, zero `Classical.choice`!)**, and exact `L_min = 9` tail corollary for `r40 s=17, q=15` (`sha2_r40_q15_s17_tail_lc_impossible`) |
| [`proofs/Sha3R6.lean`](proofs/Sha3R6.lean) | **8 headline `#print axioms` theorems (24 total decls):** `χ_5` Row-0 digest-zero iff `L4 = 1`, `0` `L = 2` `4`-bit RHO-cycles, `0/8` (`Keccak-f[1600]`) & `0/20` (`Keccak-f[800]`) triple-in-kernel anti-chaining, exhaustive `32,768`-branch `5`-round `6`-bit RHO-cycle obstruction, kernel-verified `135`-byte `4r` `SHA3-256` full collision, & kernel-verified `167`-byte `TurboSHAKE128` simultaneous `4r` full collision + `248/256`-bit `5r` near-collision |
| [`proofs/Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | **7 headline `#print axioms` theorems (8 total decls, zero `Classical.choice`):** Universal `χ_5` Directional-Derivative Linearization Theorem — EVERY `hw(dx) >= 2` fiber `S(dx, dy)` (`296/316` nonzero fibers) makes `χ_5` `100%` affine-linear on all `5/5` output bits; EVERY `31/31` nonzero `dy` has a `DDT == 4` (`3`-equation!) `100%`-affine preimage (`chi5_every_nonzero_dy_has_ddt4_affine_preimage`, explaining our `--ddt4` leap to `2^{98}` `SHA3-224` & `2^{240}` `TurboSHAKE128`!); exact `317`-fiber census |
| [`proofs/KeccakMagicLane.lean`](proofs/KeccakMagicLane.lean) | **6 headline `#print axioms` theorems (9 total decls, zero `Classical.choice`):** unique triangle lane `(3, 1)` (`α == 16` across all 64 bits via `8` disjoint `C_8^2` rings) for Keccak cube/algebraic cryptanalysis |
| [`proofs/DifflenBlake3AndKeccakSym.lean`](proofs/DifflenBlake3AndKeccakSym.lean) | **16 headline `#print axioms` theorems (22 total decls, `0 sorry`, `0 native_decide`):** universal general multi-length (`lenB = lenA ^^^ d`) symbolic `BLAKE3` `1.0r` collision family, **world-record `1.5r` official real fixed-IV full `256/256`-bit folded `BLAKE3` collision (`62` B vs `63` B, `2^{224}` `O(1)` family!)**, **world-record `2.0r` `217/256`-bit (`hw = 39`, `2^{-101.96}`, unique `d=1` Double-Zero `G_3` annihilation + `drat-trim` `4`-bit odd-half floor!) real fixed-IV `BLAKE3` near-collision**, universal all-width Keccak `θ, ρ, π, χ` half-lane symmetry invariance, `RC[3]` weight-`1` asymmetry, `1`-block `SHA3-256` & `TurboSHAKE128` `digAsym(A_4) = 9` floor witnesses, first `2`-block arbitrary-`C_1` `100%`-sym `A_2` `SHA3-256` & `TurboSHAKE128` witnesses, **world-record `5r` `249/256`-bit (`hw = 7`) `TurboSHAKE128` AND real `135`-byte FIPS 202 `SHA3-256` (simultaneous `4r` full collision + exact `cyc[0]`-floor `5r` `249/256`!) near-collisions**, & `DDT == 4` `2^{238}`/`2^{240}` `4r` `O(1)` witness |
| [`tools/sha3_bilinear_connector.py`](tools/sha3_bilinear_connector.py) + [`tools/sha3_sweeper.c`](tools/sha3_sweeper.c) | **`2`-Round (`--mode 2r`) & `3`-Round-Locked (`--mode 3r [--ddt4 \| --max-ddt2 K]`) Bilinear-Radical Connector:** `2^{112}` `R_0+R_1` subspace (`2^{-7.68}`) AND `100.000000%` prob-`1` `O(1)` `R_0+R_1+R_2` subspaces (**FIPS 202 `SHA3-256` `2^{31}` via `--max-ddt2 42` at `55.81M` col/s + `249/256` `5r` floor!**, `SHA3-224` `2^{98}` via `--ddt4`, `TurboSHAKE128` `2^{240}` via `--ddt4`!) |
| [`tools/sha3_w_inf_auditor.py`](tools/sha3_w_inf_auditor.py) | Weight-independent (`W = ∞`) 3-round Keccak `χ`/DDT SAT auditor + `drat-trim` certifier + multi-width (`w = 8..64`) RHO-cycle census |
| [`tools/sha2_naf_schedule_sat.py`](tools/sha2_naf_schedule_sat.py) | Exact concrete-pair `(W, W')` signed-modular NAF SAT solver + `drat-trim` certifier for `SHA-256` and `SHA-512` |
| [`tools/blake3_arx_sat.py`](tools/blake3_arx_sat.py) | Exact Lipmaa–Moriai `xdp^+` SAT solver + `drat-trim` certifier for `BLAKE3` and `BLAKE2s` |
| [`datasets/`](datasets/) | Machine-readable verified bounds, concrete witnesses, and reproducible `drat-trim` receipts (`drat_receipts.tsv`) |

## Requirements
- **Lean proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (standard library only); `kissat` or `cadical` (and optionally `drat-trim`) for SAT/UNSAT certification; `cc -O3 -fopenmp` for `tools/sha3_sweeper.c`.

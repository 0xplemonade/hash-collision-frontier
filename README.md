# `hash-collision-frontier`

A compact, zero-cruft cryptanalyst's toolkit for four reduced-round collision-resistance targets: **`BLAKE3-r3`**, **`SHA256-r39`**, **`SHA256-r40`**, and **`SHA3-256-r6`** (plus their `64`-bit `SHA-512` and `TurboSHAKE128` generalizations).

Every file is organized by target — zero historical stepping stones, zero duplicated definitions, zero external Lean packages, and zero trust required:

- **Start here:** **[`GUIDE.md`](GUIDE.md)** opens with a 1-screen **Frontier Scorecard** (proved dead ends, current best live records, strongest open attack vectors, and exact commands to run).
- **Machine-checked proofs (`proofs/`):** `5` target-aligned Lean `4.34.1` modules (`86` `#print axioms` headline theorems, `0 sorry`, `0 native_decide`).
- **Standalone tools (`tools/`):** `5` zero-dependency solvers, `drat-trim` certifiers, and OpenMP sweepers.
- **Verified data (`datasets/`):** machine-readable bounds, witnesses, and `18` reproducible `drat-trim` (`s VERIFIED`) receipts.

---

## Quick Verification

```bash
./verify_all.sh              # Compiles all 5 Lean 4.34.1 proof modules (86 checked theorems, 0 sorry)
                             # + runs KAT, truth-table, & solver self-tests on all 5 tools + C sweeper
./verify_all.sh --with-sat   # Also replays live drat-trim UNSAT certificates + 3r-locked 4r SHA3-256 collisions
                             # (requires kissat/cadical and optionally drat-trim in PATH)
```

---

## Repository Contents

| Path | What it provides |
|---|---|
| [`GUIDE.md`](GUIDE.md) | Day-1 Cryptanalyst's Briefing: 1-screen Frontier Scorecard, proved dead ends, exact hypothesis boundaries, and open escape hatches |
| [`proofs/Blake3.lean`](proofs/Blake3.lean) | **20 checked theorems (`1.1 s`):** all-width symbolic `G`-bijection & zero-`(a,b)` obstruction, **paired universal all-width all-rotation `G` annihilation laws: `G(a,-1,0,0;-a,0)` Bitwise-NOT (`Δa=Δc=0`) AND `blake_G_universal_all_width_dbd0_2bit_modular_identity` (`Δb=Δd=0, Δa=Δc=2^{b+w-r1}+1`, all `0 < b ≤ r1 < w`!)**, universal all-width all-CV `RFC 7693` `BLAKE2` `1.5r` full-state collision, universal all-width zero-carry `G(Δmx=+1)` exact `14`-bit propagation, `MSG_PERM` col-skip census, universal `1.0r` `BLAKE3` diff-length family, universal `G_4+G_6` & `Δc7=Δc15=0` `G_5+G_7` fold-partition theorems, & current-best witnesses (`BLAKE3` real-IV `1.5r` `256/256`, `2.0r` `238/256` [`2^{-165.28}`] & `2.5r` `181/256` [`47v63B`, shattering `2.5r` folded `BLAKE3` at `899.8σ` / `3,208.3σ`!], `3.0r` `FREE-16` `512/512` + `3.5r` `238/256`; `BLAKE2b` real-IV `1.5r` `1,024/1,024` + `2.0r` `484/512` + `2.5r` `393/512` & **free-start `ΔS0[12]=256` `2.5r` `471/512` [`2^{-309.76}`]**; `BLAKE2s` real-IV `1.5r` `512/512` + `2.0r` `228/256` & **free-start `ΔS0[12]=16` `2.5r` `214/256` [`2^{-94.74}`]**) |
| [`proofs/Sha2ScheduleAndRecords.lean`](proofs/Sha2ScheduleAndRecords.lean) | **21 checked theorems (`4.8 s`):** universal all-width `16`-zero rigidity & `q=14` forced re-ignition, universal `L_min = 9` local-collision bound, universal automatic `ΔW[25]=0` & bijective `W[24]` linearity in `W[10]`, universal fixed-point trailing-zero ceiling `tz < r2` (`SHA-512 tz ≤ 7`, `SHA-256 tz ≤ 17`), explicit `GF(2)` `σ1` inverses (`SHA-256` & `SHA-512`), optimal `r39` (`NAF=3`) & `r40` (`NAF=6`) schedules, `24`-step `SHA-256` (`13/17` zero `W[16..32]`, `dW[25,26,28,30,32]=0`), & `21`-step `SHA-512` (`502/512` `22`-step + `dW[23]=dW[25]=0` `31/80`-step witness) |
| [`proofs/Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | **6 checked theorems (`1.1 s`):** all-width 9-step Standard-IV connector, disjoint-support modular `Ch` neutral-bit invariance, `E[5]+E[6]+E[7]` neutral absorption, all-width `dW[16..17]` modular-difference invariance, & `r40 s=17, q=15` tail `L_min = 9` impossibility |
| [`proofs/Keccak.lean`](proofs/Keccak.lean) | **31 checked theorems:** **universal all-width `(K, V)` affine-hull soundness engine (`keccak_round_kv_affine_hull_sound`), global `1/800`-branch miracle-orbit `(3,1)+(3,4)` uniqueness theorem (`keccak_f1600_unique_miracle_orbit_3134_hw12_dB4`), WORLD-FIRST symbolic `100.000%` deterministic `7/12`-round (`58.3%`) `A_7[3,0].b53 = B_7[3,0].b53` & `6r` `127/256`-det theorem (`keccak_f1600_7r_deterministic_bit_out3_b53_and_6r_127det`), & symbolic `6/24`-round (`25.0%`) `FIPS 202` `SHA3-256` (`11/256` det.) & `SHA3-224` (`9/224` det.) `cyc0` `hw=5` theorem (`keccak_f1600_cyc0_hw5_sha3_256_6r_11det_and_sha3_224_9det`)**, `0`-axiom `χ_5` `±1/4` & `±1/2` bias theorem, `7r` `ΔB_6` lock theorem, same-column `θ`-cancellation, half-lane symmetry invariance, `RC[3]` asymmetry, `χ_5` Row-0 `L4` obstruction, `0/8` (`f[1600]`) & `0/20` (`f[800]`) anti-chaining, `32,768`-branch `5r` obstruction, `800`-branch `2`-bit `ker(θ)` `5r` floor `hw ≥ 2`, magic lane `(3,1)` (`α = 16`), & current-best witnesses (`SHA3-256` `4r` full + `5r` `249/256`; `FIPS 202` `SHAKE128` `5r` FULL `160/160` + `254/256` & `6r` `224/256` [`hw=32`, `2^{-120.36}`]; `RFC 9861` `TurboSHAKE128` `4r` full + `6r` `213/256` [`1`-blk] / `222/256` [`2`-blk]) |
| [`proofs/Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | **8 checked theorems (zero `Classical.choice`):** Universal `χ_5` Directional-Derivative Linearization (`hw(dx) ≥ 2` → `100%` affine on all `5/5` output bits), universal `DDT == 4` (`3`-eq) coverage for all `31/31` nonzero `dy`, & **`DDT == 4` exact `3`-constant-output-equation theorem (`chi5_ddt4_image_has_3_constant_output_eqs`, proving the `640`-dim `A_1`-constant-space obstruction!)** |
| [`tools/blake3_arx_sat.py`](tools/blake3_arx_sat.py) | Exact Lipmaa–Moriai `xdp^+` SAT solver + exact concrete-pair `--g-audit` (`g-fold-floor`, `double-zero-c3c7`, `double-zero-c3c11`, `double-zero-c7c15`, `g-out-floor`) + `drat-trim` certifier |
| [`tools/sha2_naf_schedule_sat.py`](tools/sha2_naf_schedule_sat.py) | Exact concrete-pair `(W, W')` signed-modular NAF SAT solver + `drat-trim` certifier (`SHA-256` & `SHA-512`) |
| [`tools/sha2_domino_solver.py`](tools/sha2_domino_solver.py) | Exact `GF(2)`-carry-intersection `S0Solver32`, `W`-free 4-step digest peeler, & `SHA-256`/`SHA-512` frontier witness + distinguisher runner |
| [`tools/sha3_bilinear_connector.py`](tools/sha3_bilinear_connector.py) + [`tools/sha3_sweeper.c`](tools/sha3_sweeper.c) | `2r` & `3r`-locked (`--ddt4` / `--max-ddt2 K`) Keccak bilinear-radical connector (`2^{31}` `SHA3-256`, `2^{98}` `SHA3-224`, `2^{240}` `TurboSHAKE128` at exact prob `1.0`) + `2×`-faster OpenMP Gray-code sweeper (`HAS_DA3_L` + Row-0 final round) |
| [`tools/sha3_w_inf_auditor.py`](tools/sha3_w_inf_auditor.py) | Weight-independent (`W = ∞`) `3`-round Keccak SAT auditor + `drat-trim` certifier + multi-width RHO-cycle census |
| [`datasets/`](datasets/) | Verified JSON bounds/witnesses + `18` reproducible `drat-trim` receipts (`drat_receipts.tsv`) |

## Requirements
- **Lean proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` or `cadical` (and optionally `drat-trim`) for SAT/UNSAT certification; `cc -O3 -fopenmp` for `tools/sha3_sweeper.c`.

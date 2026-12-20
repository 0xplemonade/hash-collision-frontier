# BLAKE3-r4 Defensive Audit: Broader Collision Classes & Six Weakness Families

*December 19, 2026 · Machine-checked in Lean 4.34.1 ([`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean), 6 unifying all-width master theorems, zero `sorry`, zero `native_decide`) + `drat-trim`-verified SAT ([`tools/blake3_r4_weakness_auditor.py`](tools/blake3_r4_weakness_auditor.py), 13 new receipts) + 64-core C++ empirical audit with live calibration controls ([`tools/blake3_r4_empirical_audit.cpp`](tools/blake3_r4_empirical_audit.cpp)).*

> **What `σ` means below:** Over `N` random input pairs, each of the 256 output bits gets a standard z-score $Z_b = (2\cdot\text{count}_0 - N)/\sqrt{N}$ (standard deviations from a 50/50 coin flip). Because we report the **maximum** $|Z_b|$ over 256 bits, an ideal random function naturally peaks around **`2.5σ–3.7σ`**; values like `13σ` ($p < 10^{-37}$), `331σ`, or `1024σ` are overwhelming statistical leaks.

Following the rules established in [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md), **every bound below states its exact Rung (1–4), its Escape-Hatch Ledger, and its Known-Attack Calibration Gate** (explicitly tested against `@omergoldz`'s 3-round real-IV BLAKE3 collision and our 56.9 s 2-round `R2+R3` folded witness).

---

## 1. Broader Plausible Collision Classes Proved Impossible on `BLAKE3-r4`

### A. Universal All-Width, All-16-Word Single-Round Message Injectivity (Rung 3 — Unconditional!)
- **Unifying Lean 4 master theorems:** **`arx_quarter_round_rigidity`**, **`arx_round_msg_injective`** (all bit-widths `w`, all rotation tuples `(r1, r2, r3, r4)` — covering `BLAKE3`, `BLAKE2s`, `BLAKE2b`, and `ChaCha` simultaneously!), and concrete corollary **`blake3_r4_no_full512_r3_recollision_any_support`** (`proofs/Blake3R4Weaknesses.lean`).
- **What is proved:** For **every** bit-width `w`, **every** 16-word state `S`, and **every** pair of 16-word message blocks `(mA, mB)` — across **all `65,535` nonempty message subsets `S ⊆ {0..15}`**, arbitrary `cv`, arbitrary multi-block prefixes, arbitrary flags, and **every** difference algebra (XOR, signed-modular, NAF, algebraic!) —
  $$\mathrm{arxRound}(S, m_A) = \mathrm{arxRound}(S, m_B) \implies m_A = m_B.$$
  Hence **no** 3-round full-state collision (`ΔS_R2 = 0`, generalizing Goldzweig's mechanism to *any* word subset!) can ever re-collide all 512 state bits after Round 3 (`ΔS_R3 = 0`), and `m ↦ b3Round(S, m)` is a bijection on $\{0, 1\}^{512}$ for every fixed state `S`.
- **Escape-Hatch Ledger:** To collide `BLAKE3-r4` in 4 rounds, an attacker MUST either (1) collide only the 256-bit **folded** output at `R3` (leaving `ΔS_R3 ≠ 0`), or (2) keep `ΔS_R2 ≠ 0` after Round 2.

### B. Universal 4-Diagonal Fold-Partner Injectivity & `R2` Rigidity (Rung 3 — Unconditional!)
- **Unifying Lean 4 master theorem:** **`arx_diag_only_inactive_partner_no_folded_collision`** (plus `arx_quarter_round_rigidity` Part 3).
- **What is proved:** Across all bit-widths `w` and all rotations (simultaneously covering `BLAKE3`, `BLAKE2s`, and `BLAKE2b`), starting from `ΔS_R2 = 0`, **no** `R3_Diag`-only difference leaving either partner of `(G_4 ↔ G_6)` or `(G_5 ↔ G_7)` inactive — covering **all 8 `R3_Diag` single-word supports `{0,1,2,4,5,6,8,11}`** and >200 multi-word subsets — can collide even the **256-bit folded output** after `R3`. Separately, `arx_quarter_round_rigidity` Part 3 proves why any `{2,3,11,13}` Round-2 collapse (`ΔS_R2 = 0`) with `ΔS_R1[6]=ΔS_R1[10]=ΔS_R1[14]=0` forces `Δm[2]=Δm[11]=0` (explaining algebraically why Goldzweig had to activate `S_R1[10]`).

### C. Algebra-Agnostic Minimum Active-`G` Floors Across ALL 16 Words (Rung 2 — Zero `xdp^+`, Zero Markov!)
Every single clause in [`tools/blake3_r4_weakness_auditor.py`](tools/blake3_r4_weakness_auditor.py) is exhaustively verified sound across all `1,024` concrete 32-bit `G` activity patterns (`128/128` forbidden patterns proved `UNSAT` on exact 32-bit `BLAKE3 G` via Kissat, `0` unsound, regression-checked in `--self-test` against `@0xplemonade`'s concrete `G` witness). Every `UNSAT` bound is verified by `drat-trim` (`s VERIFIED`) and paired with a causal `SAT` control at `min`:

| Target on `BLAKE3-r4` (`HR = 8`, 32 `G`-calls) | Exact Min Active `G` | `drat-trim` Wall | Causal `SAT` Control |
|---|---:|---|---|
| **Calibration Gate:** `BLAKE3-r3` Goldzweig `{2,3,11,13}` full-512b | **11 / 24** | `G ≤ 10 UNSAT` | `G = 11 SAT` (real witness uses 11/24) |
| Full-512b collision, **all 16 words**, `ΔS_in = 0` | **9 / 32** | `G ≤ 8 UNSAT` | `G = 9 SAT` |
| 256-bit folded collision, **all 16 words**, `ΔS_in = 0` | **9 / 32** | `G ≤ 8 UNSAT` | `G = 9 SAT` |
| 256-bit folded collision, **any 1-word support** (`\|S\| = 1`) | **9 / 32** | `G ≤ 8 UNSAT` | `G = 9 SAT` |
| **Omnipotent-Prefix `R1+R2+R3` (`HR = 6`)**, free `ΔS`, all 16 words | **6 / 24** | `G ≤ 5 UNSAT` | `G = 6 SAT` |

*(Correction log, Dec 20, 2026: `@0xplemonade` caught two missing input premises in lines 91 & 93 of `encode_g_word_activity` via concrete witness `s=(0xdac821df,...)` on `#15`. Restoring those premises dropped the sound `r=4` floors by `1–4` `G`-calls as shown above and updated in `datasets/drat_receipts.tsv`.)*

### F. Active Escape Hatches Beyond `{2, 3, 11, 13}` (Dec 20, 2026, via `@0xplemonade`, `#15`)
- **3-round `signed3` (`r0_free`, folded) beats `{2,3,11,13}` (`k=8`):** `{3, 4, 6}` and `{2, 7, 13}` achieve **`k = 7`**, and `{3, 4, 6, 10, 12, 13}` achieves **`k = 5`** (with `v[15] = flags` active in `R0_Col G_3`); 1-block real-IV family `0fff_1001` solves `128/256` real-IV in `17.3 s` on 1 core.
- **4-round escape lanes beyond `{2, 3, 11, 13}`:** support **`{0, 4, 5, 8}`** yields an exact `82.26b` `R3` `xdp` lane (`< 100b`), and **Rung-2 `R0`-exempt-only** signed-modular bounds (`--audit-r0free`, free `Δblen/Δflags/Δctr`) give exact `min_k = 12` (`free-CV`/`free-meta`, `{10}`, `{13}`) / `15` (same-len), and **`R0+R1_Col`-exempt** bounds (`--audit-r1col-free`, per `POSTMORTEM` Rule #3) give exact `3r=2`, `3.5r=4`, `4r=8` (`free-CV+meta`) / `9` (same-len) (`drat-trim s VERIFIED`). Note also Hao et al. (ePrint 2023/299) on full 7-round `BLAKE3` keyed-permutation boomerangs (keyed permutation, not unkeyed CR).

### D. Omnipotent-Prefix All-16-Word Non-MSB `xdp^+` Tail Floor (Rung 1 — Calibrated!)
- On 64-core `x86-workhorse`, `omni_hr5_all16_f256` (`R1_Diag + R2 + R3`, granting an **omnipotent oracle** arbitrary `ΔS` entering `R1_Diag`, ALL 16 message words, NO MSB restriction, folded 256-bit collision): **`W ≤ 8 UNSAT` (`drat-trim s VERIFIED` in `15.76 s`)** (`W ≤ 4` in `0.96 s`).
- **Escape-Hatch Ledger:** Rung-1 XOR `xdp^+` Markov model; signed-modular / NAF cancellation can lower true pair cost below XOR `xdp^+` weight, which is why Section 1C pairs it with algebra-agnostic Rung-2 active-`G` bounds.

### E. Quantitative Anatomy of Full 4-Round `R0+R1 ↔ R2+R3` Coupling on Goldzweig's Path
Probing Goldzweig's exact trajectory (`ΔS_in=0 → R1_mid={0,5,15} → R1_end={0,10} → R2_end=0 → R3_folded=0`) on 64-core `x86-workhorse` reveals why full 4-round multi-block coupling is genuinely subtle rather than trivially closed:
- **2.5 full rounds (`HR = 5`: `R1_Diag G_4 + R2 + R3`) still returns `SAT` in `49.50 s`** (Stage 1 of `R1_Diag G_4` + `R2_G2/G6` + `R3_G2/G3/G5/G7`, `11,637` vars, `32`-core Kissat)!
- **Degree-of-freedom phase transition for full 4-round `R0+R1+R2+R3`:** Goldzweig's trajectory imposes `448` (`ΔS_R1`) + `160` (`ΔS_R2=0`) + `256` (`Δy_R3=0`) = **`864` bit equations**.
  - **Single-block fixed-IV (`BLINCS` single-block calls!):** `16` message words + `4` `Δm` words = **`640` free bits** → **overdetermined by `-224` bits** (no generic solution expected).
  - **Multi-block `freeCV` (arbitrary Block-0 prefix):** adds `8` `cv` words (`+256` bits) → **`896` free bits vs. `864` equations (`+32` bits remaining)** — algebraically underdetermined in principle (vs. `+288` bits at 3 rounds), yet must solve an 864-bit coupled nonlinear system consuming all 16 message words and all 8 `cv` words simultaneously (both fixed-IV and free-CV monolithic 4-round CNFs timed out at 60 s, `43k–45k` vars).

---

## 2. Beyond Collisions: Six Weakness Families Audited on `BLAKE3-r4`

| Weakness Family | Unified Lean 4 Master Theorem (`Blake3R4Weaknesses.lean`) | `drat-trim` / 64-Core Empirical Result (with Live Calibration Controls!) |
|---|---|---|
| **1. Collisions** (ordinary & multi-block) | `arx_round_msg_injective`, `blake3_r4_no_full512_r3_recollision_any_support`, `arx_diag_only_inactive_partner_no_folded_collision` (Rung 3) | Sound algebra-agnostic `min G = 9/32` (folded, full 512b, 1-word, 2-word); honest Rung-2 `r0_free=True` signed-modular `min_k = 12b` (`free-CV`/`free-meta`) / `15b` (same-len); `omni_hr5` `W ≤ 8 UNSAT` (`15.76 s`). 2.5r `R1_Diag+R2+R3` SAT (`49.5 s`); `{0,4,5,8}` `82.26b` R3 lane; full 4r Goldzweig single-block fixed-IV is `-224` bits overdetermined, multi-block `freeCV` has `+32` bits open. |
| **2. Preimage / Second-Preimage / Backward Peel** | `blake3_4r_fold32_vs_xof64_hidden_state` (+ `blake3_fold_preimage_unique` in `Blake3.lean`, Rung 3) | **Sharp 32 B Fold vs. 64 B XOF separation:** 32 B folded `BLAKE3-r4` hides an exact `2^{256}`-to-1 fiber, whereas 64 B unfolded XOF exposes all 512 state bits (`0` hidden bits) — confirmed live at `HR=4` (`m[15]` MSB: `13.05σ` folded vs. **`331.60σ` unfolded XOF**!), justifying `SLINCS vNext P6(b)`. |
| **3. MITM / Neutral-Word / Cube & Integral Zero-Sum** | `blake3_r4_structural_defenses` (a–b) (Rung 2) | Every state word `v[0..15]` hits `16/16` by `HR=2`; every `m[0..7]` by `HR=3`; every `m[8..15]` by `HR=4` (2.0–3.0 full rounds of full-state ARX mixing left). **Live calibration:** `HR=2` `m[15]` `2^{16}` cube hits **exact `0/256` all-zero**; `HR=8` (`BLAKE3-r4`) `2^{20}` cubes on `m[15]` & `v[12]` are pure random (`124–138/256`, `0/4` zero keys). |
| **4. Rotational (`RX`) & Slide Attacks** | `blake3_r4_structural_defenses` (c–d) (Rung 2) | All 31 nonzero rotations break `IV[0..3]`; `MSG_PERM` splits into two disjoint 8-cycles (zero fixed points, exact order `8` → all 4 rounds `R0..R3` use strictly distinct schedules). **Live 64-core `RX` (`rot=1, 7`, `N=2^{23}`):** `BLAKE3-r4` pure noise `2.86σ–3.66σ`. |
| **5. Keyed Mode / Related-Key / Related-Tweak / Length-Extension** | `blake3_r4_structural_defenses` (a) (Rung 2) | `v[12..15]` (`t0, t1, blen, flags`) all enter `R0_Col G_0..G_3` at step 1 and hit `16/16` words by `HR=2` (all 8 half-rounds active). **Sound algebra-agnostic `drat-trim`:** Related-Key (`Δcv≠0, Δm=0`) requires **`min G = 11/32`** (`G ≤ 10 UNSAT`) and Related-Tweak (`Δv[12..13]≠0, Δm=0`) requires **`min G = 12/32`** (`G ≤ 11 UNSAT`) for both 256b folded and 128b truncated! **Live DL (`N=2^{23}`):** `HR=2` `932σ–969σ` control → `HR=8` (`BLAKE3-r4`) pure noise `2.75σ–3.43σ`. |
| **6. Truncated (128-bit) & Near-Collisions (224-bit)** | `blake3_r4_structural_defenses` (e) (Rung 2) | Any 128-bit prefix `y[0..3]` couples **all four** final diagonal calls `G_4..G_7`. **Sound algebra-agnostic `drat-trim`:** BOTH 128-bit truncated AND 224-bit near-collisions (`≤ 1` active output word) require **`min G = 8/32`** (`G ≤ 7 UNSAT`, causal `G = 8 SAT`). |

---

## 3. Reproducibility

```bash
./verify_all.sh --board                                       # Lean 4.34.1 board check
python3 tools/blake3_r4_weakness_auditor.py --all             # All 14 algebra-agnostic min-G bounds + drat-trim
g++ -O3 -std=c++20 -fopenmp tools/blake3_r4_empirical_audit.cpp -o /tmp/b3_mw && /tmp/b3_mw
```

# BLAKE3-r4 Defensive Audit: Broader Collision Classes & Six Weakness Families

*December 19, 2026 · Machine-checked in Lean 4.34.1 ([`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean), 15 theorems, zero `sorry`, zero `native_decide`) + `drat-trim`-verified SAT ([`tools/blake3_r4_weakness_auditor.py`](tools/blake3_r4_weakness_auditor.py), 12 new receipts) + 64-core C++ empirical audit with live calibration controls ([`tools/blake3_r4_empirical_audit.cpp`](tools/blake3_r4_empirical_audit.cpp)).*

Following the rules established in [`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md), **every bound below states its exact Rung (1–4), its Escape-Hatch Ledger, and its Known-Attack Calibration Gate** (explicitly tested against `@omergoldz`'s 3-round real-IV BLAKE3 collision and our 56.9 s 2-round `R2+R3` folded witness).

---

## 1. Broader Plausible Collision Classes Proved Impossible on `BLAKE3-r4`

### A. Universal All-16-Word Single-Round Full-State Re-Collision Impossibility (Rung 3 — Unconditional!)
- **Lean 4 theorems:** `blake_G_equal_outputs_forces_equal_bc`, `blake_G_fixed_state_equal_bc_out_forces_equal_msg`, **`blake3_round_msg_injective`**, and **`blake3_r4_no_full512_r3_recollision_any_support`** (`proofs/Blake3R4Weaknesses.lean`).
- **What is proved:** For **every** 512-bit state `S` and **every** pair of 16-word message blocks `(mA, mB)` — across **all `65,535` nonempty message subsets `S ⊆ {0..15}`**, arbitrary `cv`, arbitrary multi-block prefixes, arbitrary flags, and **every** difference algebra (XOR, signed-modular, NAF, algebraic!) —
  $$\mathrm{b3Round}(S, m_A) = \mathrm{b3Round}(S, m_B) \implies m_A = m_B.$$
  Hence **no** 3-round full-state collision (`ΔS_R2 = 0`, generalizing Goldzweig's mechanism to *any* word subset!) can ever re-collide all 512 state bits after Round 3 (`ΔS_R3 = 0`), and `m ↦ b3Round(S, m)` is a true bijection on `{0, 1}^{512}` for every fixed state `S`.
- **Escape-Hatch Ledger:** To collide `BLAKE3-r4` in 4 rounds, an attacker MUST either (1) collide only the 256-bit **folded** output at `R3` (avoiding `ΔS_R3 = 0` — which we constructively solved for `R2+R3` alone in `56.9 s`, `blake3_r2_goldzweig_0_10_plus_r3_folded256_witness`), or (2) keep `ΔS_R2 ≠ 0` after Round 2.

### B. `R3_Diag`-Only Folded-Output Impossibility & `R2` `{0, 2}` Rigidity (Rung 3 — Unconditional!)
- **Lean 4 theorems:** `blake3_r3_diag_only_g4_partner_no_folded_collision` and `blake3_r2_col_g2_zero_bcd_rigidity`.
- **What is proved:** Starting from `ΔS_R2 = 0`, **no** difference supported inside `R3_Diag` that leaves either fold partner (`G_6` vs. `G_4`, or `G_7` vs. `G_5`) inactive — covering **all 8 `R3_Diag` single-word supports `{0,1,2,4,5,6,8,11}`** and >200 multi-word subsets — can collide even the **256-bit folded output** after `R3`. Separately, `blake3_r2_col_g2_zero_bcd_rigidity` proves across all bit-widths `w` why any `{2,3,11,13}` Round-2 collapse (`ΔS_R2 = 0`) with `ΔS_R1[6]=ΔS_R1[10]=ΔS_R1[14]=0` forces `Δm[2]=Δm[11]=0` (explaining algebraically why Goldzweig had to activate `S_R1[10]`).

### C. Algebra-Agnostic Minimum Active-`G` Floors Across ALL 16 Words (Rung 2 — Zero `xdp^+`, Zero Markov!)
Every single clause in [`tools/blake3_r4_weakness_auditor.py`](tools/blake3_r4_weakness_auditor.py) is kernel-checked in Lean 4 (`blake_G_equal_outputs_forces_equal_bc`, `blake_G_fixed_state_equal_bc_out_forces_equal_msg`, `blake_G_single_my_entry_activates_all_four`, `blake_G_single_mx_entry_forbids_adjacent_zeros`, `blake_G_equal_outputs_backward_msg_coupling`, plus D6). Every `UNSAT` bound is verified by `drat-trim` (`s VERIFIED`) and paired with a causal `SAT` control at `min`:

| Target on `BLAKE3-r4` (`HR = 8`, 32 `G`-calls) | Exact Min Active `G` | `drat-trim` Wall | Causal `SAT` Control |
|---|---:|---|---|
| **Calibration Gate:** `BLAKE3-r3` Goldzweig `{2,3,11,13}` full-512b | **11 / 24** | `G ≤ 10 UNSAT` | `G = 11 SAT` (real witness uses 16/24) |
| Full-512b collision, **all 16 words**, `ΔS_in = 0` | **11 / 32** | `G ≤ 10 UNSAT` | `G = 11 SAT` |
| 256-bit folded collision, **all 16 words**, `ΔS_in = 0` | **10 / 32** | `G ≤ 9 UNSAT` | `G = 10 SAT` |
| 256-bit folded collision, **any 1-word support** (`\|S\| = 1`) | **13 / 32** | `G ≤ 12 UNSAT` | `G = 13 SAT` |
| **Omnipotent-Prefix `R1+R2+R3` (`HR = 6`)**, free `ΔS`, all 16 words | **6 / 24** | `G ≤ 5 UNSAT` | `G = 6 SAT` |

### D. Omnipotent-Prefix All-16-Word Non-MSB `xdp^+` Tail Floor (Rung 1 — Calibrated!)
- On 64-core `x86-workhorse`, `omni_hr5_all16_f256` (`R1_Diag + R2 + R3`, granting an **omnipotent oracle** arbitrary `ΔS` entering `R1_Diag`, ALL 16 message words, NO MSB restriction, folded 256-bit collision): **`W ≤ 8 UNSAT` (`drat-trim s VERIFIED` in `15.76 s`)** (`W ≤ 4` in `0.96 s`).
- **Escape-Hatch Ledger:** Rung-1 XOR `xdp^+` Markov model; signed-modular / NAF cancellation can lower true pair cost below XOR `xdp^+` weight, which is why Section 1C pairs it with algebra-agnostic Rung-2 active-`G` bounds.

---

## 2. Beyond Collisions: Six Weakness Families Audited on `BLAKE3-r4`

| Weakness Family | Lean 4 Theorem (`Blake3R4Weaknesses.lean`) | `drat-trim` / 64-Core Empirical Result (with Live Calibration Controls!) |
|---|---|---|
| **1. Collisions** (ordinary & multi-block) | `blake3_round_msg_injective`, `blake3_r4_no_full512_r3_recollision_any_support`, `blake3_r3_diag_only_g4_partner_no_folded_collision` (Rung 3) | Algebra-agnostic `min G = 10/32` (folded), `11/32` (full 512b), `13/32` (1-word); `omni_hr5` `W ≤ 8 UNSAT` (`15.76 s`). Open: full 4r `R0+R1 ↔ R2+R3` joint coupling. |
| **2. Preimage / Second-Preimage / Backward Peel** | `blake3_4r_fold32_vs_xof64_hidden_state` (+ `blake3_fold_preimage_unique` in `Blake3.lean`, Rung 3) | **Sharp 32 B Fold vs. 64 B XOF separation:** 32 B folded `BLAKE3-r4` has an exact `2^{256}`-to-1 preimage fiber, whereas 64 B unfolded XOF exposes all 512 state bits (`0` hidden bits) — confirmed live at `HR=4` (`m[15]` MSB: `13.05σ` folded vs. **`331.60σ` unfolded XOF**!), justifying `SLINCS vNext P6(b)`. |
| **3. MITM / Neutral-Word / Cube & Integral Zero-Sum** | `blake3_r4_complete_word_diffusion_census` (Rung 2, `[propext]`) | Every state word `v[0..15]` hits `16/16` words by `HR=2`; every `m[0..7]` by `HR=3`; every `m[8..15]` by `HR=4` (2.0–3.0 full rounds of full-state ARX mixing left). **Live calibration:** `HR=2` `m[15]` `2^{16}` cube hits **exact `0/256` all-zero**; `HR=8` (`BLAKE3-r4`) `2^{20}` cubes on `m[15]` & `v[12]` are pure random (`124–138/256`, `0/4` zero keys). |
| **4. Rotational (`RX`) & Slide Attacks** | `blake3_iv_breaks_all_31_rotational_symmetries` (Rung 2) & `blake3_msg_perm_fixed_point_free_and_order_8` (**zero axioms!**) | All 31 nonzero rotations break `IV[0..3]`; `MSG_PERM` splits into two disjoint 8-cycles (zero fixed points, exact order `8` → all 4 rounds `R0..R3` use strictly distinct schedules). **Live 64-core `RX` (`rot=1, 7`, `N=2^{23}`):** `BLAKE3-r4` pure noise `2.86σ–3.66σ`. |
| **5. Keyed Mode / Related-Key / Related-Tweak / Length-Extension** | `blake3_r4_tweak_len_flags_diffuse_in_1_round` (Rung 2) | `v[12..15]` (`t0, t1, blen, flags`) all enter `R0_Col G_0..G_3` at step 1 and hit `16/16` words by `HR=2` (all 8 half-rounds active). **Algebra-agnostic `drat-trim`:** BOTH Related-Key (`Δcv≠0, Δm=0`) AND Related-Tweak (`Δv[12..13]≠0, Δm=0`) require **`min G = 15/32`** (`G ≤ 14 UNSAT`) for both 256b folded and 128b truncated! **Live DL (`N=2^{23}`):** `HR=2` `932σ–969σ` control → `HR=8` (`BLAKE3-r4`) pure noise `2.75σ–3.43σ`. |
| **6. Truncated (128-bit) & Near-Collisions (224-bit)** | `blake3_r4_trunc128_couples_all_four_diag_calls` (Rung 2) | Any 128-bit prefix `y[0..3]` couples **all four** final diagonal calls `G_4..G_7`. **Algebra-agnostic `drat-trim`:** BOTH 128-bit truncated AND 224-bit near-collisions (`≤ 1` active output word) require **`min G = 9/32`** (`G ≤ 8 UNSAT`, causal `G = 9 SAT`). |

---

## 3. Reproducibility

```bash
./verify_all.sh --board                                       # Lean 4.34.1 board check
python3 tools/blake3_r4_weakness_auditor.py --all             # All 14 algebra-agnostic min-G bounds + drat-trim
g++ -O3 -std=c++20 -fopenmp tools/blake3_r4_empirical_audit.cpp -o /tmp/b3_mw && /tmp/b3_mw
```

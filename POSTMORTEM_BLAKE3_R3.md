# Postmortem & Lessons Learned: Omer Goldzweig's (`@omergoldz`) Real-IV Full Collision on 3-Round BLAKE3

**Event.** On December 17, 2026, Omer Goldzweig (`@omergoldz`) published two distinct 129-byte messages (`m1`, `m2`) that produce an exact real-IV full 256-bit collision on 3-round BLAKE3 ([post `2133592917159629282`](https://x.com/omergoldz/status/2133592917159629282)).

**Independent check.** Run `python3 tools/audit_omergoldz_blake3_r3.py`. Both messages hash under 3-round official BLAKE3 (standard IV, chunk counter 0, official flags) to:

```text
7883eb5206c0265f0927bb753f8e76ac8a65b7955bf3e3752b3197f829ba7fc7
```

Block 1 (`64` bytes, `flags = 0`) achieves a **full 512-bit internal state collision** after `R2_Diag`, so all 16 final state words match before the XOR fold and any non-empty suffix appended after Block 1 collides. The pair does not collide on 4, 5, 6, or 7-round BLAKE3 (`122`, `125`, `121`, and `129` differing digest bits out of `256`).

---

## 1. Mechanical Audit of Every Published BLAKE3 Theorem Here

Every machine-checked proof in this repository remains mathematically true: **zero** Lean proofs and **zero** `drat-trim` receipts were contradicted. Plugging `(m1, m2)` directly into our theorems shows the exact premises that let a real-IV full collision walk straight past them:

| Published result | Checked status on `(m1, m2)` | Exact premise bypassed |
|---|---|---|
| `Spec.H3` (`proofs/Spec.lean`) | Outside domain | `Spec.H3` models one-block messages (`≤ 64` B, `cv = IV`, `flags = 11`). `(m1, m2)` is `129` B (`3` blocks): Block 0 chooses `cv1`; Block 1 collides at `flags = 0`; Block 2 (`0x00`) finalizes. |
| **D3** (output fold, `FRONTIER.md`) | **Satisfied** (0 contradictions) | Block 1 collides in all 512 state bits, trivially satisfying the fold. |
| **D6** (`b3Diag` + fold, `FRONTIER.md`) | **Satisfied** (0 contradictions) | `(G_4, G_6)` has pattern `(0,0,1,0, 0,1, 0,0,0,0)` and `(G_5, G_7)` is all-zero. D6 constrains only fixed-message (`m = 0`) calls; in `R2_Diag` the sole active call (`G_6`) uses `mR = 1` (`Δ⁺m[11] = -0x1dd00000`) to cancel `Δ⁺v[2] = +0x1dd00000`. |
| **72 BLAKE3 `drat-trim` receipts** (`datasets/drat_receipts.tsv`, `GUIDE.md`) | **All 72 satisfied** (0 contradictions) | Every single receipt missed `(m1, m2)` through one or more of four modeling gates: **weight cap** (63 receipts), **word-subset restriction** omitting `{2, 3, 11, 13}` (51 receipts), **MSB-only** `0x80000000` restriction (16 receipts), or **`HR = 5` (`2.5r`)** target instead of `HR = 6` (`3.0r`) (2 receipts). |

This separates two questions that defenders must keep distinct:
1. *Were our formal proofs logically sound?* Yes.
2. *Did we overclaim what those proofs established about real-IV collision resistance on 3-round BLAKE3?* **Yes — seriously.**

### Candid Overclaiming Audit
Sound proofs do not prevent overstated prose. Looking back at our own repository and companion notes, we made two concrete overclaiming errors:
- **Calling Rung-1 single-block XOR bounds "walls."** In `GUIDE.md` we presented single-block Lipmaa–Moriai XOR `xdp^+` SAT bounds (`W ≤ 128`) as broad 3-round collision barriers without placing their hypothesis gates (1-block `cv = IV`, XOR differential model, Markov independence past Round 0, word subsets, MSB-only) directly beside every headline.
- **Overclaiming on 64-byte `QuadFold` in our BLINCS white-box draft.** Our pre-break `BLINCS_WHITEBOX` draft claimed that 64-byte 4-ary `QuadFold` dominated 3-ary folding across tested cryptanalytic metrics. Those tests covered single-block XOR models and missed 64-byte cross-half signed-modular resonance (`{m[2], m[3], m[11], m[13]}`).

**What changed immediately in our engineering.** Goldzweig's break is already changing both our signature design and our analysis workflow: in our **SLINCS / BLINCS vNext** upgrade (`servil-software-factory/blincs-paper` milestone #1), we are replacing 64-byte `QuadFold` with **Parity-Locked `TriFold`** and strengthening low-volume non-tree calls with fixed-key **`Double`**; and in our proof workflow we adopted the 4-Rung Ladder, Escape-Hatch Ledger, and Known-Attack Calibration Gate below.

---

## 2. How the Collision Actually Works — and the Five Modeling Gaps It Exposed

Block 1 differs in exactly **four** message words:

| Word | `ΔXOR` (`hw`) | `Δ⁺ = w2 − w1 mod 2³²` (`NAF`) | Active slots `(R0, R1, R2)` |
|---|---:|---:|---|
| `m[2]` | `0x62d025d0` (12) | `+0x1dd01dd0` (8) | `R0_Col G1`, `R1_Col G0`, `R2_Col G2` |
| `m[3]` | `0x22300000` (4) | `+0x22100000` (3) | `R0_Col G1`, `R1_Col G1`, `R2_Col G0` |
| `m[11]` | `0x22d00000` (5) | `-0x1dd00000` (4) | `R0_Diag G5`, `R1_Diag G4`, `R2_Diag G6` |
| `m[13]` | `0x00002230` (4) | `-0x00001dd0` (4) | `R0_Diag G6`, `R1_Col G3`, `R2_Col G2` |

### Gap 1 · XOR `xdp^+` weight (`W = 910`, `W(R1+R2) = 425`) is a broken proxy for ARX collision cost
Under the exact Lipmaa–Moriai `xdp^+` metric encoded in `tools/blake3_arx_sat.py` (`(a + b) + m` grouping), Block 1's actual trail has:

```text
R0_Col = 118,  R0_Diag = 367  ->  W(R0)    = 485
R1_Col = 311,  R1_Diag =  63  ->  W(R1)    = 374
R2_Col =  39,  R2_Diag =  12  ->  W(R2)    =  51
------------------------------------------------
W(R1 + R2) = 425   (3.3x birthday!)
W_total    = 910   (7.1x birthday!)
```

A real laptop-found collision carries **`W(R1+R2) = 425` bits** in `xdp^+` for two compounding reasons:
- **Signed-modular cancellations look expensive in XOR.** In `R2_Col G_0` (`Δ⁺v[0] = -0x22100000`, `Δ⁺m[3] = +0x22100000`) and `R2_Diag G_6` (`Δ⁺v[2] = +0x1dd00000`, `Δ⁺m[11] = -0x1dd00000`), the first modular addition cancels to exact zero with **probability `1`** (`0` bits), yet split `(a+b)+m` `xdp^+` charged them `8` and `12` bits (exact 9-state `xdp3^+` on `(a+b+m)` scores `705.60b` total vs. `910.00b` split, with `R2_Diag` `6.00b` vs. `12.00b`). In `R2_Col G_2`, the 4-bit XOR mask `0x2230` represents `-0x1dd0`, `-0x2210`, and `+0x1dd0` via three 4-bit sign choices. Independent random-state Monte Carlo with the witness's exact additive differences (`@0xplemonade`, issue `#15`) measures **`R2 = 2^{-11.37}`** (`304,758` hits) and **`R1_Diag = 2^{-37.6}`** (`95%` CI `35.7–40.6`), giving combined **`R1_Diag + R2 ≈ 49` bits** (`95%` CI `47.1–52.0` — close to `blake3_signed_naf_auditor.py`'s `52.21` bits vs. `114` bits split `xdp^+`, correcting our earlier back-of-the-envelope `38`-bit estimate; note all are random-state probabilities, not attack costs).
- **Message freedom annihilates Markov independence past Round 0.** We added `--free-r0` assuming message modification stops after Round 0. In this trail, **7 unchanged message words (`m[0, 5, 7, 8, 9, 12, 14]`) never enter any active `G` call in `R1` or `R2`** (and `m[15]` enters `R2_Diag G_6` only after the difference has already vanished on `mx`). That leaves hundreds of bits of middle-out control over `R0` and `R1_Col` (`W = 485 + 311 = 796`), turning `W(R1_Col) = 311` from probabilistic work into constraint solving.

### Gap 2 · Word-subset slicing missed a cross-half schedule resonance
Every high-weight DRAT receipt (`W ≤ 64..128`) restricted `--active-words` to single words, `R0_Col {0..7}`, `R0_Diag {8..15}`, or `{9,11,13,15}`. The set `{2, 3, 11, 13}` crosses both halves (`{2, 3} ∈ R0_Col`, `{11, 13} ∈ R0_Diag`) and triggers a surgical convergence:
- `R0_Col`: only `G_1` active.
- `R1_Col`: `G_0, G_1, G_3` each collapse to a single active word (`v[0], v[5], v[15]`), all three landing in **one** diagonal call (`R1_Diag G_4`).
- `R1_Diag`: only `G_4` active, outputting `v[0] = -0x22100000`, `v[10] = +0x22100000`.
- `R2_Col` + `R2_Diag`: `G_0` and `G_6` cancel deterministically; only `G_2` does 12 bits of work.

### Gap 3 · 1-block target specs hide multi-block chosen-CV real-IV collisions
`Spec.H3` restricted BLAKE3 to `≤ 64` B (`cv = IV`, `flags = 11`). Real BLAKE3 allows arbitrary chaining prefixes. Here Block 0 (`m0[0..3]` nonzero, with `q1 - q0 = 128,407,127 ≈ 2^{26.94}` as `uint64`s) turns any chosen-CV / `flags = 0` middle-block collision on Block 1 into a full real-IV ordinary collision with one trailing byte (`0x00`). Restricting defensive specs to single-block fixed-IV targets misses real-IV attacks whenever prefix randomization buys freedom in Round 0.

### Gap 4 · MSB-only restrictions (`0x80000000`) exclude signed-binary duality
Every `--msb-only` bound used `0x80000000` because MSB never carries out of bit 31. Goldzweig's differences (`0x2230`, `0x1dd0`, `0x2210`) contain **no MSB bit** and rely on non-MSB bit-sign duality (`+` vs. `-` on bits `4, 5, 9, 13`).

### Gap 5 · Bounding `HR = 5` (`2.5r`) leaves the final half-round cancellation open
The `r2col_msb_freeR0_W128` receipts required zero difference at `HR = 5`, while `(m1, m2)` keeps `v[2]` nonzero through `R2_Col` and cancels it for free in `R2_Diag G_6` at `HR = 6`.

---

## 3. Contextualizing Defensive Theorems: The 4-Rung Ladder

Defenders cannot put an honest percentage on *unknown* attacks. What we can give readers is a clear grade showing **how many assumptions a theorem makes about the attacker**, applied candidly to our own archive:

| Rung | What is constrained | Examples in this repository | Honest security meaning |
|---|---|---|---|
| **1. Search-model bound** | One heuristic attack template (XOR `xdp^+`, Markov independence, word subset, MSB-only) | `GUIDE.md` `blake3_arx_sat.py` `W ≤ k` DRAT bounds | **Search-space pruning lemma.** Useful for comparing components; easy for real attackers to sidestep and prone to helping attackers prune dead branches. |
| **2. Structural / adversarial-prefix bound** | Exact component laws or worst-case tail barriers after granting an omnipotent attacker arbitrary state at round `k` and arbitrary `cv` | **D1, D2, D3, D4, D5, D6** (`FRONTIER.md`); `Keccak` `(K,V)` concrete-pair bridges; `Sha2` `L_min = 9` | **Attack-agnostic within its structural scope.** Does not break when round transitions are correlated; still requires a separate bridge to full collision cost. |
| **3. Exact solution-set bound** | True non-existence (`UNSAT`) of pairs `(M1, M2)` in a domain `D` under the actual equations (no Markov proxy) | `g5g7-2r-floor` concrete-pair `hw = 0 UNSAT`; `SHA2` concrete-pair `L = 9/10` top-bit laws | **Unconditional inside `D`.** Any break must leave `D`. |
| **4. Mode / black-box reduction** | Outer hash mode given an ideal inner primitive | (Not on this board; standard indifferentiability) | **Complete against generic/mode attacks**; blind only to internal primitive structure. |

---

## 4. Rules Adopted for Future Defensive Theorems

1. **Mandatory Escape-Hatch Ledger at the top of every theorem.** Equal in prominence to the theorem statement, list every assumption an attacker must break to beat it (difference algebra, independence, block count, word subset, round window, flags).
2. **Known-Attack Calibration Gate.** Before presenting any new defensive bound on `r` rounds of a hash, test it against the strongest known real-IV collisions on `r` or `r - 1` rounds (starting with `@omergoldz`'s 3-round BLAKE3 witness here). If the theorem's hypotheses do not even capture the known collisions one round below, label it Rung 1 explicitly. And when a cryptanalyst next surprises us with a new break, treat that break as a live audit of both the Escape-Hatch Ledger and this gate.
3. **Grant an omnipotent oracle on controllable rounds, and bound the residual in the right algebra.** For ARX hashes, exempting `R0` in XOR `xdp^+` failed. Future tail bounds must (a) allow arbitrary state after the attacker's message-freedom horizon (here at least `R1_Col` and arbitrary `cv` / `flags = 0`), and (b) use **signed-modular / NAF** or exact concrete-pair equations rather than XOR `xdp^+` alone.
4. **Publish falsifiable two-sided brackets and track margin per round.** Never read a Rung-1 reduced-round bound as a certificate. Pair best known real-IV attack (`BLAKE3`: now **3.0 rounds full real-IV** via `@omergoldz`, plus **3.5 rounds `201/256` near-collision** on Block 1) against the defensive barrier, and judge full **7-round BLAKE3** by how fast the *slowest-dying* mechanism closes as rounds increase.

---

## 5. Progress on Defensive Follow-Ups Opened by This Break (December 19, 2026)

1. **4-round `{2, 3, 11, 13}` re-ignition (SOLVED on `x86-workhorse` — sharp full-state vs. folded separation!):** In `R3`, `{2, 3, 11, 13}` re-inject into `R3_Col G_2` (`my=m[3]`), `R3_Col G_3` (`mx=m[13]`), and `R3_Diag G_5` (`mx=m[11], my=m[2]`).
   - **Full 512-bit state re-collision after `R3` is IMPOSSIBLE (`UNSAT`):** `tools/blake3_r4_defensive_audit.py` proves via exact 32-bit concrete-pair SAT (`drat-trim s VERIFIED` in `0.87 s`, **Rung 3** — zero `xdp^+` or Markov proxy) that **no** 3-round full-state collision (`ΔS_R2 = 0`) supported on `{2, 3, 11, 13}` can re-collide all 512 state bits after Round 3.
   - **256-bit folded output re-collision after `R3` IS CONSTRUCTIVELY POSSIBLE (`SAT`):** Decoupling `R3` into Stage 1 (`G_2+G_3+G_4+G_6 -> y[0,2,5,7] = 0`, `10.20 s`) and Stage 2 (`G_5+G_7 -> y[1,3,4,6] = 0`, `0.84 s`, using the disjoint `{m[2], m[11]}` freedom in `G_5`) on 64-core `x86-workhorse` exhibited an **exact concrete 256-bit folded `R3` collision on `{2, 3, 11, 13}`** (kernel-verified in `proofs/Blake3.lean` as `blake3_r3_goldzweig_support_folded256_recollision_witness`, paired with `blake_G_fixed_state_msg_injective` proving `Δm[3] = Δm[13] = 0` is impossible for all bit-widths).
   - **Exact 2-round `R2(Goldzweig ΔS_R1 = {0, 10} -> ΔS_R2 = 0) + R3(Folded)` IS CONSTRUCTIVELY SOLVABLE (`56.91 s`, Lean-4 verified!):** Monolithic 9-`G` SAT stalled at `150 s` across 30 workers, and naive forward decoupling (which wrongly fixed `m[2], m[11]` before `R3_Diag G_5` and constrained `{0,2}` instead of Goldzweig's actual `{0,10}` entry state) stalled at Stage B. Inspecting Goldzweig's real trace (`R1 end dS = {0, 10}`) and flipping to **reverse 3-stage algebraic decoupling** (`tools/blake3_r2r3_decoupled_solver.py`: Stage 1 `R2_G2+R2_G6+R3_G2,G3,G5,G7` `34.97 s` -> Stage 2 `R3_G4+G_6` `21.91 s` -> Stage 3 `m[7,9,10,12]` `{0,10}` polisher `0.03 s`) produced a **verified exact 2-round collision** (`proofs/Blake3.lean: blake3_r2_goldzweig_0_10_plus_r3_folded256_witness`) entering `R2` on exact `{0, 10}`, colliding all 512 bits at `R2`, and re-colliding all 256 folded bits at `R3` on `{2, 3, 11, 13}`! Because this witness consumes all 16 message words `m[0..15]`, the **true 4-round defensive barrier** on `{2, 3, 11, 13}` lies in full 4-round `R0 + R1` <-> `R2 + R3` joint coupling (not `R2 + R3` alone!). On `R2 + R3` (`HR = 4`, folded), `drat-trim` also certifies `xdp^+` floors: `all-16 free dS_R1: W <= 4 UNSAT` (`3.12 s`); `{2,3,11,13} free dS_R1: exact min W = 6`; `all-16 dS_R1 = 0: W <= 8 UNSAT` (`11.54 s`); and `{2,3,11,13} dS_R1 = 0: W <= 24 UNSAT` (`27.54 s`).
2. **Multi-block `Spec` extension + Lean 4 Calibration Gate (Done):** `proofs/Spec.lean` now includes official multi-block single-chunk `blakeChunkBytes` (verified against `b3sum` on 129 B) and checks Goldzweig's exact 129-byte 3-round collision directly inside Lean 4 (`blakeChunkBytes 3 m1 == blakeChunkBytes 3 m2`, non-colliding at 4 rounds) on every `./verify_all.sh --board` build.
3. **D7 `m ≠ 0` modular-cancellation laws + SLINCS vNext `Parity-Locked TriFold` (Done):** `proofs/Blake3.lean` now proves `blake_G_nonzero_mx_annihilation_iff` and `blake_G_nonzero_my_annihilation_iff` (universal all-width bidirectional iff laws closing the `m ≠ 0` gap that `R2_Diag G_6` walked through), `blake3_fold_preimage_unique` (`2^256`/`2^384` fold fiber across all rounds), and three theorems for SLINCS vNext's `Parity-Locked TriFold` (`⊕_i rotl_bytes(c_i, 4·i)`), paired with a `drat-trim s VERIFIED` Rung-1 certificate `W_R0 ≤ 7 UNSAT` (`exact min W_R0 = 8` vs. `1` on old `QuadFold`).

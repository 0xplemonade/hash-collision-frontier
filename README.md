# `hash-collision-frontier`

A self-contained, reproducible cryptanalysis workbench for testing **reduced-round symmetric hash functions** — **`BLAKE3`**, **`SHA-256` / `SHA-512`**, and **`SHA-3` / `Keccak`** (plus `BLAKE2` and signature-wrapper audits for **FIPS 205 `SLH-DSA`** vs. **`SLINCS`**).

Every result in this repository separates three tiers of evidence and never blurs them:
1. **Machine-checked algebraic proofs (Lean 4.34.1, zero external packages):** exact structural laws that hold across all inputs, bit-widths, and difference algebras (`proofs/`).
2. **Independently checked SAT/UNSAT proofs (`drat-trim`):** 222 reproducible certificates (`datasets/drat_receipts.tsv`), each paired with a causal `SAT` control and an explicit scope ledger (`tools/`).
3. **Live empirical benchmarks & calibration controls (C/C++/Python):** fast statistical, cube, and differential-linear tests that verify every detector catches real reduced-round leaks before reporting a higher round quiet.

---

## 30-Second Quickstart (Zero Prior History Needed)

```bash
# 1. Verify the core Lean 4.34.1 defensive cover (no SAT solver needed):
./verify_all.sh --board

# 2. Run all 13 standalone Python tool self-tests (KATs, truth tables, verified witnesses):
./verify_all.sh

# 3. Optional: replay live drat-trim UNSAT proofs (requires kissat/cadical + drat-trim):
python3 tools/blake3_r4_weakness_auditor.py --all --drat-dir /tmp/drat
```

---

## Where to Start

| If you want to... | Read this |
|---|---|
| **Pre-freeze Red-Team of `SLINCS vNext` (Option 1B)** across `BLAKE3`, `SHA-512/256`, & `SHA-3`/`TurboSHAKE128`/`MiniSHAKE128` (`N ∈ {128, 144, 160}`) | **[`SLINCS_VNEXT_REDTEAM_REPORT.md`](SLINCS_VNEXT_REDTEAM_REPORT.md)** & [`tools/slincs_vnext_ref_audit.py`](tools/slincs_vnext_ref_audit.py) |
| **Learn the Unified Theory (3 mechanisms → 30+ results across `BLAKE2/3`, `SHA-256/512`, & `SHA-3`/`TurboSHAKE128`/`MiniSHAKE128`)** | **[`UNIFIED_THEORY.md`](UNIFIED_THEORY.md)** · **[8-page PDF](https://devonjonte.github.io/blincs-paper/UNIFIED_CRYPTANALYSIS_THEORY.pdf)** · [`proofs/UnifiedCryptanalysisTheory.lean`](proofs/UnifiedCryptanalysisTheory.lean) |
| **Compare the Big Three (`BLAKE3` vs `SHA-256` vs `SHA-3`)** (objective safety, mode proofs, multi-block scaling, RAPL energy, & 7-machine speed tradeoffs) | **[`BIG_THREE_SAFETY_REPORT.md`](BIG_THREE_SAFETY_REPORT.md)** · **[8-page PDF](https://devonjonte.github.io/blincs-paper/THE_BIG_THREE_SAFETY_AND_SPEED.pdf)** · [`proofs/BigThreeSafety.lean`](proofs/BigThreeSafety.lean) |
| **Audit `BLAKE3` at 4 rounds** (broader collisions + 6 weakness families, unified all-width ARX theorems, 2.5r/4r coupling budget) | **[`BLAKE3_R4_WEAKNESS_AUDIT.md`](BLAKE3_R4_WEAKNESS_AUDIT.md)** & [`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean) |
| **See how our 4-Rung Ladder works** (candid postmortem of Omer Goldzweig's Dec 2026 3-round BLAKE3 break & anti-overclaiming rules) | **[`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md)** |
| **Run a SAT certifier, witness verifier, or OpenMP sweeper** | **[`tools/README.md`](tools/README.md)** (1-table Tool Chooser + recipes) |
| **Inspect the Lean 4 defensive cover & Pareto board** | **[`FRONTIER.md`](FRONTIER.md)** & [`proofs/Frontier.lean`](proofs/Frontier.lean) |
| **Read the full multi-family collision scorecard** (`BLAKE3-r4`, `SHA256-r39/40`, `SHA3-256-r6`) | **[`GUIDE.md`](GUIDE.md)** |

---

## Proof Modules (`proofs/` — Lean 4.34.1, zero `sorry`, zero `native_decide`)

| Module | Unifying Scope |
|---|---|
| [`UnifiedCryptanalysisTheory.lean`](proofs/UnifiedCryptanalysisTheory.lean) | **10 grand-unification master theorems** teaching 30+ discoveries from 3 concepts (Two-Group Mismatch, Coupling Graph, Output Fiber/Width): all-width MSB-Cliff law, all-$n$ $2\times 2$ quasidifferential automaton (Wallén + Lipmaa–Moriai), bijection involution zero-sum & $4/3$, $16/9$ geometric hulls, Midpoint-PNB $2^{k-1}\times$ optimality, $\chi_5$ unbiased-partner & $\deg(\Delta A_r) = 2^{r-2}-2$, `MiniSHAKE128` 7-clique Pigeonhole seal (`α ≤ 7` over $2^{58}$ subsets), `SHA-256` Pre-Key Smuggler & Keyed-IV, 4-step `W`-free peel, Diagonal-Fold Coupling Barrier, $\sigma_0$ fixed points, & **all-width Prime-31 `SLINCS vNext` Option-1B `Pack_2` kernel & zero-cancellation fold laws** |
| [`BigThreeSafety.lean`](proofs/BigThreeSafety.lean) | **8 unifying mode & comparison theorems** for `BLAKE3`, `SHA-256`, and `SHA-3`: Merkle–Damgård length-extension & Kelsey–Schneier cycle expanders, `HMAC` fix + outer-pass cost, BLAKE3 flag/counter separation, Merkle/Bao depth & subtree independence, unified hidden-state & XOF fibers (`0 b` / `256 b` / `512 b`), `git-bolt` dual-hash combiners, universal `adp^xor ≤ 1/2`, and exact integer-ratio margin orderings |
| [`Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean) | **6 unifying master theorems** covering `BLAKE3`, `BLAKE2s`, `BLAKE2b`, and `ChaCha` across all bit-widths `w` & rotation tuples: quarter-round rigidity, all-16-word single-round message injectivity (`arx_round_msg_injective`), 4-diagonal fold-partner injectivity, 32 B fold vs. 64 B XOF hidden-state separation, and `BLAKE3-r4` diffusion/rotational/order-8-slide/truncated-coupling defenses |
| [`SlhDsaAttacks.lean`](proofs/SlhDsaAttacks.lean) | **16 theorems across 11 symmetric families** comparing FIPS 205 `SLH-DSA` vs. `SLINCS vNext` wrappers (`SHA-3` 512-bit `ker(θ)` `PRF_msg`, 26-bit `χ_0`-independent hedged `ADRS`, and SLINCS 15-clique Pigeonhole proof `α ≤ 15 < 17` over all $2^{58}$ subsets; plus `Ascon`, `ChaCha20`, `BLAKE3`, `AES`, `SHA-256`, `SHA-1`, `MD5`, `MD4`, `MD2`) |
| [`Spec.lean`](proofs/Spec.lean) & [`Frontier.lean`](proofs/Frontier.lean) | Shared primitive specs (incl. multi-block `blakeChunkBytes` + Lean 4 Calibration Gate verifying Goldzweig's 129 B 3-round collision) and the D1–D6 defensive cover |
| [`Blake3.lean`](proofs/Blake3.lean) | Concrete `BLAKE3` / `BLAKE2` witnesses (incl. 56.9 s 2-round `R2+R3` folded witness), D7 nonzero-message `G` laws, and `SLINCS vNext` `Parity-Locked TriFold` theorems |
| [`Sha2ScheduleAndRecords.lean`](proofs/Sha2ScheduleAndRecords.lean) & [`Sha2DoubleClaw.lean`](proofs/Sha2DoubleClaw.lean) | All-width `SHA-256` / `SHA-512` schedule rigidity (`L_min = 9`, `q = 14`), `r39 → r40` `GF(2)` phase transition, `K_31-NAF5` tail theorems, and `24`-step / `21`-step full-collision witnesses |
| [`Keccak.lean`](proofs/Keccak.lean) & [`Chi5DerivativeLinearization.lean`](proofs/Chi5DerivativeLinearization.lean) | All-width `Keccak` `(K, V)` affine-hull soundness, `χ_5` derivative linearization, 2r/3r `W = ∞` collision barriers, and reduced-round `SHA3-256` / `TurboSHAKE128` witnesses |
| **Community Proof Modules** (`@0xplemonade`, PRs `#3`–`#10`, 12 Lean 4.34.1 files + `R = 39` extensions) | **BLAKE:** [`Blake3R2MsbEraserAndFactP.lean`](proofs/Blake3R2MsbEraserAndFactP.lean) (all-width prob-1 full-round R2 MSB eraser!), [`Blake3FoldAndParityObstructions.lean`](proofs/Blake3FoldAndParityObstructions.lean), [`Blake3ArxC3Algebra.lean`](proofs/Blake3ArxC3Algebra.lean). **SHA-2:** [`Sha256R40QuotientAndObstructions.lean`](proofs/Sha256R40QuotientAndObstructions.lean), [`Sha256QuotientAndGaugeBijection.lean`](proofs/Sha256QuotientAndGaugeBijection.lean), [`Sha256ExpansionBijectionAndExtensionBarriers.lean`](proofs/Sha256ExpansionBijectionAndExtensionBarriers.lean), [`Sha2WeirdTransformationsAndClaws.lean`](proofs/Sha2WeirdTransformationsAndClaws.lean), [`Sha256RotationEquivarianceAndBidirectionalInvariants.lean`](proofs/Sha256RotationEquivarianceAndBidirectionalInvariants.lean), [`Sha256KShiftSameCVBarriers.lean`](proofs/Sha256KShiftSameCVBarriers.lean), [`Sha256NoetherMod15.lean`](proofs/Sha256NoetherMod15.lean), [`Sha256R39Q2bAlgebra.lean`](proofs/Sha256R39Q2bAlgebra.lean), [`Sha256R39SuperconductorBit13AndD11.lean`](proofs/Sha256R39SuperconductorBit13AndD11.lean) (`b=31` 9-word closure, `\|S17*\|` GF(2) rank caps, Lamb's `\|S12\|` Superconductor & `ctz ≥ 6`, CyberAxe's `D11 ↔ dA7`, universal `c31` recovery, safe 4-bitplane `sign_only`, `xA10 ∈ {1<<13, 1<<22}` super-mothers, & `syz = 0`), [`Sha256R39M9AdjointAndE8HyperAlgebra.lean`](proofs/Sha256R39M9AdjointAndE8HyperAlgebra.lean) (3-term `W12L` carry invariant, `{12,14,21}` zero-carry necessity, `BITS9` RREF & Galois-adjoint `b9RevStep`, zero-FN soundness, `190324` witness, & `E8-HYPER` `3/4` `4-HI19` concentration + `0x6e1 ↔ 0x7e1` involution), [`Gc2BitSound.lean`](proofs/Gc2BitSound.lean). |

---

## Companion Papers & Live Portal

- **Unified Theory Monograph (PDF):** [*A Unified Theory of Symmetric Hash Cryptanalysis*](https://devonjonte.github.io/blincs-paper/UNIFIED_CRYPTANALYSIS_THEORY.pdf) (8 pp., 10 Lean 4 Master Theorems, 222 `drat-trim` receipts, pre-freeze `SLINCS vNext` red-team)
- **Science Paper (PDF):** [*When the Weaker Assumption Breaks First*](https://devonjonte.github.io/blincs-paper/WHEN_WEAKER_BREAKS_FIRST.pdf) (`SLH-DSA` vs. `SLINCS vNext`, SHA-3 deep dive, 11-family survey)
- **Interactive 13-Family Frontier:** [`slincs-sufficiency.html`](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html)
- **White-Box & Symmetric Frontier PDFs:** [`BLINCS_WHITEBOX.pdf`](https://devonjonte.github.io/blincs-paper/BLINCS_WHITEBOX.pdf) · [`SYMMETRIC_FRONTIER_CRYPTO.pdf`](https://devonjonte.github.io/blincs-paper/SYMMETRIC_FRONTIER_CRYPTO.pdf)

## Requirements
- **Proofs:** Lean `4.34.1` (zero external packages / zero `mathlib`).
- **Tools:** Python `3.10+` (stdlib only); `kissat` or `cadical` + `drat-trim` for SAT/UNSAT certification; `cc`/`g++` with OpenMP for C/C++ sweepers.

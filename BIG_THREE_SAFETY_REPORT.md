# Objective Evidence on the Relative Safety and Speed of the Big Three: `BLAKE3`, `SHA-256`, and `SHA-3`

*December 19, 2026 · Reproducible, machine-checked comparative study across real-world deployments (`b3sum`/`sha256sum` file hashing, Git/`git-bolt`, content-addressable storage, keyed MAC/KDF/XOF, FIPS 205 `SLH-DSA`, and `SLINCS vNext`).*

**Reproducible evidence backing every claim below:**
- **Lean 4.34.1 proofs (zero `sorry`, zero `native_decide`):** [`proofs/BigThreeSafety.lean`](proofs/BigThreeSafety.lean) (4 unifying master theorems), [`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean) (6 unifying all-width ARX theorems), [`proofs/SlhDsaAttacks.lean`](proofs/SlhDsaAttacks.lean) (16 theorems across 11 families), and [`proofs/Spec.lean`](proofs/Spec.lean) (multi-block Calibration Gate).
- **Independently checked `drat-trim` SAT certificates (`datasets/drat_receipts.tsv`):** [`tools/blake3_multiblock_chaining_auditor.py`](tools/blake3_multiblock_chaining_auditor.py) (algebra-agnostic `3r..10r` round scaling + 2-block differential chaining + Merkle parent-node bottlenecks) & [`tools/blake3_signed_naf_auditor.py`](tools/blake3_signed_naf_auditor.py) (exact 8-state `adp^xor` + `adp^rotr` signed-modular calibration on Goldzweig's `0x1dd0` 3-round collision).
- **64-core empirical decay audit (with unmodified KAT self-checks):** [`tools/big_three_decay_audit.cpp`](tools/big_three_decay_audit.cpp).
- **Published 7-machine performance records:** `servil-software-factory/bench-hashes` (`0.20.0`/`0.24.0`, commit `c090bf4f`) and `bench-sigs` (`2026-12-10-blincs-0x67`).

---

## 1. Executive Verdict: No Single Winner — Match the Hash to the Workload

Every one of the Big Three has a **provable strength** and an **objective cost or structural hazard**:

| Dimension | `BLAKE3` (7 rounds) | `SHA-256` (64 steps) | `SHA-3` / `SHA3-256` (24 rounds) |
|---|---|---|---|
| **Raw CR unbroken margin** *(2026)* | **4 / 7 (`57.1%`)** *(3r broken by Goldzweig, Dec 2026)* | **25 / 64 (`39.1%`)** *(39s `<2^128`, 31s prac.)* | **18 / 24 (`75.0%`)** *(6r `<2^128`, 5r prac.)* |
| **FIPS 205 `SLH-DSA-128s` unbroken** | **5 / 7 (`71.4%`)** *(2r live `2^32`)* | **43 / 64 (`67.2%`)** *(21s; 11s pre-key PRF)* | **17 / 24 (`70.8%`)** *(7r det. **inverts CR!**; 5r hedged live `2^17`)* |
| **`SLINCS vNext` unbroken margin** | **6 / 7 (`85.7%`)** *(safe from 2/7)* | **43 / 64 (`67.2%`)** *(safe from 22/64)* | **20 / 24 (`83.3%`)** *(safe from 5/24)* |
| **Length-extension immunity** *(Lean 4 Rung 4)* | **Immune** (`ROOT` flag disjoint) | **Vulnerable** (`O(1)` Merkle–Damgård) | **Immune** (512-bit hidden capacity) |
| **Long-file 2nd-preimage (Kelsey–Schneier)** | **Immune** (`64`-bit `chunk_counter`) | **Degrades `2^{256-k}`** on `2^k` blocks | **Immune** (`2^{256}`, 512-bit capacity) |
| **Generic Joux multi-collision resistance** | `t · 2^{128}` *(256-bit CV)* | `t · 2^{128}` *(256-bit CV)* | **`2^{256}`** *(512-bit capacity — objective SHA-3 win!)* |
| **Hidden state on 32 B / 64 B XOF** *(Lean 4)* | **`256 b` (32 B)** / **`0 b` (64 B XOF!)** | `0 b` (Davies–Meyer) | **`512 b` across ALL squeeze lengths!** |
| **Native Merkle tree / verified streaming** | **Built-in** (Bao, SIMD, multi-core) | Sequential only | Sequential only |
| **128 MiB file speed (Apple M6 / EPYC 9255)** | **21.5 / 30.0 GB/s** *(mt)* · 6.3 / 8.6 *(st)* | 3.47 / 2.01 GB/s *(hw)* · 0.38 *(no SHA-NI)* | **1.08 / 0.55 GB/s** *(20×–54× slower!)* |
| **Batched 64 B / Merkle speed (M6 / EPYC)** | **2.9 / 2.4 ns/msg** *(mt)* · 10.5 / 5.0 *(st)* | 29.2 / 70.5 ns/msg *(10×–29× slower)* | **117.4 / 270.6 ns/msg** *(40×–113× slower!)* |
| **Cryptanalysis maturity (years)** | 6 yrs (`BLAKE3`) / 14 yrs (`BLAKE2`) | **25 yrs** (hard wall at 40s) | **18 yrs** (hard wall at 7r CR) |

> **Shocking reality check on Git & `SHA1DC`:** Across all seven published `bench-hashes` machines, Git's current **`SHA1DC` (`653–891 MB/s` on 128 MiB; `170–216 ns/msg` batched) is SLOWER than ALL THREE modern hashes — `24×–46×` slower than `BLAKE3`!** Git remains on `SHA1DC` purely from migration inertia, not speed.

---

## 2. Mode-Level & Generic Safety Proofs (`proofs/BigThreeSafety.lean`, Rung 4)

Even assuming an ideal compression function or permutation, mode geometry creates real, provable differences:
1. **`SHA-256` pays permanent Merkle–Damgård mode taxes** (`sha256_merkle_damgard_length_extension_and_cycle_expander`, **zero axioms**): knowing `H(M)` computes `H(pad(M) || M')` in `O(1)` (breaking naive `SHA256(K || M)`), and any fixed-point cycle yields arbitrary-length colliding prefixes (`2^{256-k}` second preimages on `2^k`-block files).
2. **`BLAKE3` fixes length extension, domain separation, and long-file second preimages natively** (`blake3_mode_domain_separation_and_counter_binding`): official flags (`v[15]`) make `ROOT` disjoint from all chaining CVs and make Hash, `KEYED_HASH`, `DERIVE_KEY_CONTEXT`, and `DERIVE_KEY_MATERIAL` pairwise disjoint on step 1 of `R0_Col`, while the 64-bit `chunk_counter` (`v[12..13]`) breaks unindexed fixed-point expanders.
3. **`SHA-3` holds two provable Rung-4 advantages over both `BLAKE3` and `SHA-256`** (`big_three_hidden_state_and_xof_fibers`): its 512-bit hidden capacity blocks Joux `2^{128}` multi-collisions (pushing generic multi-collision cost to `2^{256}`) AND remains `512` bits wide across arbitrary XOF squeezes—whereas **64-byte unfolded BLAKE3 XOF exposes `0` hidden bits** (confirmed live: `331.6σ` unfolded XOF leak vs. `13.05σ` folded at 2 rounds!).

---

## 3. Head-to-Head Reduced-Round Cryptanalysis & New `BLAKE3` Scaling Evidence

### A. Apples-to-Apples Diffusion & Algebraic-Degree Decay (`tools/big_three_decay_audit.cpp`, 64 cores)
Running the exact same KAT-verified test battery (`N = 2^{21}` DL/SAC pairs + 16-D cubes) across all three primitives reveals why they fail differently:
- **`BLAKE3` (`7r`):** Carry-driven ARX nonlinearity shatters 16-D cubes by **`2/7` (`28.6%`, `minHW = 117/256`)** and eliminates DL bias by **`3/7` (`42.9%`, `2.71σ`)**.
- **`SHA-256` (`64s`):** Late `W[15]` entry leaves deterministic `1448σ` DL through **`20/64` (`31.2%`)** and 16-D cube zeros through **`16/64` (`25.0%`)**, clearing to noise at **`24/64` (`37.5%`, `3.15σ`)**.
- **`SHA3-256` (`24r`):** Eliminates DL bias earliest at **`4/24` (`16.7%`, `2.59σ`)**, **yet** degree-2 `χ` keeps 16-D `ker(θ)` cubes **exact `0/256` (`4/4` keys)** at `4/24` — and powers keyed `PRF`/`PRF_msg` cube breaks all the way through **`7/24` (`29.2%`)** in FIPS 205 `SLH-DSA-SHAKE-128s`!

### B. Exact `BLAKE3` Signed-Modular Calibration & Multi-Block Scaling (Closing `hash-collision-frontier #11` Items #1 & #2!)
1. **Exact signed-modular (`adp^xor + adp^rotr`) calibration (`tools/blake3_signed_naf_auditor.py`, verified `4096/4096`):** Quantifies exactly why Goldzweig's `0x1dd0` 3-round collision bypassed XOR `xdp^+`: on `R2_Diag`, signed-modular cost is **`0.00` bits** (exact prob `1.0`) vs. `12.0` bits XOR; on `R2_Col`, **`13.54` bits** vs. `39.0` bits XOR; on **`R1_Diag + R2` combined, `52.21` bits vs. `114.00` bits XOR**!
2. **Exact algebra-agnostic round-scaling & 2-block chaining (`tools/blake3_multiblock_chaining_auditor.py`, 100%-tight on Goldzweig `11/24 == 11/24`, `drat-trim` verified):**
   - **Single-block scaling:** Every added round of BLAKE3 costs **`+3` minimum active quarter-rounds** under *any* difference algebra: `3r: 6G → 3.5r: 8G → 4r: 10G → 5r: 13G → 6r: 16G → 7r: 19G → 8r: 22G → 10r: 27G` (stock `7r` requires **>3×** the active quarter-rounds of `3r`!).
   - **2-block differential chaining (`M0 ≠ M0'`, `M1 ≠ M1'`) & Merkle parent-node bottlenecks:** Even measuring the optimal sequential bottleneck `min max(G_Block0, G_Block1)`, 2-block differential chaining saves **at most `1` active `G`-call** (`9G` vs `10G` at `4r`, `13G` vs `13G` at `5r`, `16G` vs `16G` at `6r`, `18G` vs `19G` at `7r`), while 1-child Merkle parent chaining is **strictly harder (`+2G` to `+3G` per block: `12G` at `4r`, `22G` at `7r`)** because `cv_L` enters `R0_Col` immediately!

---

## 4. Safety-Per-Nanosecond Analysis & Concrete Recommendations

Why does performance directly affect real-world security? Because **a 20×–54× slowdown drives users to turn hashing off or stay on legacy hashes** (the exact lesson of decades on MD5/SHA-1). Using our 7-machine published `bench-hashes` and `bench-sigs` data:

1. **File hashing (`b3sum`/`sha256sum`), Backups, CAS, and Git / `git-bolt`:**
   - **Recommendation:** **32-byte `BLAKE3`** as the primary workhorse (and **dual-hash `BLAKE3 + SHA-256`** where archival hedge matters, exactly as `git-bolt` already commits!).
   - **Why:** `BLAKE3` delivers **`6×–15×` faster** 128 MiB throughput than hardware-accelerated `SHA-256` (`16×–30×` faster without SHA-NI!) and **`20×–54×` faster** than `SHA3-256`, while providing a *larger* raw CR margin (`57.1%` vs. `39.1%`), native Merkle verification, and immunity to length extension and Kelsey–Schneier second preimages.
2. **`SLINCS` Stateless Signatures (`BLINCS` vs. `SLINCS-SHA3` vs. `SLINCS-SHA256`):**
   - **Recommendation:** **`BLINCS` (`SLINCS vNext[BLAKE3]`, single-block 32 B folded, `P6(b)` Option B)** as the default, with **`SLINCS vNext[SHA3-256]`** (`Process` + duplicated 58-bit row-0 tweak) as the conservative diversity hedge.
   - **Why:** Inside `SLINCS vNext`, `BLAKE3` has the **highest safety margin of all three (`85.7%`, safe from `2/7`, 5+ unbroken rounds!)**, zero multi-block `Δcv` surface, zero 64 B XOF exposure, and **`10×–113×` faster batched/Merkle hashing** (producing `BLINCS` signatures `53×–144×` faster to sign and `14×–22×` faster to verify than `SLH-DSA-SHA2-128s` — faster to verify than `Ed25519` and `ML-DSA-44`!). Switching the default from `BLAKE3` to `SHA-3` in `SLINCS` would pay an `11×–54×` speed penalty for **negative** wrapper-margin gain (`83.3%` vs. `85.7%`), whereas keeping `SLINCS-SHA3` as an explicit diversity hedge buys real algorithm-family insurance.
3. **Key Derivation, Master-Key Generation, & Arbitrary-Length XOF (`> 32 B` output):**
   - **Recommendation:** **`SHA3-256` / `SHAKE256`** (or `BLAKE3` strictly via `derive_key` / 32-byte folded blocks, never raw 64 B unfolded XOF as a hardened wrapper). Here latency is invisible to humans, and `SHA-3`'s 512-bit hidden capacity is a provable Rung-4 win at zero practical UX cost.
4. **What about "BLAKE3 with more rounds" (`10r` / `14r` vs. `50r`)?**
   - **Never ship a 50-round BLAKE3:** linear round scaling puts `BLAKE3-50r` at `~75 ns/msg` batched and `~880 MB/s` on Apple M6 — right beside hardware `SHA3-256` (`117 ns/msg`, `1,077 MB/s`), sacrificing ecosystem compatibility without beating `SHA-3`'s 512-bit capacity!
   - **Reserve `10r–14r` only as an emergency future profile** (e.g., if a genuine 4.5r–5r real-IV collision ever appears): `BLAKE3-14r` (2× rounds) would exceed `SHA-3`'s `75%` CR margin (`78.6%`) while remaining `3×–7×` faster than `SHA-256` and `6×–27×` faster than `SHA3-256` on batched/Merkle workloads. Today, with stock 7-round `BLAKE3` holding `57.1%` CR margin and `85.7%` `SLINCS vNext` margin, **stock 7-round `BLAKE3` + `P6(b)` + active 4r cryptanalysis** is the clear Pareto-optimal engineering choice.

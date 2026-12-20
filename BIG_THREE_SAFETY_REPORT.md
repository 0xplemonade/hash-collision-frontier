# Objective Evidence on the Relative Safety and Speed of the Big Three: `BLAKE3`, `SHA-256`, and `SHA-3`

*December 19, 2026 · Reproducible, machine-checked comparative study across real-world deployments (`b3sum`/`sha256sum` file hashing, Git/`git-bolt`, content-addressable storage, keyed MAC/KDF/XOF, FIPS 205 `SLH-DSA`, and `SLINCS vNext`). Companion 8-page publication PDF with embedded Pareto, decay, and scaling figures: [`THE_BIG_THREE_SAFETY_AND_SPEED.pdf`](https://devonjonte.github.io/blincs-paper/THE_BIG_THREE_SAFETY_AND_SPEED.pdf).*

**Reproducible evidence backing every claim below:**
- **Lean 4.34.1 proofs (zero `sorry`, zero `native_decide`):** [`proofs/BigThreeSafety.lean`](proofs/BigThreeSafety.lean) (**8 unifying master theorems**, 5 zero-axiom, covering `SHA-256` MD length extension + `HMAC` fix + outer-pass cost, `BLAKE3` flags/counters + Merkle/Bao logarithmic depth & subtree independence, all hidden-state/XOF fibers, `git-bolt` dual-hash combiners, and universal `adp^xor ≤ 1/2`), [`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean) (6 unifying all-width ARX theorems), [`proofs/SlhDsaAttacks.lean`](proofs/SlhDsaAttacks.lean) (16 theorems across 11 families), and [`proofs/Spec.lean`](proofs/Spec.lean) (multi-block Calibration Gate).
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
| **Cryptanalysis maturity (years)** | 6 yrs (`BLAKE3`; ePrint 2023/299 7r keyed-perm boomerang) / 14 yrs (`BLAKE2`) | **25 yrs** (40s ordinary wall; **41–42s SFS broken**, Dec 2026) | **18 yrs** (5r practical; 6r quantum `<2^{128}` / classical exploratory) |

> **Shocking reality check on Git, `SHA1DC`, and legacy CLI hashes:** Across all seven published `bench-hashes` machines, Git's **`SHA1DC` (`653–891 MB/s` on 128 MiB; `170–216 ns/msg` batched) is SLOWER than ALL THREE modern hashes — `24×–46×` slower than `BLAKE3`!** Even in real CLI 1 GiB warm file hashing (`b3sum.samples.tsv`), **`b3sum` reaches `152.6 GB/s` on EPYC 9255 (`41.8 GB/s` on Ryzen 7 9700X, `23.7 GB/s` on Apple M6, `13.4 GB/s` on no-SHA-NI Xeon E3-1241v3)** — beating `sha256sum` by **`9.2×–77.0×`**, `sha1sum` by **`9.4×–73.5×`**, and `md5sum` by **`26.5×–212.0×`**!

### Measured Hardware RAPL Energy (`bench-hashes` `energy nJ`) & End-to-End Signature Speed (`bench-sigs`)

Performance is also **battery life, heat, and datacenter electricity** (measured directly via hardware RAPL `energy nJ` counters on four published hosts):

| Host & Workload | `BLAKE3` (`mt` / `st`) | `SHA-256` (`sha2` / `ring`) | `SHA3-256` | `SHA1DC` (Git) | `SHA-3 / BLAKE3-mt` |
|---|---|---|---|---|---|
| **Ryzen 7 9700X** · 1 MiB file (`J/GB`) | **1.43** / 5.87 | 22.33 / 21.20 | 82.96 | 74.48 | **`58.0×` energy** |
| **Ryzen 7 9700X** · Batched 1024 (`nJ/msg`) | **122.2** / 386.4 | 3,399 / 3,616 | 12,062 | 10,114 | **`98.7×` energy** |
| **Intel i7-12700K** · Merkle 1M×32B (`J/GB`) | **22.08** / 41.02 | 155.1 / 194.9 | 706.9 | 335.2 | **`32.0×` energy** |
| **Intel i7-12700K** · Batched 1024 (`nJ/msg`) | **340.9** / 617.6 | 2,338 / 3,053 | 12,919 | 8,696 | **`37.9×` energy** |
| **Xeon E3-1241v3** *(no SHA-NI)* · 1 MiB (`J/GB`) | **4.39** / 5.28 | 66.33 / 33.19 | 58.44 | 49.30 | **`13.3×` energy** |
| **Xeon E3-1241v3** *(no SHA-NI)* · Batched (`nJ/msg`) | **296.4** / 350.5 | 6,959 / 4,778 | 7,540 | 7,361 | **`25.4×` energy** |

### Exact `OneMessage` Size-Crossover Points (Honesty Check on Short Blobs & `ManyMessages`)

Real Git blobs average `2–8 KiB`, not `128 MiB`. Published `bench-hashes` (`0.24.0`) records reveal the exact crossover where dedicated `SHA-256` silicon wins vs. where `BLAKE3` pulls ahead:
- **Apple M6 & M4 (Armv8 SHA2+SHA3 silicon):** Hardware `SHA-256` wins single-message `OneMessage` from **`64 B` through `8 KiB`** (Apple M6 `4 KiB`: `2,313` vs. `1,585 MB/s`; `8 KiB`: `2,712` vs. `2,126 MB/s`), and **`BLAKE3-1T` crosses over permanently at `16 KiB` (`3,591` vs. `3,060 MB/s`)**!
- **AMD EPYC 9255 & Intel i7-12700K (x86 SHA-NI):** Hardware `SHA-256` wins ONLY at **`1–2 KiB`**; **`BLAKE3` already wins at `64 B` (`211` vs. `145 MB/s` on EPYC) and crosses over permanently at `4 KiB` (`1,721` vs. `1,476 MB/s`)**!
- **Intel Xeon E3-1241v3 (no SHA-NI):** **`BLAKE3` wins every single size from `64 B` (`44` vs. `20 MB/s`) to `128 MiB` (`6,139` vs. `208 MB/s`)** — and software `SHA3-256` (`268 MB/s`) actually beats software `SHA-256` (`208 MB/s`).
- **Repository-scale `ManyMessages` (`65,536` independent small blobs):** `BLAKE3` wins EVERY host decisively: **Apple M6** `279` (`110` 1T) vs. `SHA-256` `35` (`8.0×`) vs. `SHA3-256` `9` (`31×`); **EPYC 9255** `409` (`169` 1T) vs. `SHA-256` `14` (`29×`) vs. `SHA3-256` `4 M/s` (`102×`)!

And in end-to-end stateless post-quantum signatures (`bench-sigs`, `2026-12-10-blincs-0x67`, 64 B messages):
- **Apple M6:** `BLINCS` signs in **`1.72 ms`** and verifies in **`11.72 µs`** (faster to verify than `Ed25519` `16.51 µs`, `ML-DSA-44` `12.69 µs`, and `ECDSA-P256` `24.27 µs`!) vs. `SLH-DSA-SHA2-128s` (`246.35 ms` sign = **`143.2×` slower**, `246.81 µs` verify = **`21.1×` slower**).
- **AMD Ryzen 7 9700X:** `BLINCS` signs in **`626.8 µs`** and verifies in **`5.49 µs`** (`4.4×` faster verify than `Ed25519` `24.16 µs`, `2.1×` faster than `ML-DSA-44` `11.45 µs`!) vs. `SLH-DSA-SHA2-128s` (`77.13 ms` = **`123.1×` slower**, `118.45 µs` = **`21.6×` slower**).
- **AMD EPYC 9255:** `BLINCS` signs in **`786.8 µs`** and verifies in **`6.87 µs`** vs. `SLH-DSA-SHA2-128s` (`97.55 ms` = **`124.0×` slower**, `150.48 µs` = **`21.9×` slower**).

---

## 2. Mode-Level & Generic Safety Proofs (`proofs/BigThreeSafety.lean`, Rung 4)

Even assuming an ideal compression function or permutation, mode geometry creates real, provable differences (all 6 master theorems kernel-checked in Lean 4.34.1):
1. **`SHA-256` pays permanent Merkle–Damgård mode taxes** (`sha256_merkle_damgard_length_extension_and_cycle_expander`, **zero axioms**): knowing `H(M)` computes `H(pad(M) || M')` in `O(1)` (breaking naive `SHA256(K || M)`), and any fixed-point cycle yields arbitrary-length colliding prefixes (`2^{256-k}` second preimages on `2^k`-block files).
2. **`BLAKE3` fixes length extension, domain separation, and long-file second preimages natively** (`blake3_mode_domain_separation_and_counter_binding`): official flags (`v[15]`) make `ROOT` disjoint from all chaining CVs and make Hash, `KEYED_HASH`, `DERIVE_KEY_CONTEXT`, and `DERIVE_KEY_MATERIAL` pairwise disjoint on step 1 of `R0_Col`, while the 64-bit `chunk_counter` (`v[12..13]`) breaks unindexed fixed-point expanders.
3. **`SHA-3` holds two provable Rung-4 advantages over both `BLAKE3` and `SHA-256`** (`big_three_hidden_state_and_xof_fibers`): its 512-bit hidden capacity blocks Joux `2^{128}` multi-collisions (pushing generic multi-collision cost to `2^{256}`) AND remains `512` bits wide across arbitrary XOF squeezes—whereas **64-byte unfolded BLAKE3 XOF exposes `0` hidden bits** (confirmed live: `331.6σ` unfolded XOF leak vs. `13.05σ` folded at 2 rounds!).
4. **Dual-hash commitments strictly dominate either component (`git-bolt` & archival manifests)** (`dual_hash_combiner_collision_and_preimage_harder`, **zero axioms**): committing `(H_1(x), H_2(x))` resists any collision or second-preimage attack that breaks only one primitive, letting Git (`git-bolt`) and release manifests (`SHA256SUMS + BLAKE3SUMS`) hedge against unforeseen single-family breakthroughs without paying `SHA-3`'s `54×–99×` inner-loop tax!
5. **Universal signed-modular `adp^xor ≤ 1/2` law** (`adp_xor_lowest_active_nonmsb_exact_half`, **zero axioms**): at the lowest active bit `k < w - 1` of any feasible additive XOR differential in ANY bit-width `w` ARX cipher, exact half of `(x_k, y_k)` flip the carry-out parity (`-log_2(adp^⊕) ≥ 1.000` bit), and all four `BLAKE3` rotations (`16, 12, 8, 7`) move the MSB strictly below bit 31 so no 0-cost MSB-only difference can survive a single rotation!

---

## 3. Head-to-Head Reduced-Round Cryptanalysis & New `BLAKE3` Scaling Evidence

### Comparative Summary: Apparent Strength & Weak Spots of Each Internal Structure

Section 3 compares the three internal structures head-to-head on identical reduced-round tests and scaling bounds, showing that **each internal design fails in a fundamentally different way** rather than one being uniformly stronger:

#### 1. What the Apples-to-Apples Decay Tests Show About Each Internal Structure (`§3A`)
Under the exact same 64-core battery ($2^{21}$ single-bit differential-linear / avalanche pairs + 16-D algebraic cubes) — **noting explicitly that single-bit avalanche and cube saturation track local diffusion & algebraic degree, not collision depth, and vary strongly with injected word index and mask** (e.g., `SHA-256` `W[0]` hits noise at step `8` vs. `W[15]` at step `24`; `BLAKE3` `m[0]/m[8]` hits noise at `2r` vs. `m[15]` at `3r`, and a 2-bit top mask on `m[15]` jumps to `153.8σ` at `2r`):

- **`SHA3-256` (`Keccak`, 24 rounds) — Fastest differential diffusion, slowest algebraic-degree growth:**
  - Its linear mixing (`θ, ρ, π`) kills single-bit differential-linear bias earliest of all three: pure noise by **`4/24` (`16.7%` of rounds)** — and in raw collision resistance it currently holds the largest unbroken round share (**`18/24 = 75.0%`**, counting `5r` practical + `6r` `< 2^{128}` [Guo et al. ePrint 2022/184 quantum `2^{104.25}/√S`; classical `6r` exploratory submissions exist on Yukon awaiting review]).
  - **Its structural Achilles' heel is low algebraic degree (`χ` is degree 2) + `ker(θ)`:** 16-D cubes (both `ker(θ)` and plain non-`ker(θ)` lane cubes, by the general $2^r = 16$ degree bound!) remain **exact zero (`0/256`, 4/4 keys)** at `4/24`, and that same quadratic structure powers keyed `PRF`/`PRF_msg` cube breaks all the way through **`7/24` (`29.2%`)** in FIPS 205 `SLH-DSA-SHAKE-128s` (keyed-PRF model, inverting unkeyed CR!).

- **`BLAKE3` (ARX, 7 rounds) — Fastest algebraic-degree explosion, vulnerable to signed-modular ARX cancellation at low rounds:**
  - Carry-driven modular addition shatters algebraic degree almost immediately: 16-D cubes collapse to full random weight (`minHW = 117/256`) by **`2/7` (`28.6%`)**, and single-bit differential-linear bias vanishes by **`3/7` (`42.9%`)** (yet a full real-IV 3r collision exists at `3/7` — proving diffusion noise does not bound collision depth!).
  - **Its structural Achilles' heel is signed-modular carry cancellation + short round count:** Goldzweig's 3-round real-IV collision works because signed-modular differences cancel additions cleanly (`R2_Diag` drops from `12.0` bits split XOR to **`0.00` bits** in signed-modular; independent Monte Carlo gives `R2 = 2^{-11.37}`, `R1_Diag = 2^{-37.6}`, combined `~49b` [95% CI `47.1–52.0b`] vs. `52.21b` NAF marginal sum and `114.0b` split XOR), leaving **`4/7` (`57.1%`)** unbroken collision rounds (note also Hao et al., ePrint 2023/299, full 7r keyed-permutation boomerang — keyed permutation, not unkeyed CR) — and unfolded 64 B XOF reveals all `512` state bits (`0` hidden state; `331.6σ` leak vs. `13.05σ` folded at 2r; state recovery from known CV reflects quarter-round invertibility).

- **`SHA-256` (ARX-Boolean Davies–Meyer, 64 steps) — Deepest 25-year maturity wall, slowest early mixing and zero hidden state:**
  - Late message-word injection (`W[15]`) lets deterministic `1448σ` differential-linear bias survive through **`20/64` (`31.2%`)** and 16-D cube zeros survive through **`16/64` (`25.0%`)**, clearing to noise at **`24/64` (`37.5%`)** (reflecting `W[15]`'s 15-step injection delay; `W[0]` clears at step `8`).
  - Its unbroken raw collision share is the smallest of the three (**`25/64 = 39.1%`**, broken to `39/64` ordinary `< 2^{128}` [`82.49g`] / `31/64` practical, plus **`41–42/64` SFS collisions** in Dec 2026 via `@Jbenisek`/`@dariolina`/`@lamb356`), and Davies–Meyer exposes `0` hidden state bits (enabling our 4-step schedule-free peel) — yet its recursive `σ_0/σ_1` schedule hits a steep cliff for ordinary fixed-IV collisions at Step 40 that has resisted 25 years of cryptanalysis.

#### 2. What the New `BLAKE3` Scaling Evidence Says About Its 7-Round Structure (`§3B` + Signed-Modular Follow-Up)
Because `BLAKE3` only has 7 rounds (and 3 were broken by Goldzweig), Section 3B specifically tests whether its internal structure scales steeply enough from `3r` to `7r`:

- **Sound algebra-agnostic scaling (`drat-trim` verified, exhaustively proved sound on all `1,024` concrete 32-bit `G` patterns; calibrated tight on Goldzweig's `{2,3,11,13}` support `11/24`):**
  $$3\mathrm{r}: 6G \;\to\; 4\mathrm{r}: 9G \;\to\; 5\mathrm{r}: 10G \;\to\; 6\mathrm{r}: 14G \;\to\; \mathbf{7\mathrm{r}: 16G} \;\to\; 10\mathrm{r}: 22G$$
  — unrestricted stock 7-round `BLAKE3` forces **`2.67×`** the unrestricted 3r minimum (`6G → 16G`; note Goldzweig's concrete 3r witness uses `11G` on `{2,3,11,13}`, which sits above unrestricted `4r: 9G`!). And because every rotation knocks the zero-carry MSB strictly below bit 31 (`adp^⊕ ≤ 1/2` per active non-MSB XOR), honest **Rung-2 `r0_free=True`** signed-modular bounds (exempting `R0` and freeing `Δblen/Δflags/Δctr`) grow from `3r = 5b → 3.5r = 8/10b → 4r = 12b` (`free-CV`/`free-meta`) / `15b` (same-len) (`Rung-1 r0_charged`: `4r ≥ 23b`, `4.5r ≥ 26b`, `5r ≥ 26b`).
- **Multi-block chaining barely helps the attacker:** Measuring the sequential bottleneck `min max(G_Block0, G_Block1)` across 2-block differential chaining (`Δcv_1 ≠ 0 → Δcv_2 = 0`) saves **at most `1` active `G`-call** (`8G` vs. `9G` at `4r`, `15G` vs. `16G` at `7r`), while 1-child Merkle parent chaining requires **`19G` total at `4r` and `31G` total at `7r`** (`2`-child: `27G` at `4r`, `46G` at `7r`).

#### 3. Bottom Line on Apparent Internal Strength
- **`SHA-3` (`Keccak`)** has the strongest **unkeyed collision round margin (`75%`)** and **512-bit hidden capacity** (provably beating both `BLAKE3` and `SHA-256` on Joux multi-collisions and arbitrary-length XOF), *provided* wrappers never hand it co-column `ker(θ)` or low-degree cube doors.
- **`BLAKE3`** has the sharpest **per-round algebraic-degree explosion**, strong **native mode geometry** (no length extension, counter-bound Merkle tree), and **`2.67×` active-`G` growth from `3r` to `7r`** (holding **`57.1%`** raw CR margin and **`85.7%`** inside single-block folded `SLINCS vNext`), with the honest caveat of fewer total rounds (`7`) and `6` years of direct cryptanalysis (14 for `BLAKE2`) vs. `18` (`SHA-3`) and `25` (`SHA-256`).
- **`SHA-256`** has the **smallest raw round margin (`39.1%` ordinary; `41–42s` SFS broken)**, zero hidden state, and Merkle–Damgård mode weaknesses, offset by **25 years of battle-tested resistance** at the 40-step ordinary fixed-IV schedule wall.

### A. Apples-to-Apples Diffusion & Algebraic-Degree Decay (`tools/big_three_decay_audit.cpp`, 64 cores)
Running the exact same KAT-verified test battery (`N = 2^{21}` DL/SAC pairs + 16-D cubes) across all three primitives reveals why their local diffusion and algebraic degree behave differently (subject to the word-index/mask & diffusion-vs-CR caveats above):
- **`BLAKE3` (`7r`):** Carry-driven ARX nonlinearity shatters 16-D cubes by **`2/7` (`28.6%`, `minHW = 117/256`)** and eliminates single-bit `m[15]` DL bias by **`3/7` (`42.9%`, `2.71σ`)**.
- **`SHA-256` (`64s`):** Late `W[15]` entry leaves deterministic `1448σ` DL through **`20/64` (`31.2%`)** and 16-D cube zeros through **`16/64` (`25.0%`)**, clearing to noise at **`24/64` (`37.5%`, `3.15σ`)** (`W[0]` clears at step `8`).
- **`SHA3-256` (`24r`):** Eliminates DL bias earliest at **`4/24` (`16.7%`, `2.59σ`)**, **yet** degree-2 `χ` keeps 16-D cubes (`ker(θ)` and non-`ker(θ)` alike, via $2^4 = 16$) **exact `0/256` (`4/4` keys)** at `4/24` — and powers keyed `PRF`/`PRF_msg` cube breaks all the way through **`7/24` (`29.2%`)** in FIPS 205 `SLH-DSA-SHAKE-128s`!

### B. Exact `BLAKE3` Signed-Modular Calibration & Multi-Block Scaling (Closing `hash-collision-frontier #11` Items #1 & #2!)
1. **Exact signed-modular (`adp^xor + adp^rotr`) calibration (`tools/blake3_signed_naf_auditor.py`, verified `4096/4096`):** Quantifies why Goldzweig's `0x1dd0` 3-round collision bypassed XOR `xdp^+`: on `R2_Diag`, signed-modular cost is **`0.00` bits** (exact prob `1.0`) vs. `12.0` bits split XOR (`6.00` bits exact 9-state `xdp3^+`); on `R2_Col`, **`13.54` bits** vs. `39.0` bits split XOR; on **`R1_Diag + R2` combined, `52.21` bits NAF marginal sum** (reconciled by `@0xplemonade`'s independent random-state Monte Carlo: `R2 = 2^{-11.37}`, `R1_Diag = 2^{-37.6}`, combined `~49b` [95% CI `47.1–52.0b`]) vs. `114.00` bits split XOR!
2. **Exact exhaustively-sound algebra-agnostic round-scaling & 2-block chaining (`tools/blake3_multiblock_chaining_auditor.py`, 128/128 concrete 32-bit `G` checked, tight on Goldzweig `11/24 == 11/24`, `drat-trim` verified):**
   - **Single-block scaling:** Unrestricted minimum active quarter-rounds under *any* difference algebra grow as `3r: 6G → 3.5r: 7G → 4r: 9G → 5r: 10G → 6r: 14G → 7r: 16G → 8r: 17G → 10r: 22G` (stock `7r` requires **`2.67×`** the unrestricted `3r` minimum; honest Rung-2 `r0_free=True` signed-modular bounds grow `3r: 5b → 3.5r: 8/10b → 4r: 12b` free-CV/meta / `15b` same-len!).
   - **2-block differential chaining (`M0 ≠ M0'`, `M1 ≠ M1'`) & Merkle parent-node bottlenecks:** Measuring the optimal sequential bottleneck `min max(G_Block0, G_Block1)`, 2-block differential chaining saves **at most `1` active `G`-call** (`8G` vs `9G` at `4r`, `11G` vs `10G` at `5r`, `13G` vs `14G` at `6r`, `15G` vs `16G` at `7r`), while 1-child Merkle parent chaining requires **`19G` total at `4r` and `31G` total at `7r`** (`2`-child: `27G` at `4r`, `46G` at `7r`)!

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

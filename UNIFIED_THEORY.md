# A Unified Theory of Symmetric Hash Cryptanalysis: Three Concepts Explaining `BLAKE2/3`, `SHA-256/512`, and `Keccak` (`SHA-3`, `TurboSHAKE128`, `MiniSHAKE128`)

*December 20, 2026 · Standalone 8-page PDF: [`UNIFIED_CRYPTANALYSIS_THEORY.pdf`](https://devonjonte.github.io/blincs-paper/UNIFIED_CRYPTANALYSIS_THEORY.pdf) · Machine-checked in Lean 4.34.1 ([`proofs/UnifiedCryptanalysisTheory.lean`](proofs/UnifiedCryptanalysisTheory.lean), **10 master theorems**, zero `sorry`, zero `native_decide`) alongside [`proofs/BigThreeSafety.lean`](proofs/BigThreeSafety.lean), [`proofs/Blake3R4Weaknesses.lean`](proofs/Blake3R4Weaknesses.lean), and [`proofs/SlhDsaAttacks.lean`](proofs/SlhDsaAttacks.lean).*

Over 150 waves of cryptanalysis and four companion papers (`When Trails Align`, `Exact Algebraic Structure at the Symmetric Frontier`, `When the Weaker Assumption Breaks First`, and `Choosing Among the Big Three`), we accumulated more than thirty seemingly separate results across `BLAKE2s`/`BLAKE2b`/`BLAKE3`, `SHA-256`/`SHA-512`, and `Keccak` (`SHA-3`/`TurboSHAKE128`/`MiniSHAKE128`). Many lived only in archived wave files or paper drafts rather than this toolkit.

Instead of merely cataloguing them, **all thirty-plus phenomena collapse into three elementary concepts**. Once you learn these three concepts, every old result becomes a one-line corollary—and new predictions (including an exact **7-clique Pigeonhole seal on 4-round and 5-round `MiniSHAKE128`**, proved below) fall straight out.

---

## The Three Concepts (60-Second Mental Model)

Every modern hash function is built by chaining **three layers**:

1. **Layer 1 — The Two-Group Mismatch Gate (Local Nonlinearity):**
   Security exists only because two local operations fail to commute:
   - **ARX / ARX-Boolean (`BLAKE2/3`, `SHA-2`):** modular addition $(\mathbb{Z}_{2^w}, +)$ vs. bitwise XOR $(\mathbb{F}_2^w, \oplus)$ (plus `Ch`/`Maj` in `SHA-2`). *One root cause:* a single binary carry bit $c_i$ flowing strictly upward ($0 \to 1 \to \dots \to w-1$) and **falling off a cliff at the MSB (bit $w-1$)**!
   - **Quadratic S-Box (`Keccak` / `Ascon`):** linear XOR ($\theta/\rho/\pi$) vs. degree-2 $\chi_5(x)_j = x_j \oplus (\neg x_{j+1} \land x_{j+2})$. *One root cause:* **every directional derivative of a degree-2 map is affine** ($\deg \Delta_a f \le 1$).
2. **Layer 2 — The Injection-to-Nonlinearity Coupling Graph (Where Inputs & Tweaks Enter):**
   An attacker bypasses $d$ nonlinear layers whenever their controllable input admits a nonzero difference inside the **kernel** of the first $d$ key-coupled linear/selection layers; conversely, **gate rigidity** forces active differences to expand every round unless a recursive schedule cancels them.
3. **Layer 3 — The Output Projection Fiber & Word Width (What the Attacker Actually Sees):**
   The final output map $\pi_{\mathrm{out}} : \mathcal{S} \to \mathcal{Y}$ leaves a hidden-state fiber $|\pi_{\mathrm{out}}^{-1}(y)|$. Zero hidden bits let attackers peel final rounds backward for free; folded/truncated projections create geometric alignment barriers; and widening $w : 32 \to 64$ creates a **bidirectional trade-off** between sparse diffusion ($\propto 1/w$) and recursive carry/capacity amplification.

---

## Pillar I — The Two-Group Mismatch Engine (`UnifiedCryptanalysisTheory.lean`, Theorems 1–5)

### Master Law 1: The Universal All-Width MSB-Cliff Law (`msb_cliff_universal_law` — NEW)
For **every** bit-width $w \ge 2$, the MSB $\mathrm{MSB}_w = 2^{w-1}$ is the unique nonzero element where $(\mathbb{Z}_{2^w}, +)$ and $(\mathbb{F}_2^w, \oplus)$ coincide:
$$x + \mathrm{MSB}_w = x \oplus \mathrm{MSB}_w,\qquad \mathrm{MSB}_w + \mathrm{MSB}_w = \mathrm{MSB}_w \oplus \mathrm{MSB}_w = 0,$$
while **any** nonzero bit below $w-1$ forces $-\log_2(\mathrm{adp}^{\oplus}) \ge 1$ bit (`BigThreeSafety.lean` Theorem 6), and **every** rotation $0 < r < w$ knocks $\mathrm{MSB}_w$ strictly below bit $w-1$!

*Four previously separate discoveries drop out immediately as one law:*
- **Goldzweig's 3-round `BLAKE3` collision (`0x1dd0`):** signed-modular carries collapse `R2_Diag` to `0.00 b` (vs. `12.0 b` XOR), yet every rotation knocks pure-MSB trails back into the carry zone (`4r` folded signed-modular `≥ 23 b`, `drat-trim` verified).
- **`SHA-256` Carrier `K_31` (`b = 31`):** shifting Porechna's 39-step carrier from $b=30$ to the MSB cliff $b=31$ kills bit-31 carries, raising Row-28 probability from `9/128` to `1/8`, wiping out all `72/128` dead $\sigma_0(W_{11})$ sign classes (`0/128` dead!), and making the second-order schedule commutator vanish uniquely at $b=31$.
- **`SHA-256` Pre-Key Smuggler:** setting $\Delta d_4 = \Delta h_4 = \mathrm{MSB}_{32}$ cancels $\Delta d_4 + \Delta h_4 = 0$ identically across every secret key word `sk[0]`!
- **`BLAKE3` Round-2 Probability-1 Full-State MSB Eraser (Community Proof, PR `#9` by `@0xplemonade`):** [`proofs/Blake3R2MsbEraserAndFactP.lean`](proofs/Blake3R2MsbEraserAndFactP.lean) independently applies the exact same MSB-cliff identity (`add_msb_eq_xor_msb`, `msb_add_msb`, and `rotr_{w/2}` involution!) to prove for every even width $w = 2r_1$ that flipping the MSB on 7 message words erases a 6-bit post-R1 state difference to the **all-zero full state (`512/512` at $w=32$, `1024/1024` at $w=64$) across all 8 `G`-calls of Round 2 with probability 1**!
- **`SHA-256` 40-step $\mathrm{GF}(2)$ collapse:** the extra step forces the sole surviving seed onto $W_0 = \mathrm{MSB}_{32}$.

### Master Law 2: One Exact $2 \times 2$ Bit-Serial Operator (`qd_automaton_unifies_linear_diff_and_fixedkey`)
Rescued from `QuasidiffArx.lean`: **one** inductive $2 \times 2$ bit-serial quasidifferential automaton over arbitrary bit-width $n$ specializes with zero extra assumptions to:
1. **Wallén signed linear hulls** ($\Delta = 0$),
2. **Lipmaa–Moriai XOR differentials $\mathrm{xdp}^+$** ($u = 0$), and
3. **Fixed-key / fixed-constant Fourier swings** (explaining why real FIPS $K_r$ constants flip `SHA-256` 9s/10s hulls by $26.7\sigma$ and swing `SHA-1` by $+1{,}279\sigma$, and why RFC 8439 constants suppress `ChaCha` hulls by $1{,}259\times$).

### Master Law 3: Involution Cancellation vs. Geometric Alignment (`signed_hull_involution_and_geometric_series_laws`)
Rescued from `ArxSignedHulls.lean` & `Wave 40C`: standard Parseval RMS ($\sqrt{\sum c^2}$) and Markov trail summation ($\sum 2^{-w}$) fail in opposite directions:
- **Destructive cancellation (exact zero):** Whenever a weight-preserving, sign-reversing bijection $\iota$ acts on the trail space (proved by genuine `List.Perm` reindexing: $S = -S \implies S = 0$), **every nonzero trail cancels to exact integer $0$**! Specializing to the chained-addition LSB carry-fork yields the exact `iff` law $(a_1 \oplus b_1 \oplus b_3 \oplus g_3) = 0$ — unifying `1,136`-trail exact zero on 12-step `SHA-256`, `718/718` Z3-proved coupled-carry ghost trails on `BLAKE3`, `40,547`-trail exact zero on 3-round `AES`, and all-weights $\infty\times$ round-constant separations across `SHA3-256`, `TurboSHAKE128`, and `MiniSHAKE128`!
- **Constructive alignment (exact rational hull):** When signs align without involution, carry extensions form exact geometric series proved for all depths $N$: $\sum (1/4)^k \to \mathbf{4/3}$ (`ChaCha20`/`BLAKE3`) and $\sum (k+1)(1/4)^k \to \mathbf{16/9}$ (`BLAKE2b`).

### Master Law 4: Monotone Carry Threshold $\implies$ Universal Midpoint-PNB (`midpoint_pnb_universal_optimality`)
Rescued from `Wave 48D`: because backward borrow $\mathbf{1}[z < s]$ across a $k$-bit PNB block ($M = 2m = 2^k$) is a monotone threshold, its exact $L_1$ disagreement count $\sum_{s < 2m} |s - g|$ is uniquely minimized at the **midpoints $g \in \{m, m-1\}$** (`0x8000…` / `0x7fff…`), holding exact error $1/4$ and **constant correlation $+1/2$ independent of $k$** — an exact **$2^{k-1}\times$ bias gain ($4^{k-1}\times$ fewer queries)** over two decades of zero-PNB (`g = 0`, correlation $2^{-k}$), winning `19/19` `ChaCha20`/`Salsa20` benchmarks!

### Master Law 5: Degree-2 S-Box Linearization & Closed-Form Degree (`quadratic_sbox_derivative_and_degree_laws`)
Rescued from `Wave 31D` & `Wave 46D` (paired with `Chi5DerivativeLinearization.lean` & `Keccak.lean`): because Keccak's $\chi_5$ has degree 2, every differential fiber is affine, an unbiased lane-3 difference `r` preserves exact **$+1/2$ bias** on both $\Delta A[2]$ and $\Delta A[2] \oplus \Delta A[3]$, the `(K, V)` affine-hull propagator simultaneously yields **1-pair deterministic `7/12`r distinguishers on `TurboSHAKE128`/`SHAKE128`** and **all-$2^{1600}$ concrete-pair 3r impossibilities on `SHA3-256`**, and the differential degree obeys the exact closed form $\deg(\Delta A_r) = 2^{r-2} - 2$ (`14` at 6r, `30` at 7r `TurboSHAKE128`!).

---

## Pillar II — The Coupling-Graph Bypass Law (`coupling_graph_bypass_and_countermeasure_laws` + NEW `MiniSHAKE128` Theorem!)

Every white-box wrapper bug across all three families (and every `W2`/Rule-#6 fix in `SLINCS vNext`) is **the same kernel equation** $\Delta X_{\mathrm{pub}} \in \ker(\text{first } d \text{ key-coupled layers})$:

| Family | Bypass Kernel (What Breaks) | Countermeasure (Collapses Kernel to $\{0\}$) |
|---|---|---|
| **`Keccak-f[1600]`** (`SHA-3`, `TurboSHAKE128`) | Co-column tweaks (`ΔC[x] = 0` in $\ker(\theta)$) → FIPS 205 `SLH-DSA-SHAKE` `7/24` CR inversion & `5/24` hedged break | 1-lane-per-column + duplicated Row-0 `(0,0)+(1,0)` → Lean 4 `15`-clique cover (`α ≤ 15 < 17`, seals 5r!) |
| **`Keccak-f[800]`** (**`MiniSHAKE128`**, $w=32$) | Co-column `(0,0)+(0,1)` puts 26 bits in $\ker(\theta)$ → live `5/12` CR inversion | **NEW (`minishake128_slincs_7clique_no_8bit_chi0_cube`):** duplicated Row-0 `(0,0)+(2,0)` (29b) & `(1,0)+(3,0)` (29b) admits an **exact 7-clique cover** (`α ≤ 7`, exact `α = 4`!) over all $2^{58}$ subsets — **sealing BOTH 4r (`deg=8`) AND 5r (`deg=16`) cubes at zero extra cost!** |
| **`SHA-256` / `SHA-512`** | Late tweak in $W[12..15]$ bypasses 12 steps (`runSteps` invariant); pre-key tweak (`W[0..3]` before `sk[0]` at `W[4]`) triggers **Pre-Key Smuggler** (`Ch(0xffffffff,f,g)=f`, `MSB+MSB=0` → `6/8` equal words across `sk[0]`, breaking 11s on `8/8` keys!) | **Keyed-IV (`IV_sk`)**: `e_1` bijective in `IV.d` and `a_1` bijective in `IV.h` (kernel collapses at Step 0!) |
| **`BLAKE2s/2b/3`** | `R0_Col` ignores `m[8..15]` (`slh_dsa_blake3_r0_col_ignores_m8_to_m15`) | **Universal 64 B Option-1B `Pack_2`** (`q0 = L ⊕ rotl(R,32), q1 = R ⊕ rotr(L,1)` folded mod `P = 64 − 2n`, verbatim `L ‖ R` in `blk[P..63]`): **Master Theorem 9 (`slincs_vnext_pack2_universal_laws`)** proves for ALL widths `N ≥ 33` with `gcd(31, N) = 1` (`128, 144, 160, 192, 256`) that `ker(q0, q1) = {(0,0), (allOnes, allOnes)}` and plain `i % P` has ZERO self-cancellation (`3.61–4.62σ` noise at `1.5r` across all `32/36/40` bytes; `19/56 G` at `N=128, 160`!) |
| **Dual-Pipe (`MD4`/`MD5`/`SHA-1`)** | Constant-Pipe-A subspace `E_A(M) = C_A` reduces Dual-Pipe MITM to single-pipe `E_B(M) = Y* ⊕ C_A` | Coupled/re-mixed pipes (`W1` hidden state) |

---

## Pillar III — Output Projection Fibers & The Bidirectional Width Law (Theorems 7–8)

1. **Zero-Hidden-State Backward Peel (`projection_peel_and_diagonal_fold_barrier`):**
   - `SHA-256`/`SHA-512` Davies–Meyer exposes `0` hidden bits → our all-width **4-Step `W`-Free Digest Peel** (`peel_a_m7`) recovers exact internal `s0.d` directly from the digest with zero knowledge of `W` or `K`! (And any final-step divergence $\delta \neq 0$ forces $\mathrm{hw}(\Delta H[0]) + \mathrm{hw}(\Delta H[4]) \ge 2$, proving `hw = 2` is the exact Depth-4 minimum.)
   - `BLAKE3` 64 B unfolded XOF exposes `0` hidden bits (`331.6σ` vs. `13.05σ` folded at 2r) → motivating `SLINCS vNext` rule `P6(b)` Option B (`≥ N` hidden bits on compression functions, `≥ 2N` sponge capacity).
2. **Projection Alignment Geometry (The Diagonal-Fold Coupling Barrier):**
   - In 32 B folded `BLAKE3`/`ChaCha` (`y_i = v_i ⊕ v_{i+8}`), every fold pair sits in the **exact same column** (`col(i) = col(i+8)`) — explaining why odd-half-round fold-canceling masks break **1.5r folded `BLAKE3` (`248.8σ`) and 3r folded `ChaCha` (`2^{26.9}` blind key recovery)** — yet every fold pair bridges **two distinct diagonals shifted by `+2 mod 4`** (`Diag 0 ↔ Diag 2`, `Diag 1 ↔ Diag 3`), stopping single-diagonal folded attacks dead at the next even half-round (**2.0r `BLAKE3` / 4r `ChaCha`**)!
3. **The Bidirectional $32 \to 64$-Bit Width Law (`sha2_s0_modular_fixed_points_and_coupled_carry` + `SYMMETRIC_FRONTIER_CRYPTO.tex` §6):**
   Widening word size $w : 32 \to 64$ pits the **sparse-diffusion tax** ($\rho_{\mathrm{diff}} \propto 1/w$, making sparse trails last farther per round!) against **recursive carry/capacity gain** ($\gamma_{\mathrm{rec}}$):
   - **`BLAKE2s/3` ($32$-b) vs. `BLAKE2b` ($64$-b):** Pure permutation schedule $\implies \gamma_{\mathrm{rec}} = 0$. Only the sparse-diffusion tax acts → `BLAKE2b` leaks `0.5r–1.0r` farther per round than `BLAKE2s`/`BLAKE3` (live `3.0r` unknown-key `BLAKE2b`-MAC break on `8/8` keys), compensated only by `BLAKE2b`'s extra rounds (`12r` vs. `10r`/`7r`)!
   - **`SHA-256` ($32$-b) vs. `SHA-512` ($64$-b):** Recursive $\sigma_0/\sigma_1$ schedule chains modular carries $\implies p_{64} \approx p_{32}^2$ (`12.3×/step` harder $\sigma_0$ SAT rate; `σ₁` NAF `1→1` drops `18/64 → 0/128` [`drat-trim`]; both admit exact modular $\sigma_0$ fixed points proved in Theorem 8) → **`SHA-512` is strictly harder per step than `SHA-256`!**
   - **`MiniSHAKE128` (`Keccak-f[800]`, $w=32$) vs. `SHA3-256`/`TurboSHAKE128` (`Keccak-f[1600]`, $w=64$):** Bit-sliced $\chi_5$ has zero inter-slice carry; halving $w$ halves state capacity (`800` vs `1600`), increases 6-bit $\rho$-cycles (`20` vs `8`), and makes 5r full collisions $2^{8.9}\times$ cheaper (`34.01` vs. `42.9`) — *yet* as our brand-new **Theorem 6 (`minishake128_slincs_7clique_no_8bit_chi0_cube`)** proves, wrapping a fixed 58-bit `SLINCS` tweak onto the tighter 32-bit ring *increases* Round-0 $\chi_0$ clique density, crushing `α` all the way from `15` down to `≤ 7` (`exact 4`)!

---

## Inventory of Rescued Archive Gems Now Built Into the Toolkit

Every one of these previously archived or scattered results is now machine-checked inside `proofs/UnifiedCryptanalysisTheory.lean` and wired into `./verify_all.sh`:
- `QuasidiffArx.lean` (all-$n$ $2\times 2$ quasidifferential automaton unifying Wallén & Lipmaa–Moriai)
- `ArxSignedHulls.lean` (genuine `List.Perm` `involution_hull_sum_zero` & exact generalized LSB carry-fork `iff`)
- `Wave 18C` (all-width 4-step `W`-free `SHA-2` digest peel & all-$n$ ARX coupled-carry zero-crossing at $c = 2^{n-1}$)
- `Wave 31D` (closed-form $\deg(\Delta A_r) = 2^{r-2}-2$ & exact `SHA-256`/`SHA-512` $\sigma_0$ modular fixed points)
- `Wave 40C` (all-$N$ exact constructive geometric hull laws $4/3$ and $16/9$)
- `Wave 46D` (`Keccak` $\chi_5$ unbiased-partner exact $+1/2$ bias preservation)
- `Wave 48D` (all-$m$ symbolic Midpoint-Centered PNB optimality, exact $2^{k-1}\times$ gain)
- `Wave 51D` (all-width `SHA-2` Depth-4 `hw ≥ 2` exact minimum)
- `Wave 68A` + `SlincsTopology.lean` (`SHA-256` Pre-Key Smuggler + Keyed-IV `W2` seal, `k`-step late-tweak bypass, Keccak co-column vs. 1-lane-per-column, Diagonal-Fold Coupling Barrier, Dual-Pipe `CONST_A` reduction)
- **NEW:** All-width **MSB-Cliff Law** (`msb_cliff_universal_law`) & **`MiniSHAKE128` 7-Clique Pigeonhole Impossibility** (`minishake128_slincs_7clique_no_8bit_chi0_cube`).

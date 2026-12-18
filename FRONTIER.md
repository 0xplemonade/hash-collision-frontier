# Defensive Pareto board

**What can we rule out that we couldn't before?** Compare with the registered baseline, not with a theorem count. No admitted result here gives a lower bound on the work to find an ordinary collision.

> **Update (December 17, 2026):** `@omergoldz` published a real-IV full 256-bit collision on 3-round BLAKE3 (`129` B, 3 blocks; full 512-bit state collision on Block 1). Both D3 and D6 hold on Block 1 with zero contradictions; see **[`POSTMORTEM_BLAKE3_R3.md`](POSTMORTEM_BLAKE3_R3.md)** and `tools/audit_omergoldz_blake3_r3.py` for the full audit, the five modeling gaps exposed across this archive, and the 4-Rung Ladder for future defensive theorems.

| Target | Strongest admitted exclusion | Still open |
|---|---|---|
| SHA-256, 39 or 40 steps | [D2: partial checkpoint records](proofs/Frontier.lean) · structural | Which remaining patterns occur? |
| BLAKE3, 3 rounds | [D6: final half-round `b3Diag` + fold pairs](proofs/Frontier.lean) · exact for `g4` + fold (extends D3) | Reachability from messages |
| SHA3-256, 6 rounds | [D5: final-round Row-0 `χ` poset](proofs/Frontier.lean) · exact for `χ` (extends D4) | Ordinary collision cost |

### D6 · What does BLAKE3's final half-round rule out beyond the fold? · [preregistered](DEFENSE.md)

D3 analyzed BLAKE3's output XOR fold alone, treating the 16 final state words as arbitrary inputs. Step back one half-round to `b3Diag`, which runs four parallel quarter-round `G` calls right before the fold. The output fold pairs those four calls into two disjoint couples: `(G_4, G_6)` and `(G_5, G_7)`. In each couple, the top half `(a, b)` of one call's output XORs with the bottom half `(c, d)` of its partner's output.

For any single `G` call with fixed message words `(mx, my)`, we prove **two new all-width, all-rotation obstructions** (`blake_G_zero_cd_forces_zero_ab` and `blake_G_zero_ab_in_cd_out_forces_all`) alongside determinism, bijectivity, and `zero_ab`. Out of the six pairs of halves among `(ab_in, cd_in, ab_out, cd_out)`, **five force all four halves equal**; only `(cd_in = 0, ab_out = 0)` can stay zero in a nonzero difference (`(1, 0, 0, 1)`). Thus exactly **7 of 16** word-pair patterns survive fixed-message `g4`—and Lean verifies concrete 32-bit `g4` witnesses realizing all seven (including `(1, 0, 0, 1)`), proving tightness.

| Coupled-pair rule `(G_4, G_6)` or `(G_5, G_7)` | Complete 10-bit patterns (of 1,024) | Fixed-message `mL=mR=0` (of 64 D3) | Partial observations (of 59,049) |
|---|---:|---:|---:|
| D3 output fold alone | 256 | 64 | 35,721 |
| **D6 `b3Diag` + fold (all 5 `G` laws)** | **134** (890 excluded) | **14** (78.1% eliminated) | **28,511** (+7,210 excluded) |

*Note on preregistration:* Cycle 52 preregistered 146 / 18 using four `G` laws; proof construction uncovered the fifth all-width law (`blake_G_zero_ab_in_cd_out_forces_all`), tightening the exact counts to **134 / 14**.

Lean proves soundness on actual one-block `Spec.H3` (and every positive round count `Spec.blake (r + 1)`) via the shared `Encoding.wire_inj` law, tightness of `gOk` on real 32-bit `g4`, and `Spec.Gain` over D3's fold baseline with three cross-call separating witnesses (`w_ab`, `w_cd`, `w_cross`) linking one call's input directly to its partner's output across the fold. This is a structural exclusion for the final half-round plus fold; it makes no claim about message reachability or ordinary collision cost.

**Controls.** Independent Python enumeration verified all 1,024 complete 10-bit patterns, all 59,049 partial observations, concrete 32-bit `g4` witnesses for all 7 surviving fixed-message patterns, and a real 1-round `Spec.blake 1` colliding message pair (62 B vs 63 B) on both `(G_4, G_6)` and `(G_5, G_7)`. Lean semantically rejected dropping the fifth `G` law (failing `= 134`), forbidding the realizable `(1, 0, 0, 1)` pattern, and claiming D3 already rejects `w_ab`.

<details>
<summary>Cycle 52 · public HashSmash score audit (separate from the proofs)</summary>

Fresh static HTTP GET of [Yukon HashSmash](https://www.yukon.org/hashsmash) (no script execution; snapshot SHA-256 `e71f258545174c1c2c34d46fc59c33b32e15ca6d9c03a7e9ceaa4d68612a50b7`, 3,260,641 B). Compared with Cycle 51 (`1,151` unique `(submissionId, evaluationId)` rows), 21 new rows arrived under active `hashsmash-gate-tm-v3` (`b9ede571`, 0 removed; `1,172` total): 16 invalid/unscored and **5 new valid scored rows**.

| Target & strict test | Policy | Valid n | Below test | Unique min (submitter / sid / eid) | Evidence & notes |
|---|---|---:|---:|---|---|
| SHA-256/39 `< 85` | Active `gate-tm-v3` | 19 (+1) | 0 | `86.317400576402` (`geeknik` / `3a21d9b1` / `b9ede571`) | `human: null`, `plausible_not_refuted` |
| SHA-256/40 `< 128` | Active `gate-tm-v3` | 4 (+4) | 4 | `127.506071569679` (`Jbenisek` / `6eead10e` / `b9ede571`) | `human: null`, `plausible_not_refuted`; see unit note |
| SHA3-256/6 `< 103` | Registered manifest only | — | — | — | Static GET has no embedded score rows |
| BLAKE3/3 `< 128` | Unlisted (r1, r2 only) | — | — | — | Static GET has no embedded score rows |

All four active `gate-tm-v3` rows at SHA-256/40 (`6eead10e` `127.506071569679`, `898bcf95` `127.506403420505`, `5d809757` `127.515499533110`, `ce2d4271` `127.516258977844`; all `memoryLog2Bytes: 20`) sit strictly below 128.0 with no human review (`human: null`) and exploratory AI status `plausible_not_refuted`. No `r = 64` row exists under `gate-tm-v3` for baseline comparison; note that `gate-tm-v3` measures `canonical-complete-hash-equivalents`, where a 40-round call is `40/64` of a full 64-round hash (`log₂(40/64) ≈ −0.678`). Historical policy rows (`gate-tm-v2`, `scalar-tm-v1`, `offline-ledger-basis-v1`) are unchanged from Cycle 51 and remain unpooled. No ties occurred at any threshold.

</details>

### D5 · Which Row-0 differences survive the final `χ`? · [preregistered](DEFENSE.md)

D4 left open whether a six-round SHA3-256 collision puts its required difference in the 13 unused rate lanes or the eight capacity lanes. Look one step earlier, at the five 64-bit lanes of Row 0 right before the final `χ` step (`B_6[0..4]`, the `ρ`-rotated main diagonal of `θ` on the five-round state `A_5`), together with the unreturned fifth Row-0 lane after `χ` (`A_6[(4,0)]`).

Whenever two one-block messages share a digest after any positive round count (including `H6`), every bit slice `z` obeys a **six-bit monotone poset**:

- `ΔB[0] ≤ ΔB[2] ≤ ΔB[4] = ΔA[4]`
- `ΔB[1] ≤ ΔB[3] ≤ ΔB[4] = ΔA[4]`

where `0` means equal bits and `1` means differing bits. Because `ΔB[i] = 1` forces `ΔA[4] = 1`, any difference on the main diagonal of `θ(A_5)` forces the **unused rate lane `(4,0)`** to differ at the rotated bit—it cannot hide solely in the eight capacity lanes. Conversely, if `(4,0)` agrees, all 320 bits of the main diagonal of `θ(A_5)` must match.

| Slice rule (Row 0, `(ΔB[0..4], ΔA[4])`) | Complete pairs surviving (of 64) | Partial records surviving (of 729) |
|---|---:|---:|
| D4 + `χ` bijectivity (`ΔB = 0 ↔ ΔA[4] = 0`) | 32 | 517 |
| Lane-4 rule only (`ΔB[i] → ΔB[4] = ΔA[4]`) | 17 | 372 |
| **D5 exact `χ` poset** | **10** (1 zero + 9 nonzero) | **304** (425 excluded) |

The baseline is D4 plus `χ` bijectivity alone. A partial record is consistent with single-row `χ` if and only if no observed `1` lies below an observed `0` in the poset. Lean proves soundness on actual `Spec.H6` (and every positive round count), completeness for single-row `χ`, and `Spec.Gain` over the baseline—separated even when `ΔB[4] = ΔA[4] = 1` already holds, by observing `ΔB[0] = 1` and `ΔB[2] = 0` with bits 1 and 3 unknown. Byte and word serialization for D3, D4 and D5 now share one width-parametric checked module ([`proofs/Encoding.lean`](proofs/Encoding.lean)) while `proofs/Spec.lean` stays untouched. Completeness is for the single-row `χ` step; it claims neither reachability from messages nor collision cost.

**Controls.** Independent Python enumeration matched all `64 × 32` five-bit `χ` base rows (exact realization counts: 32 for zero; 8, four 4s and four 2s summing to 32 across the nine nonzero patterns) and all 729 partial records. Two archived 135-byte four-round FIPS 202 SHA3-256 full collisions had `ΔA_4[(4,0)] = 0` and all 64 slices at `(0,0,0,0,0), 0`; a 64-bit Row-0 `χ⁻¹` roundtrip realized all 10 valid patterns; the 135-byte 24-round ramp matched `hashlib.sha3_256`. Lean semantically rejected dropping `0 ≤ 2` from `leq`, claiming a realizable pattern fails `monotone`, and claiming `le 1 0 ≠ le 1 256` without the width bound.

<details>
<summary>Cycle 51 · public HashSmash score-policy comparability audit (separate from the proofs)</summary>

Fresh static HTTP GET of [Yukon HashSmash](https://www.yukon.org/hashsmash) (no script execution; snapshot SHA-256 `e9123a462acc86c39c66f5817f640000a84d601dbbc00eaa272c4b9cad8ca532`, BLAKE3 `de32bc6b12290b77d36f43d81a3c3da66c699109186d5dee65113b3a967376dc`, 3,215,751 B). Compared with Cycle 50 (`1,149` unique `(submissionId, evaluationId)` rows), two new invalid/unscored rows arrived under active gate v3 (`505ac613`, `7d3dfb99`; `valid: false`, `values: null`) and zero were removed (`1,151` total).

**Zero candidate overlap across active and historical gate policies.** Matching strictly by `candidateKey` (never by remote timestamps) finds 0 shared valid scored candidates among `hashsmash-gate-tm-v3` (`18`, `canonical-complete-hash-equivalents`, `collision-gates-v3`, `mib-floor-log2-v1`, policy SHA-256 `d49d171d`), `hashsmash-gate-tm-v2` (`11`, `collision-gates-v2`, `47e05e27`), and the paired historical cohort of `512/512` identical candidates scored under both `hashsmash-scalar-tm-v1` (`target-compressions`, `collision-frontier-v5`, `65f6bd3e`) and `hashsmash-offline-ledger-basis-v1` (`separateScoreEvidence: true`, `b47cd549`).

| Target & strict test | Policy | Valid n | Below test | Unique min (submitter / sid / eid) | Notes |
|---|---|---:|---:|---|---|
| SHA-256/39 `< 85` | Active `gate-tm-v3` | 18 | 0 | `86.319974926945` (`Jbenisek` / `cb7dbbec` / `b9ede571`) | `human: null`, `plausible_not_refuted` |
| SHA-256/39 `< 85` | Historical `gate-tm-v2` | 11 | 0 | `85.617311313496` (`soispoke` / `94f9cddb` / `2f2e67fd`) | Retained v2 ledger |
| SHA-256/40 `< 128` | Active `gate-tm-v3` | 0 | — | — | No scored row |
| SHA-256/40 `< 128` | Historical `scalar-tm-v1` | 32 | 31 | `123.89689` (`soispoke` / `34626b42` / `2db94367`) | Full 64r min is `124.12379` (29/32 `< 128`) |
| SHA-256/40 `< 128` | Historical `offline-ledger` | 32 | 25 | `127.518298621423` (`sraiw` / `de42b4cc` / `2f2e67fd`) | Full 64r min is `127.683721270178` (27/32 `< 128`) |
| SHA3-256/6 `< 103` | Registered manifest only | — | — | — | Static GET has no embedded score rows |
| BLAKE3/3 `< 128` | Unlisted (r1, r2 only) | — | — | — | Static GET has no embedded score rows |

**Why historical `< 128` scores cannot be pooled or read as sub-birthday breaks.** Even full 64-round SHA-256 (`r = 64`) scores below 128 on `29/32` candidates under `scalar-tm-v1` (`min = 124.12379`, `samsmith/d65d81b1`) and `27/32` under `offline-ledger` (`min = 127.683721270178`, `samsmith/d65d81b1`); the 40-round minima sit only `0.227` and `0.165` bits below `r = 64`. Furthermore, `(offline-ledger − scalar-tm-v1)` on identical candidates is non-constant: `+3.644` to `+8.437` bits at `r = 39` (`n = 101`, median `+8.385`), `+3.611` to `+8.242` at `r = 40` (`n = 32`, median `+3.632`, flipping `6/32` across 128), and `+3.548` to `+8.190` at `r = 64` (`n = 32`, median `+3.569`, flipping `2/32`). No ties occurred at any threshold.

</details>

### D4 · Where must two messages differ? · [preregistered](DEFENSE.md)

Two distinct byte strings of length 0–135 **always have different 1,600-bit states** after the same rounds. If their six-round SHA3-256 digests agree, at least one of the **21 unreturned lanes** must differ. These include 13 unused rate lanes and eight capacity lanes. We cannot say which group contains the difference.

The baseline distinguishes padded inputs. The new rule covers every common list of round constants, including the empty list; even the first round `[1]` separates the rules. [Lean checks the actual round](proofs/Permutation.lean) on all 25-lane inputs. The key step is θ: if two outputs agree, the column parity differences satisfy a recurrence. Doubling its offsets six times removes the bit rotation. Only the all-zero solution fits the five columns. The [cover](proofs/Frontier.lean) also checks padding, lane loading and output serialization. This verifies a known permutation property for this implementation. It leaves digest-only collisions possible.

**Controls.** For lengths 0, 1, 7, 8, 9, 134 and 135 (byte *i* = 29*i* + 6 modulo 256), an independent forward-coordinate calculation matched all 25 lanes after 0, 1, 6 and 24 rounds. All seven full digests matched Python `hashlib.sha3_256`. The original 135-byte ramp still passes. Digest checks caught a dropped suffix at length 135, a repeated lane in θ and a three-lane output.

<details>
<summary>Cycle 50 · public HashSmash score audit (separate from the proofs)</summary>

The [Yukon snapshot](https://www.yukon.org/hashsmash) loaded SHA-256 results only. These are **third-party estimates** for complete messages, standard IV and the full digest. Scores are log₂(T × max(1, memory / 1 MiB)). Gate methods count complete-hash equivalents; scalar counts target compressions. Read each method separately. All listed minima were unique, with no human decision recorded. No score tied its threshold.

| Prefix | Strict test | Active addressed-memory v3 | Historical evidence |
|---|---:|---|---|
| SHA-256/39 | <85 | 0/18 · Jbenisek 86.319974926945 | None below 85; gate v2 minimum 85.617311313496 |
| SHA-256/40 | <128 | No scored row | Scalar 31/32 below; separate historical ledger 25/32 below |
| SHA3-256/6 | <103 | Results unavailable | Registered target; page still loading |
| BLAKE3/3 | <128 | Results unavailable | Only rounds 1 and 2 listed |

**Six of the same 32 submissions change sides at 40 steps.** Scalar leader soispoke scored 123.89689 on scalar and 132.138471193745 on the ledger. Ledger leader sraiw scored 123.90708 and 127.518298621423 respectively. Match by submission ID and candidate digest. The ledger rows have `separateScoreEvidence`; neither historical tally establishes a v3 result. Exploratory AI review (`plausible_not_refuted`) is weaker than independent verification. Missing scores and birthday references count as neither successes nor failures.

Snapshot SHA-256 `f47ffae0aa29f20fe5ed83d0029874431ca97cdb880eec5b30e23a87e65b0133`. Validity version `4512a8c2`. Count valid score pairs once per submission and evaluation. Evaluation / submission ID prefixes: v3 `b9ede571/cb7dbbec`; gate v2 `2f2e67fd/94f9cddb` (39), separate ledger `2f2e67fd/de42b4cc` (40); scalar `2db94367/34626b42` (40), plus two 40-step rows under `4512a8c2`.

</details>

### D3 · What does W1 hide? · [preregistered](DEFENSE.md)

BLAKE3 pairs 512 final state bits and publishes the XOR of each pair. **Count untouched pairs, not missing bits.** Given the output and any subset of state bits, either an observed pair contradicts the output, or exactly `2^u` abstract states fit, where `u` counts pairs with neither bit known. Lean proves one completion per assignment to those pairs, for any width.

| 128 state bits known | Untouched pairs | Compatible states if consistent |
|---|---:|---:|
| Both bits of 64 pairs | 192 | 2¹⁹² |
| One bit of 128 pairs | 128 | 2¹²⁸ |

This clarifies the [W1 wrapper rule](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html#requirements). With the digest alone, the fold leaves 256 free bits. The round function and valid inputs can constrain them further. Counting states says nothing by itself about their probabilities.

**What transfers to real messages?** For equal digests, both members of every pair must agree on whether they changed. D3 checks this through byte serialization. It covers the prior unchanged-word versus changed-word test and rejects even one known disagreement with the other 510 observations missing. Passing only establishes consistency with the fold.

### D2 · [preregistered](DEFENSE.md) → strict gain over D1

**What can a reviewer conclude from a partial record?** Compare any two distinct 512-bit blocks at the same steps. A match means equality of the entire working state. State 0 is the common input. Mark each checkpoint **match**, **different** or **unknown**.

1. Fill every interval between known matches at most eight steps apart with matches. One pass suffices.
2. Reject if this contradicts a known difference, or if the filled record matches at *i*, *i+8* and *i+16* for any *i* (D1).
3. Otherwise stop: assigning all remaining unknowns to **different** satisfies both rules. This is an abstract completion, not evidence that any messages realize it.

For example, two matches with a difference between them are inconsistent at distance **8**. At distance **9**, those observations alone pass. Matching endpoints of a long computation still tell us too little. The archived 24-step raw compression example checks this distinction.

**Why this works.** Matching endpoints up to eight steps apart force identical schedule words in between, hence identical intervening states. Sixteen consecutive identical words determine the entire block. Lean proves the trace implication, completeness for these two rules only, and strict inclusion on D1’s original 24-checkpoint domain. `match, different, match` followed by differences separates D2 from D1.

**Independent count.** Of 16,777,216 complete 24-position patterns, D1 leaves 5,764,801; D2 leaves **3,787**. These count descriptions, not probabilities or attacks. Surviving runs of matches have length at most 16, with at least eight differences between runs. For zero through three runs the counts are 1, 264, 3,060 and 462. For two or three runs, reserve eight differences per gap, then distribute the remaining positions among positive runs and nonnegative gaps and margins: `C(32−7r, 2r)`. These counts were also checked by exhaustive enumeration outside Lean.

### Send us one cover

1. Pin the [shared target](proofs/Spec.lean), rounds and universe. Ordinary means distinct complete messages with equal full digests. These fixed-IV targets accept one block only (64/55/135 bytes maximum for BLAKE3/SHA-256/SHA3-256).
2. State the restrictions, bound and units. Compare concrete pairs, trail feasibility, single-trail weight and component properties separately unless a checked implication connects them. A trail weight is not a work factor.
3. Prove `Gain`: exclude the claimed cases, include all prior exclusions on that track, and exhibit a new case. Combine incomparable results by union; retain both when neither subsumes the other. State coverage, a relevant control, and what escapes. A timeout proves nothing.

[Register](DEFENSE.md) before testing. Run `./verify_all.sh --board` on the reviewed checkout with Lean 4.34.1. Inspect the `cover` for your target and its axioms. Known-answer tests check implementation consistency. A DRAT proof needs a checked link from the stated cases to its formula. Review unfamiliar submissions in isolation. Board gains are relative to this archive, not priority claims.

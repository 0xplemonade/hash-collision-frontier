# Defensive Pareto board

**What can we rule out that we couldn't before?** Compare with the registered baseline, not with a theorem count. No admitted result here gives a lower bound on the work to find an ordinary collision.

| Target | Strongest admitted exclusion | Still open |
|---|---|---|
| SHA-256, 39 or 40 steps | [D2: partial checkpoint records](proofs/Frontier.lean) · structural | Which remaining patterns occur? |
| BLAKE3, 3 rounds | [D3: partial final states](proofs/Frontier.lean) · exact for XOR folding | Reachability from messages |
| SHA3-256, 6 rounds | [D4: full-state equality](proofs/Frontier.lean) · every checkpoint | Ordinary collision cost |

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

# Defensive Pareto board

**What can we rule out that we couldn't before?** Compare with the registered baseline, not with a theorem count. No admitted result here gives a lower bound on the work to find an ordinary collision.

| Target | Strongest admitted exclusion | Still open |
|---|---|---|
| SHA-256, 39 or 40 steps | [D2: partial checkpoint records](proofs/Frontier.lean) · structural | Which remaining patterns occur? |
| BLAKE3, 3 rounds | [D3: partial final states](proofs/Frontier.lean) · exact for XOR folding | Reachability from messages |
| SHA3-256, 6 rounds | No qualifying cover yet | Ordinary collision cost |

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

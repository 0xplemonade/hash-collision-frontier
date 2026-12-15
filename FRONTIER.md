# Defensive Pareto board

**What can we rule out that we couldn't before?** Compare with the registered baseline, not with a theorem count. No admitted result here gives a lower bound on the work to find an ordinary collision.

| Target | Strongest admitted exclusion | Still open |
|---|---|---|
| SHA-256, 39 or 40 steps | [D1: checkpoint patterns](proofs/Frontier.lean) · structural | Endpoints alone |
| BLAKE3, 3 rounds | No qualifying cover yet | Ordinary collision cost |
| SHA3-256, 6 rounds | No qualifying cover yet | Ordinary collision cost |

### D1 · [preregistration](DEFENSE.md) → strict gain

For **any two distinct 512-bit blocks**, mark where their full working states agree. State 0 is the common input. In any 24 consecutive observations:

```text
position   0  1  2  3  4  5  6  7
           8  9 10 11 12 13 14 15
          16 17 18 19 20 21 22 23
```

**Every column must contain a mismatch.** Previously our test rejected 17 consecutive matches. Now even matches at just 0, 8 and 16 suffice. Each eight-step interval between matching states forces eight matching schedule words. Sixteen in sequence determine the block. The proof works at any offset and word width.

Exclusions rise from **576** (128 starting at zero, 64 per later first start) to **11,012,415 of 16,777,216** possible written patterns: seven of eight settings remain per column. This counts descriptions, not messages, probabilities or independent events. The other patterns may also be impossible. Tightness is open. A shorter 24-step raw compression collision checks against the same trace; it illustrates why matching endpoints alone differ from matching checkpoints. No padding or reachability claim for that example.

### Send us one cover

1. Pin the [shared target](proofs/Spec.lean), rounds and universe. Ordinary means distinct complete messages with equal full digests. These fixed-IV targets accept one block only (64/55/135 bytes maximum for BLAKE3/SHA-256/SHA3-256).
2. State the restrictions, bound and units. Compare concrete pairs, trail feasibility, single-trail weight and component properties separately unless a checked implication connects them. A trail weight is not a work factor.
3. Prove `Gain`: exclude the claimed cases, include all prior exclusions on that track, and exhibit a new case. Combine incomparable results by union; retain both when neither subsumes the other. State coverage, a relevant control, and what escapes. A timeout proves nothing.

[Register](DEFENSE.md) before testing. Run `./verify_all.sh --board` on the reviewed checkout with Lean 4.34.1. Inspect `D1.cover` and its axioms. Known-answer tests check implementation consistency. A DRAT proof needs a checked link from the stated cases to its formula. Review unfamiliar submissions in isolation. Board gains are relative to this archive, not priority claims.

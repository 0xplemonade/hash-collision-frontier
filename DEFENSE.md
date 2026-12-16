# Defensive rounds

Register before working on a result. Commit the target, model, baseline, scope, tests and stopping rule. Record the outcome separately on [the board](FRONTIER.md), including failures. A registration is a prediction, never evidence.

## Cycle 52 · D6 · baseline `827ba95`

**TICK: public score audit.** Fetch a fresh static HTTP GET snapshot of public HashSmash (no script execution) and diff unique `(submissionId, evaluationId)` rows against Cycle 51 across all four targets (`SHA-256/39 < 85`, `SHA-256/40 < 128`, `SHA3-256/6 < 103`, `BLAKE3/3 < 128`). Keep scoring policies strictly separated, match only by submission ID and candidate digest (never by remote timestamps), and distinguish active v3, historical ledgers, unlisted tracks and unavailable rows. No search or credit for third-party records.

**TOCK: BLAKE3 final half-round `b3Diag` + fold exclusion.** Prove the all-width, all-rotation dual `blakeG` theorem `blake_G_zero_cd_forces_zero_ab` (fixed `(mx, my)` and equal `(c, d)` at input and output force equal `(a, b)` at input and output) and link `g4` (`UInt32`) to `blakeG` (`BitVec 32`). For every one-block `Spec.blake (r + 1)` collision (specifically `Spec.H3`), analyze the 10-bit word-pair change pattern `(abL_in, cdL_in, abR_in, cdR_in, mL, mR, abL_out, cdL_out, abR_out, cdR_out)` on each fold-coupled diagonal pair `(G_4, G_6)` and `(G_5, G_7)`. Baseline: D3 output fold alone (`abL_out = cdR_out`, `cdL_out = abR_out`, leaving 256 of 1,024 patterns). Predict that combining D3 with determinism, bijectivity, `zero_ab` and `zero_cd` cuts complete patterns from 256 to 146 (and from 64 to 18 when `mL = mR = 0`), is exact for the `(b3Diag + fold)` abstraction via concrete `g4` witnesses, and yields strict `Spec.Gain` over D3 on `Spec.H3` for both `zero_ab` and `zero_cd` separating cases.

**Gate.** Leave `proofs/Spec.lean` untouched and D1–D5 intact. Require `Spec.Gain` over D3, `./verify_all.sh --board`, `leanchecker` replay under Lean 4.34.1, independent Python verification of all 1,024 complete patterns, all 59,049 partial observations, concrete 32-bit `g4` realizations of all 8 surviving fixed-message patterns, a real `Spec.blake 1` colliding message pair control, and semantically rejected Lean faults. Stop with a Lean cover or record the exact gap; no claim about message reachability or collision cost.

## Cycle 51 · D5 · baseline `43a1bee`

**TICK: public score-policy comparability.** Fetch fresh static public HashSmash pages or routes (no script execution) for all four targets with strict thresholds: SHA-256/39 <85, SHA-256/40 <128, SHA3-256/6 <103, BLAKE3/3 <128. Audit exact scoring-policy rules (cost units, memory factor, validity and evaluation IDs), deduplicate by `(submissionId, evaluationId)`, compare cross-policy rows only by submission ID and candidate digest (never by remote timestamps), and separate active v3, historical ledgers, unlisted tracks and unavailable data without pooling incompatible policies. No search or credit for third-party records.

**TOCK: SHA3-256 final-round Row-0 `χ` poset and shared encoding.** Unify the checked byte/word encoding laws shared by D3, D4 and D5 into one reusable module (`proofs/Encoding.lean`) while leaving `proofs/Spec.lean` unchanged. For one-block SHA3-256 (`Spec.H6`, and any positive round count), tie the final round's pre-`χ` Row-0 bits (the `ρ`-rotated main diagonal of `θ` on the penultimate state) and unreturned lane `(4,0)` to serialized digest equality. Baseline: D4 plus `χ` bijectivity alone (`ΔB[0..4] = 0 ↔ ΔA[4] = 0` at each slice). Predict that partial observations of `(ΔB[0..4][z], ΔA[4][z])` are consistent with zero digest difference iff they respect the monotone poset `ΔB[0] ≤ ΔB[2] ≤ ΔB[4] = ΔA[4]` and `ΔB[1] ≤ ΔB[3] ≤ ΔB[4] = ΔA[4]` (10 of 64 complete 6-bit slice pairs), forcing unused rate lane `(4,0)` to differ whenever any main-diagonal bit of `θ(A_5)` differs.

**Gate.** Require `Spec.Gain` over the derived bijectivity baseline (including a witness where `ΔB[4] = 1` already holds, such as `ΔB[0] = 1, ΔB[2] = 0`), completeness for the single-row `χ` step, unchanged D1–D4 covers, `./verify_all.sh --board`, `leanchecker` replay under Lean 4.34.1, independent Python verification of all 729 partial records, 32-state realization counts and real SHA3-256 vectors, plus rejected planted faults. Stop with a Lean cover or record the exact gap. No claim about message reachability or collision cost.

## Cycle 50 · D4 · baseline `732bb4c`

**TICK: public records only.** Compare the HashSmash board's full fixed-IV 256-bit collision scores with strict thresholds: SHA-256/39 <85, SHA-256/40 <128, SHA3-256/6 <103, BLAKE3/3 <128. Record target identity, score convention, record identifiers and evidence level. Distinguish estimates, baselines, ties and unavailable data. No new search or credit for third-party records.

**TOCK: SHA3-256, one block.** Can distinct valid byte messages ever share a full state at a common checkpoint? Baseline: padding distinguishes the absorbed inputs. Predict that separation persists through any common list of rounds. At six rounds require a checked link to the digest: equal digests must leave a difference in the unreturned lanes. Track full-state equality claims, not a bound on digest collision cost. This tests whether the actual specification inherits a known permutation property.

**Gate.** Require strict inclusion over the input-only rule, the existing 135-byte vector, independent padding/round checks and a rejected fault. Stop with a Lean cover or record the exact gap. No assumption that any abstract state is reachable.

## D3 · BLAKE3 output fold and W1 · baseline `47d5e85`

**Question.** What does XOR folding alone guarantee for a reviewer given incomplete observations of the final state? Compare partial records of final-state differences for any two distinct one-block messages with equal `H3` digests. Use the elementary word-support test as a derived baseline: a completely unchanged word opposite a provably changed one rules out equality.

**Prediction.** Even one conflicting pair of bits suffices. Prove strict inclusion on that same domain through the actual digest serialization. For an arbitrary XOR output and partially observed input, prove exactly when a completion exists and how many bits remain free. Apply at zero output difference. Completeness is for the fold alone; claim neither reachability, entropy nor attack cost.

**Stop.** Admit only with a Lean cover, independent small-width count checks, unchanged digest vectors and a negative control. Otherwise report the missing link. No search for collisions.

## D2 · Partial checkpoint records · baseline `835ff28`

**Question.** Given some matching and some differing full states, when do the SHA-2 eight-step uniqueness and 16-word schedule laws suffice to reject the record? Retain D1's entire universe, including the same start and distinct blocks. The observations may leave checkpoints unspecified.

**Prediction.** Fill between known matches at most eight steps apart, once. A forced mismatch conflict or a D1 triple after filling is necessary and sufficient for contradiction under these two rules. Prove soundness on the shared SHA-256 trace and completeness **only for the rules**. On D1's 24-position masks, require `Gain` against D1 itself. Use matches at 0 and 2 with a mismatch at 1 as the strictness test.

**Controls and stop.** Check both sides of the eight-step cutoff, an actual shorter compression record, and independent mask counts. Reject any regression in D1. Stop with a kernel-checked cover or log no gain. No collision search or security-bit estimate.

## D1 · SHA-2 checkpoint coverage · baseline `3af934d`

**Question.** Can a reviewer rule out entire classes of internal equality patterns for distinct blocks without trusting a search program? Use every pair of distinct 16-word blocks, every common starting state and every 24 consecutive checkpoints (state 0 is the input). Assume only the published SHA-2 step and expansion shapes; quantify over word size and mixing functions. Include SHA-256 at 39 and 40 steps. This is a structural condition, with no conversion to bits of attack cost.

**Before.** The archive proves 16 consecutive matching schedule words force equality of the blocks. Apply that test to 17 consecutive matching full states. Use this derived benchmark baseline, not a claim about all prior literature.

**Prediction.** Matching the full states at i, i+8 and i+16 alone is impossible. Prove that this test includes the entire baseline and strictly more patterns. Show the number of independent positions it constrains per window. Check against an existing shorter compression collision as a relevance control. Distinguish a mask outside the old test from a realizable pair.

**Stop.** One kernel-checked cover tied to the shared definitions with an explicit strictness witness, or report no advance. Reject an empty gain or an admitted proof. Leave tightness open unless a matching boundary example checks. No solver runs or new collision searches.

# Defensive rounds

Register before working on a result. Commit the target, model, baseline, scope, tests and stopping rule. Record the outcome separately on [the board](FRONTIER.md), including failures. A registration is a prediction, never evidence.

## D1 · SHA-2 checkpoint coverage · baseline `3af934d`

**Question.** Can a reviewer rule out entire classes of internal equality patterns for distinct blocks without trusting a search program? Use every pair of distinct 16-word blocks, every common starting state and every 24 consecutive checkpoints (state 0 is the input). Assume only the published SHA-2 step and expansion shapes; quantify over word size and mixing functions. Include SHA-256 at 39 and 40 steps. This is a structural condition, with no conversion to bits of attack cost.

**Before.** The archive proves 16 consecutive matching schedule words force equality of the blocks. Apply that test to 17 consecutive matching full states. Use this derived benchmark baseline, not a claim about all prior literature.

**Prediction.** Matching the full states at i, i+8 and i+16 alone is impossible. Prove that this test includes the entire baseline and strictly more patterns. Show the number of independent positions it constrains per window. Check against an existing shorter compression collision as a relevance control. Distinguish a mask outside the old test from a realizable pair.

**Stop.** One kernel-checked cover tied to the shared definitions with an explicit strictness witness, or report no advance. Reject an empty gain or an admitted proof. Leave tightness open unless a matching boundary example checks. No solver runs or new collision searches.

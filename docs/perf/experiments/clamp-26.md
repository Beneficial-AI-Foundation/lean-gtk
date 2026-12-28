# Experiment 26.12 — the clamp to alpha in the fast rows

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.7,
issue #61 point 1.

**Verdict: PENDING.** The ten paired rounds have not been made.

## Prediction before measurement

Written before any build or run of a changed binary.

**What I knew.** [page-26.md](page-26.md) (row 26.11) timed `S10.scale2` with generated C that was edited by hand so
that `clampTo` was inline: 17.52 ms fell to 8.33 ms, on a loaded machine. So this is not a blind prediction. §5.7 of
the plan, written before that, expected 25 to 45 % less for `S10.move` and `S10.scale2`.

**Mechanism.** `Surface.clampTo` has no `@[inline]`, so the loop over an image row calls it three times a pixel.
Inlined it is a compare and a select on bytes that are loaded already.

| Scene | Arm A against the baseline |
|---|---|
| S10.move, S10.scale2, S10.pinch | 40 to 55 % less |
| S10.bgra | 30 to 45 % less: the conversion, about 3 to 4 ms, does not change |
| S4 | 5 to 25 % less. Weak: a scroll copies most of the page and draws only a strip |
| all others | within 2 % |

- **Primary metric:** `S10.move.p95.ms`. The other `S10` scenes are secondary.
- **Arm B** (no clamp for an opaque pixel): I expect it not to be needed. After A the clamp is three compares and
  selects without a branch, and B adds a branch on alpha that `put` makes anyway. If it is tried: 0 to 10 % of the
  smaller frame.
- **Schedule:** ten interleaved paired rounds over all scenes, fixed in advance, with the default frame counts.

# Experiment 26.13 — image rows that are copies

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.8,
issue #61 point 2.

**Verdict: PENDING.** The ten paired rounds have not been made.

## Prediction before measurement

Written before any build or run of a changed binary.

**What I knew.** The baseline is the code with row 26.12. Its first runs (load about 6, not data) gave 7.6 ms for
`S10.move`, 7.8 ms for `S10.scale2` and `S10.pinch`, 11.4 ms for `S10.bgra`. A frame of the same size that `PageShift`
takes costs about 1.2 ms ([page-26.md](page-26.md)), so nearly all of the 7.6 ms is the loop over pixels.

**Arm A.** One source column for every device column (`step = divisor`), and a source run that was tested to be opaque:
the device run is one `ByteArray.copySlice`. The test is a pass over the alpha bytes of the run. The pixel loop is
replaced by two passes over 13.8 kB that is in the cache for the second one.

**Arm B, on top of A.** The row above was drawn by this call, has the same source row, and the source run was tested to
be opaque: the device run is copied from the row above. The columns are the same for all rows of a call.

| Scene | A against the baseline | A and B against the baseline |
|---|---|---|
| S10.move | 60 to 80 % less | as A |
| S10.bgra | 40 to 55 % less: the conversion stays | as A |
| S10.scale2 | within 3 % | 40 to 48 % less: every second row is copied |
| S10.pinch | within 3 % | 40 to 48 % less |
| S4 | within 5 % | 0 to 10 % less: a scroll draws only a strip |
| all others | within 2 % | within 2 % |

- The plan expects no change for `S10.pinch`, because the scale is no whole number. I expect the gain of `S10.scale2`:
  the copy needs the same source *row*, not a whole scale, and at 2.003 nearly every second row has it.
- **Primary metric:** `S10.move.p95.ms` for A, `S10.scale2.p95.ms` for B.
- **Schedule:** ten interleaved paired rounds over all scenes, fixed in advance, with the default frame counts.

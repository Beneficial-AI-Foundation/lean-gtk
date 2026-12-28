# Experiment 26.17 — a plain vertical scroll of one page

Follow the [experiment protocol](../protocol.md). Finding F10 of [page-26.md](page-26.md).

**Verdict: PENDING.**

## Prediction before measurement

Written before any build of a changed binary. I had seen one run of the new scene with the baseline: 40 frames, median
2.2 ms, load 3.3, not data.

**What I knew.**

- `PageShift.detect` misses a page whose drawing is a bare clip, so every frame of `S10.scroll` is drawn in full.
- The 17 ms to 1.3 ms in [page-26.md](page-26.md) no longer applies. Since rows 26.12 and 26.13 a full draw is three
  passes over 27 MB: fill the background, test the image rows for opacity, copy them. The profile in
  [rowcopy-26.md](rowcopy-26.md) gave them 55, 29 and 43 samples.
- A detected scroll is not one pass but two. `Scroll.shift` calls `copySlice` with one array as source and destination.
  The old front is still referenced, so the runtime first copies the whole array, then moves the overlap inside it.
  The strip of 24 rows is about 1 % of a full draw.

**Mechanism.** The scroll saves the test and replaces the fill by a move of the same size: about 86 instead of 127
samples.

| Scene | Expected change |
|---|---|
| S10.scroll | 20 to 40 % less |
| S10.move, S10.scale2, S10.pinch, S10.bgra | within 2 %: the move by (7, 24) or the new scale is refused by the geometry, before any image is compared |
| S4 | within 2 %: taken before, with the same answer |
| all others | within 2 % |

- **What could spoil it:** both passes of the scroll write memory, and the test only reads. If writing costs much more
  than reading, the gain is near the lower end or below it.
- **Primary metric:** `S10.scroll.p95.ms`.
- **Schedule:** ten interleaved paired rounds over all scenes, fixed in advance, with the default frame counts.

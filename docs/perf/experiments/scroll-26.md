# Experiment 26.17 — a plain vertical scroll of one page

Follow the [experiment protocol](../protocol.md). Finding F10 of [page-26.md](page-26.md).

**Verdict: PENDING.** The ten paired rounds have not been made. Every time below comes from first runs on a loaded
machine and is not data. The change is in the code, because they show a gain there: `S10.scroll` takes about 40 % less.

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

## The change

| Arm | Commit | Change |
|---|---|---|
| baseline | `f351627` | the scene `S10.scroll` |
| scroll | `5546491` | `PageShift.detect` takes a bare page |

- `bare?` matches the whole shape `clip root (container [clip widget (clip r (transform m (image …)))])`. If both
  outer clips cover the view, the list of pages is the inner clip alone. Everything else goes to `pages?`, which is
  unchanged.
- **Nothing that was taken is lost.** The risk was a list whose page lies directly in the root clip,
  `clip root (container [clip page (transform m (image …))])`: a case for any `clip widget d` would take the page for a
  widget clip. `bare?` asks for a second clip inside, so it does not match. The private lemma `detect_of_pages` says it
  for all lists: a shift found with `pages?` alone is found by `detect`, with the same answer.
- **Cost for frames that are not taken.** The shape is matched on constructors, and the four edges of the two clips are
  compared. `pair` is unchanged: it compares the image last, and equal arrays at the same address are not read.
- Vertical moves only. `App/Fast/Scroll.lean` did not need a change.

## Reproduction

- Toolchain Lean 4.36.0 with the project's flags. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. No core pinning.
- The arms are neighbouring commits, as in 19.9.

| Binary | Commit | SHA-256 |
|---|---|---|
| bench-base | `f351627` | `dcc7dd4b9be21ce8bd611c797ec9890e40b4ad72ed71985f14afc5f50b118f18` |
| bench-scroll | `5546491` | `fbaf66b88d04f64944cac678dbfb4ca268076ef2d9fbe3beba698ac1bfc7cadc` |

```sh
# For each arm: git switch --detach COMMIT && lake build bench && cp .lake/build/bin/bench BIN/bench-ARM
scripts/bench.sh --reference BIN/bench-base --candidate BIN/bench-scroll --rounds 10 --out .lake/scroll-26
scripts/perf-gate.sh --pairs .lake/scroll-26/pairs.csv
cp .lake/scroll-26/pairs.csv docs/perf/experiments/scroll-26.csv
```

A paired run writes its report into the `--out` directory and does not touch `docs/perf/baseline.md`. Binaries built
before `f351627` do not know `S10.scroll`. A run with such a binary needs the `scripts/bench.py` of its own commit.

## Measurements

**Ten paired rounds over all scenes: PENDING.** `scroll-26.csv` does not exist until they are made.

| Metric | Baseline | Scroll | Change |
|---|---:|---:|---:|
| S10.scroll.p95.ms | pending | pending | pending |
| S10.move.p95.ms | pending | pending | pending |
| S4.p95.ms | pending | pending | pending |
| all other scenes | pending | pending | pending |

**First run, not data.** Five interleaved rounds of 20 frames (S1: 10), one-minute load 7.3 at the start and 5.2 at the
end. Median of the round medians and of the round p95, in ms:

| Scene | Baseline, median | Scroll, median | Baseline, p95 | Scroll, p95 |
|---|---:|---:|---:|---:|
| S10.scroll | 1.83 | 1.07 | 1.95 | 1.16 |
| S10.move | 1.89 | 1.88 | 2.10 | 2.06 |
| S10.scale2 | 5.12 | 5.13 | 5.31 | 5.24 |
| S10.pinch | 5.10 | 5.08 | 5.28 | 5.26 |
| S10.bgra | 5.12 | 5.12 | 5.27 | 5.36 |
| S4 | 0.80 | 0.80 | 0.90 | 0.89 |
| S3 | 0.42 | 0.42 | 0.46 | 0.47 |
| S1 | 1.70 | 1.69 | 2.25 | 2.26 |

- Against the prediction: `S10.scroll` is at the good end (41 % less, predicted 20 to 40 %). The other medians differ by
  less than 2 %.
- No profile was made.

## Correctness

- `Proofs.page_shift_overlap` and `Proofs.page_shift_frame` (R-7, P-1, P-3) keep their text. They depend on `propext`,
  `Classical.choice` and `Quot.sound` only.
- `graphics.pageShift` has six new checks: the shape that a real view compiles to; bare and wrapped pages moved by nine
  vectors, among them (0, ±24), (7, 24), (0, 0) and more than the view; the frame after a shift against a fresh frame,
  byte for byte, also where the page leaves the strip open; stale inputs and widget clips that do not cover the view;
  six shapes that were taken before; a page that is wrapped in one frame only.
- The check of the shapes taken before passes with the old detector too. The four checks that need the change fail there.

# Record 26.11 — one moved page on a large target

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.6,
issue #61. This record changes no fast path. It adds the scenes `S10.*`, which rows 26.12 to 26.14 use, and answers
two questions of §3.3 of the plan.

**Status: measured on 2026-12-28.** The ten rounds and the second profile were made on a quiet machine. The two answers were first
given from runs on a loaded one, which are kept below and marked.

**Answers.**

- F10: `PageShift.detect` misses the plain scroll because the drawing of the page is not a container. It then compares
  the clip of the widget, which stands still, finds `dy = 0`, and the condition `dy ≠ 0` fails.
- F11: the division has about 7 % of the `S10.scale2` frame. The call of `clampTo` has about half.

## The scenes

Target 3456×1956, one opaque page image under a clip, headless runtime. One sample is one `Runtime.step`. One changed
frame is discarded after setup. The metric is the p95 of the frame, as for S4. There is no target (D8).

| Scene | Work |
|---|---|
| `S10.move` | page of 4200×2960 at 1:1, moved by (7, 24) pixels a frame, back after 16 frames |
| `S10.scale2` | page of 2100×1480 at scale 2, moved the same way |
| `S10.pinch` | the same page at a fixed offset, scale 2 + 0.003 a frame |
| `S10.bgra` | `S10.move`, and the changed rows converted by `Mac.Surfaces.rows` inside the sample |

- Outside the clock, each frame is checked: the damage is the whole target, and 63 screen pixels are those of the page.
  `S10.bgra` also compares one converted pixel in 61.
- The pages are smaller than in the scratch scene of the plan (5000×6000 and 2500×3000), to save memory. They still
  cover the target at every offset. A process needs 80 to 150 MB.
- `S10.bgra` calls the function of the macOS backend itself. The generated `Backend/Mac/Surfaces.c` calls
  `LeanGtk.Transfer.rectBytes`, the fast version. The copy into a surface is not in the sample.

## Reproduction

- Commit: the one that adds this file, on top of `6d3fc6f`. Lean 4.36.0 with the project's flags.
- Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. No core pinning.

```sh
lake build bench
scripts/bench.sh --rounds 10 --out .lake/page-26 --report .lake/page-26/report.md
{ head -1 .lake/page-26/raw.csv; grep ',S10\.' .lake/page-26/raw.csv; } > docs/perf/experiments/page-26.csv
# Afterwards, never at the same time as the timing:
scripts/profile.sh --scene S10.move --scene S10.scale2 --scene S10.pinch --scene S10.bgra \
  --frames S10.move=400 --frames S10.scale2=400 --frames S10.pinch=400 --frames S10.bgra=400 --out .lake/page-26/profile.md
```

## Measurements

**Ten rounds on a quiet machine**, 20 frames a round, one-minute load 0.6 to 2.3. They are the baseline arm of
[experiment 26.12](clamp-26.md), whose binary has the code of this row (b3dce83, SHA-256 `089e54b1…`). Observations:
[`page-26.csv`](page-26.csv). A second run of the same binary is in [phase26.md](../phase26.md).

| Metric | Median of ten rounds [95 % interval] |
|---|---|
| S10.move.p95.ms | 15.939 [15.243, 16.733] |
| S10.scale2.p95.ms | 15.820 [15.252, 17.487] |
| S10.pinch.p95.ms | 15.876 [15.324, 16.356] |
| S10.bgra.p95.ms | 19.016 [18.352, 19.674] |

**First run, not data.** One round of 20 frames a scene, one-minute load 9 to 12, little free memory:

| Scene | Frame, median / p95 (ms) |
|---|---|
| S10.move | 22.8 / 24.5 |
| S10.scale2 | 21.0 / 2903 |
| S10.pinch | 20.7 / 22.9 |
| S10.bgra | 26.6 / 26.9 |

The p95 of `S10.scale2` is a stall of that run, not work of the scene. I did not look for its cause. A round of one
frame a scene, with a load of 5.4, gave 18.1, 17.1, 16.8 and 21.5 ms.

**Profile, first pass** (`scripts/profile.sh`, 100 frames a scene, 50 ms between stops, load 6.5). One thread works.
Setup is in the samples. The function named is the innermost one:

| Scene | Samples of the working thread | in `Surface.clampTo` | in the image loop itself |
|---|---:|---:|---:|
| S10.move | 49 | 18 | 14 |
| S10.scale2 | 38 | 14 | 17 |
| S10.pinch | 37 | 19 | 12 |

**Profile on the quiet machine**, 400 frames a scene, the same binary. Ranked functions:
[phase26-profiles.md](../phase26-profiles.md). Setup is in the samples.

| Scene | Samples of the working thread | in `Surface.clampTo` | in the image loop itself |
|---|---:|---:|---:|
| S10.move | 136 | 88 | 31 |
| S10.scale2 | 127 | 69 | 48 |
| S10.pinch | 121 | 66 | 44 |
| S10.bgra | 189 | 61 | 60 |

## F10: why the plain scroll is not taken

**The condition** (`LeanGtk/Graphics/Fast/PageShift.lean`). `detect` first takes the list of pages out of the display
list, with `pages?`. A custom drawing is compiled to

```
clip root (container [clip widget (DRAWING)])
```

- The first case of `pages?` opens both clips, but only if `DRAWING` is itself `.container ds`. S4 draws a container of
  four pages, so it is taken.
- Here `DRAWING` is `.clip frame (.transform …)`. The second case applies: it opens the root clip only, and the one
  "page" is `clip widget (…)`.
- `guess` takes the displacement from the first clip of both lists. That is the clip of the widget, which does not
  move: `dy = b.y0 - a.y0 = 0`.
- `detect` asks for `dy ≠ 0 ∧ dy.natAbs < view.height.toNat ∧ pairs dy as bs`. **The first part fails**, and the
  answer is `none`.

**Checked by experiment.** A small program (view 300×200, page 900×1000) with the same drawing, bare and inside
`.container [ … ]`:

| Drawing | Moved by | `detect` |
|---|---|---|
| bare | (0, 24) | none |
| in a container | (0, 24) | some −24 |
| in a container | (7, 24) | none |

**What it costs.** `S10.move` changed in a scratch copy to move by (0, 24), three runs of 20 frames, load 6:

| Drawing | Frame, median (ms) |
|---|---|
| bare | 16.8, 17.2, 17.9 |
| in a container | 1.3, 1.2, 1.2 |

**What follows.**

- A program gets the fast scroll today if its drawing is a container.
- A third case in `pages?`, for `clip root (container [clip widget d])` with both clips covering the view, would give
  `[d]` and take the bare drawing. It needs its line in `pages_eq`. Not built here, and not in 26.13 (D9).
- That helps a vertical scroll only. A move by (7, 24) is refused also in a container: `pair` asks for the same
  `x0`, `x1` and `e` in both frames. So it would not change any of the four scenes.

## F11: the share of the division

`ImageRow.step` compiles to one `udiv` a pixel. The compiler does not remove it, because the divisor is an argument.

**Method.** Four binaries that differ only in the object file of `ImageRow`. Each was linked from an edited copy of the
generated C, outside the repository. "Shift" replaces `u / d` by `u >> 2`, which is equal here because `d = 4` at scale
2. "Clamp" makes `clampTo` an inline function. The pixel checks of the scene passed in all four. Ten interleaved
rounds of `S10.scale2` with 20 frames, load 5.4 to 5.6, median of a round:

| Binary | Median of rounds (ms) | Paired difference to "as built" (ms) |
|---|---:|---:|
| as built | 17.52 | |
| shift | 16.18 | −1.27 |
| clamp | 8.33 | −8.65 |
| clamp and shift | 8.03 | −9.19 |

- **The division has about 7 % of the frame** (1.27 of 17.52 ms).
- Once the clamp is inlined, the shift saves 0.43 ms more, about 5 % of the smaller frame.
- Inlining the clamp takes about half of the frame. This is C that was edited by hand, so it is a hint for 26.12 and
  not its result.
- Samples of the program counter agree: 8 of 141 samples of the working thread (6 %) were at the first load after the
  division. This is weak evidence, because the samples gather at a few instructions.

**The divisor is not 1 for a page at 1:1.** The grid is computed from the centres of the pixels. Read with `gdb` at the
first call of the loop:

| Scene | step | divisor | start at column 0 |
|---|---:|---:|---:|
| S10.move | 2 | 2 | 1201 |
| S10.scale2 and S10.pinch, first frame | 2 | 4 | 1201 |

So F11 is not quite right where it says that `d = 1`. That holds only for an image without a transform
(`ImageRow.identity`). Row 26.13 has to test `step = divisor`, as its text says, and not compare with `identity`.

## Verdict

No fast path changed, so there is nothing to admit. For the next rows:

- 26.12: the clamp is the largest single cost of these scenes.
- 26.13: a special case for the division alone is worth little. A copy of whole rows removes it with the rest.
- F10 is a small change of the detection with a large gain for a vertical scroll. It needs its own row.

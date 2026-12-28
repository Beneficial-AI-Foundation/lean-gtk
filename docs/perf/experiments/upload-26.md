# Experiment 26.14 — the byte order of the upload

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.9,
issue #61 point 3.

**Verdict: arm A admitted, with a small gain.** `S10.bgra` takes 5 % less time in the ten rounds and 3.5 % less in the forty rounds
of the second stage, where 3 to 6 % were predicted. No other scene is worse by more than 2 % once it is measured closely (see
Measurements). How these rounds are judged was written into the ledger before they
were made (Decisions, 2026-12-28).

- **Arm A**, two pixels a round for `.bgra`, is in the code: `S10.bgra` takes about 5 % less there.
- **Arm B**, a scratch array for the converted rows, was not built: the profile shows nothing for it to save.
- **No bulk loop was found in Lean without `unsafe` or `extern`.** The exchange stays the larger part of the conversion.

## Step 1: the share of the conversion, and where its time goes

Binary: `bench` of the code at `a80f6ed` (SHA-256 `1dfe2a40…25d2`, the same as `bench-B` in
[rowcopy-26.md](rowcopy-26.md)). First runs, not data, load 7 to 12: median 4.9 to 5.0 ms for `S10.bgra` and 1.8 ms for
`S10.move`. The conversion is about 3.2 of 5.0 ms, far above the limit of 10 %.

Profile of `S10.bgra` (`scripts/profile.sh`, 2000 frames, 20 ms between stops, 1335 samples of the working thread, load
14 to 17), only the part inside `Mac.Surfaces.rows`:

| Where | Samples |
|---|---:|
| `PixelFormat.Fast.loop`, the exchange | 320 |
| `memcpy` below `appendRow`, the copy of the row | 104 |
| allocation or page faults | not among the ranked stacks |

100 frames of `S10.bgra` make 8717 minor page faults, 100 frames of `S10.move` make 7121. The difference of 1596 is
about one array of 27 MB in pages of 16 kB (1650). The array of converted rows is touched for the first time once in the
run and not in every frame. **So arm B, a scratch array for the rows, has nothing to gain and is not built.**

## Why the exchange is no bulk loop

- `ByteArray.uset` tests for exclusive ownership and copies the array if it is shared. In the machine code of `loop` a
  pixel is: load the reference count, load two bytes, compare, store two bytes, advance, compare.
- The array after a store is either the old one or a copy, so its address can change in every round. The C compiler can
  neither move the test out of the loop nor join stores of neighbouring pixels.
- `uset`, `set` and `set!` are the only operations of core that store computed bytes in place. They store one byte and
  have the same test. `push` is a call for each byte, `copySlice` a call for each run. No operation of core stores a
  word into a `ByteArray`, so reading words, as `ImageRow.alphas` does, does not help.

A micro bench outside the project (`copySlice` of each row, then the exchange, 1956 rows of 3456 pixels, 60 interleaved
rounds, load about 11, not data). The shapes are Lean code without proofs, compiled with Lean's clang. Median of the
first of two runs in ms:

| Shape | `.bgra` | `.bgrx` |
|---|---:|---:|
| copy of the rows alone | 0.62 | 0.62 |
| **as today**, one pixel a round | 2.74 | 3.20 |
| two pixels a round | **2.52** | 3.33 |
| four pixels a round | 2.60 | 3.42 |
| eight pixels a round | 3.22 | 4.49 |
| sixteen pixels a round | 3.96 | 4.25 |

In an earlier run of the same kind (means of ten passes, load 16) one pixel as a joined word with four stores took about
5.1 ms and today's shape about 3.1. A bulk loop in C, which this row may not use, took about 1.1 with its copy.

## Prediction before measurement

Written after the micro bench and before any build of a changed `bench`.

**Arm A:** for `.bgra` only, two pixels a round: four loads, then four stores. The other formats keep the loop of today,
because no larger round was faster for `.bgrx`.

| Scene | A against the baseline |
|---|---|
| S10.bgra | 3 to 6 % less (0.15 to 0.3 ms) |
| all `.bgrx` scenes | within 2 %: their loop is unchanged |
| all others | within 2 %: they do not convert |

- **Primary metric:** `S10.bgra.p95.ms`.
- **Schedule:** ten interleaved paired rounds over all scenes, fixed in advance, with the default frame counts.

## The arms

| Arm | Commit | Change |
|---|---|---|
| baseline | `a80f6ed` | |
| A | `625d2ae` | `PixelFormat.Fast.pairs` for `.bgra` |
| B | none | not built, see step 1 |

`pairs` runs up to the last even pixel of the row and hands over to `loop`, which takes the pixel that is left.

## Generated code

- `pairs`: a round loads the reference count once, loads four bytes, compares once and stores four bytes. `loop` does
  this with two bytes. No `lean_alloc_ctor` in `PixelFormat.c`.
- `loop`, which all other formats use, has the same 205 machine instructions in both binaries. `appendRow` has a few
  more word operations a row, for the end of the pairs, whatever the format.
- `pairs` is new in `scripts/codegen-hot.txt`.

## Reproduction

- Toolchain Lean 4.36.0 with the project's flags. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. No core pinning.
- The arm is chosen at compile time, so the binaries come from two commits, as in 19.9. The commits between them add
  only this document and tests that `bench` does not contain.

| Binary | Commit | SHA-256 |
|---|---|---|
| bench-base | `a80f6ed` | `1dfe2a40d39f74198cc56059abe63ee1288d026750715746434d5672648e25d2` |
| bench-A | `625d2ae` | `ec23b07465f18b9e3c8c06bb434cc922d8eaf138887657c48263d97725d7e5a1` |

```sh
# For each arm: git switch --detach COMMIT && lake build bench && cp .lake/build/bin/bench BIN/bench-ARM
# The data run:
scripts/bench.sh --reference BIN/bench-base --candidate BIN/bench-A --rounds 10 --out .lake/upload-26
scripts/perf-gate.sh --pairs .lake/upload-26/pairs.csv
cp .lake/upload-26/pairs.csv docs/perf/experiments/upload-26.csv
# Afterwards, never at the same time as the timing:
scripts/profile.sh --reference BIN/bench-base --candidate BIN/bench-A --scene S10.bgra \
  --frames S10.bgra=2000 --interval-ms 20 --out .lake/upload-26/profile.md
```

A paired run writes its report into the `--out` directory and does not touch `docs/perf/baseline.md`.

## Measurements

Ten paired rounds, one-minute load below 2 at the start and at most 2.6 during the run. `S1` and `S1.4k` with their
`.bgrx` twins 5 frames, `S3` and `S3.bgrx` 120, `S9` 20 seconds, the others as in the protocol. Each cell is the median of
the rounds with its 95 % interval. A positive change is worse. Observations: [`upload-26.csv`](upload-26.csv).

| Metric | Baseline | A | Change |
|---|---:|---:|---:|
| S1.ms | 1.517 [1.471, 1.637] | 1.522 [1.502, 1.733] | +0.3 % |
| S1.4k.ms | 2.123 [2.078, 2.290] | 2.245 [2.066, 2.438] | +5.8 % (flagged) |
| S2.p95.ms | 0.787 [0.775, 0.801] | 0.794 [0.773, 0.855] | +0.9 % |
| S3.ms | 0.517 [0.347, 0.622] | 0.453 [0.350, 0.629] | -12.5 % |
| S3.jitter.p95.ms | 0.139 [0.094, 0.265] | 0.155 [0.091, 0.197] | +12.2 % (flagged) |
| S4.p95.ms | 0.715 [0.705, 0.730] | 0.721 [0.702, 0.741] | +0.8 % |
| S5.p95.ms | 4.553 [4.393, 4.700] | 4.562 [4.369, 5.354] | +0.2 % |
| S6.fps | 2842.05 [2520.4, 2929.37] | 2849.83 [2799.18, 2906.81] | -0.3 % |
| S7.ms | 1.944 [1.860, 2.041] | 1.940 [1.848, 2.032] | -0.2 % |
| S8.ms | 24.347 [23.554, 26.428] | 24.773 [23.693, 27.712] | +1.8 % |
| idle.frames | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| idle.wakes | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| memory.MiB | 27 [26.547, 27] | 26.75 [26.734, 26.766] | -0.9 % |
| S9.cpu.pct | 0.732 [0.711, 0.745] | 0.719 [0.708, 0.747] | -1.8 % |
| S1.bgrx.ms | 2.072 [2.001, 2.112] | 2.027 [2.003, 2.220] | -2.1 % |
| S1.4k.bgrx.ms | 6.295 [6.041, 6.457] | 6.249 [6.053, 6.933] | -0.7 % |
| S3.bgrx.ms | 0.804 [0.608, 1.009] | 0.686 [0.622, 0.971] | -14.6 % |
| S3.bgrx.jitter.p95.ms | 0.166 [0.097, 0.231] | 0.154 [0.105, 0.184] | -7.7 % |
| S4.bgrx.p95.ms | 1.303 [1.269, 1.330] | 1.309 [1.284, 1.330] | +0.4 % |
| S6.bgrx.fps | 2847.56 [2785.18, 2886.29] | 2857.84 [2796.63, 2908.54] | -0.4 % |
| S10.move.p95.ms | 1.639 [1.583, 1.701] | 1.654 [1.609, 1.676] | +0.9 % |
| S10.scale2.p95.ms | 4.435 [4.411, 4.728] | 4.466 [4.394, 4.627] | +0.7 % |
| S10.pinch.p95.ms | 4.538 [4.392, 4.570] | 4.537 [4.406, 5.105] | -0.0 % |
| S10.bgra.p95.ms | 4.754 [4.633, 4.888] | 4.504 [4.386, 4.639] | -5.3 % |

**Second stage.** The flagged scenes were measured again with three arms in rotating order: the baseline, the change and the
baseline once more. This stage was not planned. It was decided after the ten rounds, because ten rounds with [the same binary
in both arms](same-26.csv) flag scenes as well, and its rule was written down before it ran: more than 2 % worse here and the
change goes.

| Metric | Rounds | Baseline | Change | | Baseline again | |
|---|---:|---:|---:|---:|---:|---:|
| S1.4k.ms | 40 | 2.125 [2.095, 2.142] | 2.150 [2.069, 2.179] | +1.1 % | 2.131 [2.072, 2.159] | +0.3 % |
| S10.bgra.p95.ms | 40 | 4.901 [4.880, 4.974] | 4.730 [4.672, 4.796] | -3.5 % | 4.895 [4.848, 4.999] | -0.1 % |

`S1.4k` converts nothing. `S10.bgra` is here as well because the run with the same binary had moved it by 2.9 %.

**First runs, not data.** Seven interleaved rounds of 20 frames (S1, S1.bgrx: 10, S1.4k.bgrx: 3, S6.bgrx: 100),
one-minute load 10.9 at the start and 7.9 at the end. Median of the round medians of the frame time in ms, lowest and
highest round median in brackets:

| Scene | Baseline | A | Change |
|---|---:|---:|---:|
| S10.bgra | 4.92 [4.72, 5.05] | 4.65 [4.56, 4.75] | −5.4 % |
| S10.move | 1.70 [1.64, 1.79] | 1.68 [1.63, 1.79] | −1.2 % |
| S10.scale2 | 4.66 [4.56, 4.84] | 4.80 [4.53, 5.04] | +3.0 % |
| S10.pinch | 4.69 [4.57, 4.92] | 4.77 [4.56, 5.06] | +1.6 % |
| S1 | 1.63 [1.56, 1.87] | 1.59 [1.55, 1.70] | −2.5 % |
| S1.bgrx | 2.17 [2.09, 2.22] | 2.14 [2.05, 2.56] | −1.5 % |
| S1.4k.bgrx | 9.42 [8.56, 10.86] | 8.84 [7.80, 9.94] | −6.2 % |
| S3.bgrx | 0.64 [0.62, 0.66] | 0.66 [0.62, 0.68] | +2.9 % |
| S4.bgrx | 1.41 [1.33, 1.47] | 1.37 [1.32, 1.42] | −2.3 % |
| S6.bgrx | 0.36 [0.34, 0.37] | 0.36 [0.34, 0.38] | −1.5 % |

- `S10.bgra` is inside the prediction (3 to 6 % less).
- `S10.scale2`, `S10.pinch`, `S10.move` and `S1` convert nothing, and the pixel loop of the `.bgrx` scenes is the same
  machine code. Their changes of −6 to +3 % show how much this machine scatters. The ten rounds have to confirm that no
  scene is more than 2 % slower, above all `S3.bgrx`.
- **The gain is small.** `.bgra` is the format of macOS, Windows, Wayland and X11 windows of depth 32. X11 windows of
  depth 24 take `.bgrx` and gain nothing.

## What would give more

In one run of the micro bench today's shape took about 3.1 ms and a bulk loop in C about 1.1, both with the copy. A bulk
loop needs a native kernel, and no loop at all needs a surface in RGBA order. Both are decisions of the human (D7), and
this row does neither.

## Correctness

- `Proofs.transfer_fast` (P-1, R-10) keeps its text, as do the statements about `Surfaces`. `pairs_eq` proves that
  `pairs` is `loop` for `.bgra`, so the older proof carries over.
- New checks in `graphics.pixelFormat`: rows of 0 to 70 pixels from nine starts behind 0 to 5 older bytes, rectangles
  of every width from 0 to 70 over some of the rows, and a row appended to its own source, each in all formats against
  the reference, with a source that has a second owner and keeps its bytes. In `mac.surfaces`: `rows` for every width
  from 0 to 70 against a loop over bytes.
- All 422 suites pass with every golden unchanged.

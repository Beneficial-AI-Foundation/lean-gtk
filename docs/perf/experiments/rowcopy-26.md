# Experiment 26.13 — image rows that are copies

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.8,
issue #61 point 2.

**Verdict: both arms admitted.** `S10.move` takes 77 % less time, `S10.scale2` 39 % and `S10.pinch` 40 %, `S10.bgra` 54 %. For
`S10.scale2` and `S10.pinch` I had predicted 40 to 48 %. No other scene is worse by more than 2 % once it is measured closely
(see Measurements). How these rounds are judged was written into the ledger before they
were made (Decisions, 2026-12-28).

- **Arm A**, a copy from the image for an opaque row at 1:1: `S10.move` takes about a fifth of the time.
- **Arm B**, a copy of the row above for an opaque row with the same source row: `S10.scale2` and `S10.pinch` take
  about 40 % less.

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

## The arms

| Arm | Commit | Change |
|---|---|---|
| baseline | `444fe7f` | |
| A | `1626824` | copy from the image |
| B | `fd0d327` | A, and copy of the row above |

Both are inside `ImageRow.hits`, which draws the columns of a device row that hit the image. The columns beside them
are clamped to alpha as before.

**What is tested, once per row:**

- *A:* `step = divisor` in x, and every alpha byte of the source run is 255. This is not a comparison with
  `ImageRow.identity`: the page of `S10.move` has step 2 and divisor 2.
- *B:* the row above belongs to this call and to the rectangle, it has the same source row, and every alpha byte of
  the source run is 255. The columns are the same for all rows of a call.
- **The other condition for B, equal destination bytes in both rows, is not used.** Over a translucent source the row
  above also depends on what lay there before. Such a row is drawn.
- If both hold, A is taken: it is one copy, and B is two.

## How the run is tested

Three forms of the pass over the alpha bytes, all in arm A. `S10.move`, three runs of 20 frames each, load 12 to 13,
range of the medians. The last column is a C program with the same loops, compiled with Lean's clang, over the same
bytes: test and copy of all rows, where the copy alone takes 0.94 to 1.02 ms.

| Form | Machine code | S10.move (ms) | Test and copy (ms) |
|---|---|---:|---:|
| ends at `o < stop`, reads alpha | one byte at a time | 3.20 to 3.44 | 2.52 to 2.68 |
| counts pixels, reads alpha | 32 pixels a round, each byte loaded alone | 2.16 to 2.29 | 1.34 to 1.42 |
| **counts pixels, reads whole pixels** | 16 pixels a round, four plain loads | 1.77 to 1.81 | 0.96 to 1.02 |

- With `o < stop` and a step of 4 the compiler cannot rule out that the offset wraps, so it does not know the number
  of rounds. With a count it does.
- **The third form is in the code** (`ImageRow.alphas`). The pass that runs is the copy inlined into
  `ImageRow.solid`. The separate function `alphas` compiles to longer code and is not called from there. In the C
  program it adds nothing that can be measured: it loads the row into the cache, and the copy then finds it there.
- **No cache keyed by image.** The test does show in the profile (29 of about 150 samples of the frame), but the table
  says that the copy would take over that time.

## Generated code

- `ImageRow.c`: `row` has two calls of `lean_byte_array_copy_slice`, one from the image and one from the run that was
  taken out of the row above.
- **B needs two copies.** `copySlice` with one buffer as source and destination holds two references to it, and the
  runtime then copies the whole surface, for every row. So the run is taken out first (`ByteArray.extract`, 13.8 kB).
- No `lean_alloc_ctor` and no `clampTo` in any compiled copy of `SolidRow.loop` in `ImageRow.c`, `SolidRow.c` and
  `Layers.c`, nor in `alphas`.
- `alphas` is new in `scripts/codegen-hot.txt`.

## Reproduction

- Toolchain Lean 4.36.0 with the project's flags. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. No core pinning.
- The arms are chosen at compile time, so they are neighbouring commits, as in 19.9.

| Binary | Commit | SHA-256 |
|---|---|---|
| bench-base | `444fe7f` | `7ace31212ef1f7b02ab04535a26b2731a68c19d5f966e84c37b6605b16be13c3` |
| bench-A | `1626824` | `2fdcfe9e8ff56ec57b1f39df123a2668c405f9045d3fd5eee2fe8192ab7fd564` |
| bench-B | `fd0d327` | `1dfe2a40d39f74198cc56059abe63ee1288d026750715746434d5672648e25d2` |

The baseline has the hash of `bench-A2` in [clamp-26.md](clamp-26.md): the code is the same.

```sh
# For each arm: git switch --detach COMMIT && lake build bench && cp .lake/build/bin/bench BIN/bench-ARM
# The data run: both arms together against the baseline.
scripts/bench.sh --reference BIN/bench-base --candidate BIN/bench-B --rounds 10 --out .lake/rowcopy-26
scripts/perf-gate.sh --pairs .lake/rowcopy-26/pairs.csv
cp .lake/rowcopy-26/pairs.csv docs/perf/experiments/rowcopy-26.csv
# Arm B alone, for its own admission:
scripts/bench.sh --reference BIN/bench-A --candidate BIN/bench-B --rounds 10 --out .lake/rowcopy-26-B
scripts/perf-gate.sh --pairs .lake/rowcopy-26-B/pairs.csv
# Afterwards, never at the same time as the timing:
scripts/profile.sh --reference BIN/bench-base --candidate BIN/bench-B --scene S10.move --scene S10.scale2 \
  --frames S10.move=1500 --frames S10.scale2=500 --out .lake/rowcopy-26/profile.md
```

A paired run writes its report into the `--out` directory and does not touch `docs/perf/baseline.md`.

## Measurements

Ten paired rounds, one-minute load below 2 at the start and at most 2.4 during the run. `S1` and `S1.4k` with their
`.bgrx` twins 5 frames, `S3` and `S3.bgrx` 120, `S9` 20 seconds, the others as in the protocol. Each cell is the median of
the rounds with its 95 % interval. A positive change is worse. Observations: [`rowcopy-26.csv`](rowcopy-26.csv).

| Metric | Baseline | A and B | Change |
|---|---:|---:|---:|
| S1.ms | 1.512 [1.485, 1.854] | 1.532 [1.495, 1.645] | +1.3 % |
| S1.4k.ms | 2.193 [2.099, 2.540] | 2.227 [2.084, 2.519] | +1.6 % |
| S2.p95.ms | 0.808 [0.779, 0.969] | 0.801 [0.777, 1.014] | -0.9 % |
| S3.ms | 0.445 [0.345, 0.625] | 0.431 [0.351, 0.656] | -3.0 % |
| S3.jitter.p95.ms | 0.131 [0.092, 0.191] | 0.111 [0.087, 0.134] | -15.2 % |
| S4.p95.ms | 0.745 [0.716, 0.878] | 0.713 [0.696, 0.753] | -4.3 % |
| S5.p95.ms | 4.579 [4.458, 4.830] | 4.721 [4.517, 4.830] | +3.1 % (flagged) |
| S6.fps | 2834.65 [2787.9, 2889.77] | 2837.22 [2792.37, 2862.99] | -0.1 % |
| S7.ms | 1.981 [1.925, 2.347] | 1.994 [1.940, 2.095] | +0.7 % |
| S8.ms | 24.879 [24.280, 26.821] | 25.424 [24.328, 27.211] | +2.2 % (flagged) |
| idle.frames | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| idle.wakes | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| memory.MiB | 26.734 [26.719, 26.734] | 26.312 [26.297, 26.328] | -1.6 % |
| S9.cpu.pct | 0.723 [0.707, 0.768] | 0.724 [0.698, 0.734] | +0.1 % |
| S1.bgrx.ms | 2.055 [2.019, 2.142] | 2.057 [2.035, 2.128] | +0.1 % |
| S1.4k.bgrx.ms | 6.491 [6.216, 7.007] | 6.230 [6.149, 6.700] | -4.0 % |
| S3.bgrx.ms | 0.664 [0.598, 0.789] | 0.645 [0.595, 0.805] | -2.8 % |
| S3.bgrx.jitter.p95.ms | 0.155 [0.063, 0.176] | 0.145 [0.063, 0.178] | -6.4 % |
| S4.bgrx.p95.ms | 1.337 [1.312, 1.564] | 1.322 [1.303, 1.355] | -1.1 % |
| S6.bgrx.fps | 2852.43 [2822.35, 2888.1] | 2837.21 [2700.03, 2881.84] | +0.5 % |
| S10.move.p95.ms | 7.375 [7.278, 8.749] | 1.661 [1.633, 1.684] | -77.5 % |
| S10.scale2.p95.ms | 7.401 [7.137, 8.729] | 4.488 [4.417, 4.708] | -39.4 % |
| S10.pinch.p95.ms | 7.481 [7.255, 9.118] | 4.500 [4.439, 4.637] | -39.8 % |
| S10.bgra.p95.ms | 10.360 [10.212, 12.428] | 4.765 [4.660, 4.942] | -54.0 % |

**Second stage.** The flagged scenes were measured again with three arms in rotating order: the baseline, the change and the
baseline once more. This stage was not planned. It was decided after the ten rounds, because ten rounds with [the same binary
in both arms](same-26.csv) flag scenes as well, and its rule was written down before it ran: more than 2 % worse here and the
change goes.

| Metric | Rounds | Baseline | Change | | Baseline again | |
|---|---:|---:|---:|---:|---:|---:|
| S5.p95.ms | 40 | 4.628 [4.590, 4.681] | 4.629 [4.595, 4.643] | +0.0 % | 4.617 [4.592, 4.669] | -0.2 % |
| S8.ms | 24 | 25.202 [24.657, 26.515] | 24.797 [24.676, 25.720] | -1.6 % | 24.797 [24.469, 26.567] | -1.6 % |

Both changes are no larger than the difference between the two baselines.

**First runs, not data.** Five interleaved rounds of 20 frames (S1: 10), one-minute load 11.6 at the start and 8.1 at
the end. Median of the round medians, in ms:

| Scene | Baseline | A | B |
|---|---:|---:|---:|
| S10.move | 7.85 | 1.66 | 1.67 |
| S10.scale2 | 7.81 | 7.82 | 4.80 |
| S10.pinch | 7.80 | 7.65 | 4.75 |
| S10.bgra | 10.90 | 5.01 | 4.94 |
| S4 | 0.76 | 0.76 | 0.75 |
| S3 | 0.39 | 0.38 | 0.37 |
| S1 | 1.55 | 1.57 | 1.54 |

- Against the prediction: `S10.move` is at the good end (79 % less). `S10.scale2` and `S10.pinch` are a little below it
  (39 % less, predicted 40 to 48 %). `S10.pinch` does gain, which the plan did not expect.
- **Profile, first pass** (20 ms between stops, load 6 to 11, setup in the samples). In `S10.move` with A the largest
  single part is now the fill of the background under the page (`FastSolid`, 55 samples), then the copy of the rows
  (43) and the test (29). In `S10.scale2` with B the pixel loop still has 77 of about 110 samples: it draws every
  second row.

## Correctness

- `Proofs.image_rows`, `Proofs.solid_rows` and `Proofs.span_render` (P-1) keep their text. They depend on `propext`,
  `Classical.choice` and `Quot.sound` only.
- For B the proof carries one fact from row to row: after the reference has drawn a row, its opaque samples are in the
  buffer (`ImageRow.drawn`). `ImageRow.hits_eq` uses it only where the three conditions were tested.
- `graphics.spansRow` has six new checks: rows that are copies at every edge of the clip and with the image partly
  outside, with seven grids, with one translucent pixel at the first, a middle and the last column and row of the run
  and just beside it; the image drawn over itself; random cases against the reference (seed 1279743051, also run with
  seed 7); literal bytes; the destination in place; an aliased destination unchanged.
- On the code of B: all 422 suites pass with every golden unchanged. `check-codegen.sh` and `check-hygiene.sh` pass.

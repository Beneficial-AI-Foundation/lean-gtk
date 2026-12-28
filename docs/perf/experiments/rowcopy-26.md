# Experiment 26.13 — image rows that are copies

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.8,
issue #61 point 2.

**Verdict: PENDING.** The ten paired rounds have not been made. Every time below comes from first runs on a loaded
machine and is not data. Both arms are in the code, because both show a gain there:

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

**Ten paired rounds over all scenes: PENDING.** `rowcopy-26.csv` does not exist until they are made.

| Metric | Baseline | A and B | Change |
|---|---:|---:|---:|
| S10.move.p95.ms | pending | pending | pending |
| S10.scale2.p95.ms | pending | pending | pending |
| S10.pinch.p95.ms | pending | pending | pending |
| S10.bgra.p95.ms | pending | pending | pending |
| S4.p95.ms | pending | pending | pending |
| all other scenes | pending | pending | pending |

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

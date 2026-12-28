# Experiment 26.14 — the byte order of the upload

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.9,
issue #61 point 3.

**Verdict: PENDING.**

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

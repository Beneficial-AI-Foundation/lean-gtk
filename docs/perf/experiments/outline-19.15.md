# Experiment 19.15 — font outlines without `Rat` normalisation

Follow the [experiment protocol](../protocol.md). Data: [one row per process](outline-19.15.csv).

**Provisional verdict: admit.** S1 falls from 6.21 to 5.85 ms per frame (−7 %), as predicted. The machine was shared with
other builds, so the final trial has to be repeated on a quiet one. What is left in S1 is mostly **sorting inside the path
filler, 39 % of the frame**; three follow-up tasks are proposed below.

## Measured first

`perf` works in the sandbox if `libtinfo` is preloaded (see the end). It gives 10,020 samples with complete stacks for 300
frames of S1, on the control `16b6a61`; 95 % of the process is inside the frame.

A debugger counted every call of `lean_nat_gcd` in a frame of S1:

| Caller | Control | Candidate |
|---|---:|---:|
| all, per frame | 4,498 | 1,078 |
| `midPt`, 570 implied points with 6 calls each | 3,420 (76.0 %) | 0 |
| `Len.toRat` | 424 | 424 |
| `Path.ofRoundedRect` | 160 | 160 |
| `Shape.glyph` | 132 | 132 |
| `ShapedGlyph.placement` | 112 | 112 |

So the 76 % of [19.13](layout-19.13.md) is right as a share of the *calls*. As a share of the *time* it is small:
`lean_nat_gcd` is on the stack in 6.3 % of the frame. The whole of `midPt`, with its allocations, is 5.2 %, and
`contourSegs` 6.6 %.

## Prediction, written before any timing of the candidate

- S1 −5 % (−3 to −7), S1.bgrx −4.5 %, S1.4k −4 %, process CPU of S1 −4 %. S4 and S6, the controls, none.
- 16 rounds, arms alternating, the first scene rotating. Frames per process: S1 20, S1.bgrx 20, S1.4k 12, S4 40, S6 120.

## What changed

Only `Text/Font/Outline.lean`, in the namespace `Sfnt.Glyf.OutlineInt`:

- `half` halves an integer by its parity, so the fraction is in lowest terms without a divisor.
- `contourSegs` walks the contour once with integer points and an output array of the final capacity. The reference
  builds a list of indices and takes a remainder per point.

The code is beside the reference and not in a file of its own: `Font.outline`, the only caller, is compiled in the same
module, where a later `@[csimp]` cannot reach it.

## Correctness

- `LeanGtk.Proofs.OutlineInt.contourSegs_exact` (P-1, T-5): equal to the reference for every contour, with no condition.
  `mid_exact` and `half_exact` are the two steps below it.
- The decoder, its budgets and the checks in `Font.outline` are untouched. `outline_bounds` and `outline_visit` still
  hold as stated.
- `font.outlineInt` compares with a renamed copy of the reference: all 341 contours of up to four points on a small grid,
  random contours of up to 41 points, coincident points, and coordinates beyond 64 bits. It passed with
  the default seed and with seeds 1 to 5 and 20261223. All 377 suites passed, with every golden unchanged.

## Measurements

Control `16b6a61`, candidate this branch. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB, Lean 4.36.0. One-minute load 4.8 to 5.7,
from other projects. The ratio is the median of 16 paired ratios, with the 4th smallest and 4th largest in brackets. Time
is the median frame of a process; CPU is the whole process, start-up included.

| Scene | Frame, control → candidate | Paired ratio | CPU | Paired ratio |
|---|---:|---:|---:|---:|
| S1 | 6.205 → 5.850 ms | 0.932 [0.922, 0.957] | 167.9 → 161.6 ms | 0.951 [0.935, 0.963] |
| S1.bgrx | 7.184 → 6.795 ms | 0.948 [0.934, 0.960] | 201.5 → 193.4 ms | 0.960 [0.945, 0.970] |
| S1.4k | 7.383 → 7.010 ms | 0.954 [0.940, 0.967] | 134.4 → 131.0 ms | 0.978 [0.946, 1.001] |
| S4, control | 1.435 → 1.436 ms | 0.997 [0.990, 1.010] | 251.2 → 251.7 ms | 0.998 [0.988, 1.009] |
| S6, control | 1.269 → 1.254 ms | 0.988 [0.978, 0.995] | 202.9 → 202.1 ms | 0.988 [0.982, 1.006] |

- S6 draws no outlines in a frame, yet reads 1.2 % faster. That is the size of the systematic error to expect here.
- 5.85 ms is below the 6 ms of Plan.md §8.3, but only just, and wave 146 measured 7.3 ms for nearly the same code under
  more load. This is not yet evidence that the target holds; phase 21 decides.

## Where S1 goes now

Shares of the frame, every sample counted once. Candidate, 10,018 samples for S1, about 4,670 for each variant.

| Part | S1 | S1.4k | S1.bgrx |
|---|---:|---:|---:|
| sorting the coverage changes of a pixel row | **20.2 %** | 17.5 % | 18.2 % |
| sorting the crossings of a sample line | **13.7 %** | 12.6 % | 11.8 % |
| sorting the edges of a path | 4.8 % | 3.9 % | 3.6 % |
| coverage runs to mask bytes, freeing the lists | **11.5 %** | 9.5 % | 9.9 % |
| `sweep`, `addSpan` | 8.2 % | 6.7 % | 6.7 % |
| computing the crossings | 6.4 % | 5.3 % | 5.7 % |
| path to edges, for bounds and for drawing | 10.2 % | 8.1 % | 9.0 % |
| stamping, blending, solid fills | 7.2 % | 21.6 % | 6.7 % |
| layout, tree, display list | 6.6 % | 5.5 % | 5.7 % |
| shaping | 6.0 % | 5.0 % | 5.1 % |
| glyph outlines (9.5 % before) | 4.1 % | 3.3 % | 3.4 % |
| pixel conversion | 0 | 0 | 13.3 % |
| other | 1.2 % | 0.9 % | 1.0 % |

The sorted arrays are tiny. One frame sorts 4,664 crossing arrays: 222 are empty, 2,729 have two entries, 1,612 have four,
and the longest has ten. It sorts 1,166 lists of changes, 18 entries on average, 64 at most.

## Proposed tasks

All are in files this task does not own. **The gains are estimates from the shares above, not measurements.**

1. **Rows without a sort** (`Graphics/Fast/Fill.lean`, `rowStep`; 20.2 %). A glyph is a few pixels wide, so a dense row of
   `w + 2` counters is shorter than the list of changes. Use `Raster.rowStep` below a width found by measurement, and the
   sparse one above. Expected −10 to −15 % of S1. Proof: almost none, `rowStep_eq` already says that both are equal.
2. **Crossings without a merge sort** (`crossings` in `Graphics/Fill.lean`, with a twin called from `Sparse.sampleLoop`;
   13.7 %). Return arrays of at most one entry as they are, compare and swap two, insert up to eight, and keep
   `mergeSort` above that. Expected −8 to −11 %. To prove: the result equals `mergeSort`, ties included, which needs that
   a stable sorted permutation is unique. The same function would serve `sortEdges` (4.8 %).
3. **Mask bytes in place** (`scan`, `repeatByte` and `pushRow` in `Graphics/Fast/Fill.lean`; 11.5 %). A run is pushed byte
   by byte, and each row frees its list. Allocate the mask once and store into it. Expected −3 to −5 %, less if the first
   task removes the lists. To prove: the stores equal the pushes, then `pushRow_eq` applies.

The first is the cheapest and should be measured first. Together 1 and 2 would bring S1 to about 4.5 to 5 ms at this load.

In the files of this task nothing of that size is left. Of the 4.1 % for outlines, 2.4 % is the record decoder in
`Text/Font/Glyf.lean` and 1.1 % the new walk.

## To repeat it

Build `bench` at `16b6a61` and on this branch, then

```sh
scripts/bench.sh --reference /tmp/bench-control --candidate /tmp/bench-candidate --rounds 16 --out .lake/outline-19.15
```

The data here came from a small driver that also records the CPU time of each process. The profile:

```sh
export LD_PRELOAD=/lib/aarch64-linux-gnu/libtinfo.so.6   # perf alone fails with "undefined symbol: tgetflag"
perf record -F 4999 -g -e cpu-clock -o s1.data /tmp/bench-candidate S1 300
perf script -i s1.data -F comm,tid,time,ip,sym
```

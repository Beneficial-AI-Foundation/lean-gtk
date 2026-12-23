# Experiment 19.12 — paths to device segments without `Rat` normalisation

Follow the [experiment protocol](../protocol.md). Data: [every frame sample](paths-19.12.csv).

**Provisional verdict: admit.** The conversion from a path to subpixel segments was half of a settings frame and of an
animation frame. It is now about 3 %. Process CPU time falls by 33 % in S1 and 60 % in S6, start-up included. The
machine was heavily loaded, so the final trial has to be repeated on a quiet one.

## Where the greatest common divisors came from

The sampler of [19.7](simd-19.7.md) was run again on the control. For each sample with `lean_nat_gcd` on its stack,
the nearest project function above it was counted. Shares are of the samples inside the frame.

| Caller | S1 (454 samples) | S6 (993) | S2 (266) |
|---|---:|---:|---:|
| any `lean_nat_gcd` | 49.1 % | 59.5 % | 57.5 % |
| in `DPath.ofPath`, computing bounds | 20.0 % | 37.5 % | 41.7 % |
| in `DPath.ofPath`, rasterising | 24.2 % | 11.0 % | 10.9 % |
| `Aff.mul`, glyph placement times identity | 3.1 % | – | – |
| `Path.roundedRect`, `clampRadius` | – | 3.0 % | 2.6 % |
| `Len.toRat`, `Scale.edge`, `roundHalf` and others | 1.8 % | 8.0 % | 2.3 % |

So the cost is not the flattening of curves, which 16.7c worked on, but the step before it. `DPath.ofPath` applies the
affine map in `Rat`: four products and four sums per point, each brought to lowest terms, and `lean_nat_gcd` goes
through GMP even for small numbers. In S1 a frame makes **120,824** calls.

**The same paths are converted again and again.** A debugger script counted the conversions and hashed their inputs:

| Scene, per frame | Conversions | Commands | Different inputs | Already converted in an earlier frame |
|---|---:|---:|---:|---:|
| S1, cold | 124 (56 bounds, 68 raster) | 3,054 | 68 | none: a cold frame has no predecessor |
| S6 | 100, all for bounds; sometimes 100 more to draw | 1,000 | 50 | 50 of 50 |
| S2 | 240 (192 bounds, 48 raster) | 2,400 | 96 | 48 of 96 |
| S7, same settings form | 124 | 3,054 | 68 | 68 of 68 from the third publication on |

The first S6 publication, which is not timed, converts 7,200 times for 50 different inputs.

A cache could drop 45 % of the conversions within S1 and all of them in most S6 frames. It was not built here. With the
new conversion at about 3 % of S1 and S6, its remaining gain on this step is at most that.

## Prediction, written before any timing of the candidate

- S1 −45 %, S1.4k −40 %, S6 1.8 times the frame rate, S1.bgrx −40 %, S1.4k.bgrx −30 %, S6.bgrx as S6.
- S7 −35 %, S2 up to −20 %, S5 up to −10 %, S3 and S4 unchanged. S2, S5 and S7 draw paths too, so they are no true
  controls; S3 and S4 are.
- Ten rounds, arms alternating, the first scene rotating.
- The prediction covers the conversion only. A profile of a first version then showed three more things, changed before
  the paired run: quadratics whose points have different denominators, the product with the identity, and rounded
  rectangles.

## What changed

- `Graphics/Fast/PathInt.lean`: one row of the map over a common denominator, per path; one 64-bit multiply, add and
  round per coordinate. Each row carries the largest numerator and denominator that cannot overflow. Any other point
  takes the `Rat` expression. `m * Aff.id` returns `m`.
- `Graphics/Fast/PathIntRect.lean`: the points of a rounded rectangle share their coordinates, and a radius of 0 needs
  no arithmetic. Lengths become fractions by halving.
- `Graphics/Stroke.lean` imports the second file instead of `Graphics/Flatten.lean`. That one line is the switch: all
  callers of `DisplayList.edges` and `strokePath` reach it, and `@[csimp]` selects the fast versions.

## Correctness

- `LeanGtk.Proofs.PathInt.{ofPath_exact, flattenPath_exact, ofRoundedRect_exact, mulId_exact}` (P-1): equal to the
  reference for all inputs, with no range condition. `rounding_representation` is the reason: rounding does not depend on
  how a fraction is written.
- `graphics.pathInt` compares with renamed copies of the references: random and singular maps, denominators and
  numerators beyond 64 bits, outlines with half-unit midpoints, inverted rectangles, both sides of the limit. It passed
  with the default seed 1279743051 and with seeds 1 to 5 and 20261223.
- All 372 suites passed, with every golden unchanged.
- Generated C: `Graphics/Denote.c` calls `PathInt_flattenPath`, `Graphics/Stroke.c` calls `PathInt_ofPath`;
  `Tree/Fast/Spans.c`, `Graphics/Bounds.c` and `Graphics/Fast/Parallel.c` call `PathInt_mulId` and
  `PathInt_ofRoundedRect`. No caller of the reference `Aff.mul` or `Path.ofRoundedRect` is left outside the modules that
  define them.

## Measurements

Control `06bbce2`, candidate this branch, both built with the project's flags. Linux 7.0.14 aarch64 sandbox, 8 cores,
15 GB, Lean 4.36.0. **One-minute load 21.7 to 30.4**, from other builds. The run took 116 s. Frames per process: S1 3,
S1.4k 2, S6 60, S2 12, S3 20, S4 8, S5 4, S7 2; the `.bgrx` variants as their scenes.

Medians of ten rounds [2nd to 9th value]. Per round: median for S1, S3 and S7, p95 for S2, S4 and S5 (with so few frames
nearly the maximum), frames over total time for S6. The change is the median of the paired changes. CPU is the whole
process in ms, with start-up, font loading and the checks.

| Metric | Control | Candidate | Paired change | CPU | Paired change |
|---|---:|---:|---:|---:|---:|
| S1.ms | 45.37 [28.88, 62.2] | 25.02 [22.35, 29.1] | −44.7 % [−65.4, −10.6] | 132 → 91 | −33.3 % [−39.5, −27.0] |
| S1.4k.ms | 65.14 [39.16, 75.85] | 35.19 [28.67, 39.31] | −47.0 % [−55.9, +11.1] | 113 → 86 | −23.5 % [−34.7, −16.3] |
| S6.fps | 90.52 [78.97, 175.3] | 220.2 [199.1, 424] | +148.7 % [+130.4, +267.1] | 656 → 261 | −60.5 % [−61.6, −58.5] |
| S1.bgrx.ms | 48.29 [29.72, 61.47] | 29.19 [14.6, 31.93] | −49.0 % [−60.4, −15.2] | 141 → 96 | −32.2 % [−40.0, −28.4] |
| S1.4k.bgrx.ms | 90.8 [43.04, 111.4] | 58.53 [52.04, 64.93] | −28.5 % [−51.5, +39.8] | 159 → 129 | −19.7 % [−25.2, −11.9] |
| S6.bgrx.fps | 135.4 [88.31, 168.3] | 268.1 [205.7, 458.4] | +118.0 % [+32.8, +366.6] | 659 → 263 | −60.1 % [−62.9, −58.5] |
| S2.p95.ms | 27.63 [17.6, 36.86] | 9.423 [7.43, 21.42] | −67.1 % [−73.5, −33.0] | 172 → 96 | −45.8 % [−48.4, −43.1] |
| S3.ms | 0.8058 [0.7925, 0.8309] | 0.7974 [0.7762, 0.8225] | −0.9 % [−7.9, +3.8] | 532 → 530 | −0.8 % [−2.9, +2.2] |
| S4.p95.ms | 26.02 [18.46, 38.45] | 21.78 [17.52, 37.53] | −2.4 % [−46.8, +47.4] | 955 → 970 | +1.9 % [−1.0, +3.8] |
| S5.p95.ms | 19.74 [10.08, 25.53] | 15.91 [9.385, 17.95] | −31.2 % [−43.4, +72.7] | 129 → 116 | −11.2 % [−14.8, −3.1] |
| S7.ms | 28.54 [26.57, 66.58] | 26.4 [20.35, 29.92] | −35.3 % [−53.9, −5.3] | 138 → 90 | −31.3 % [−37.0, −24.8] |

- **S1 and S6 confirm the prediction.** S6 gains more than predicted, 2.2 to 2.5 times the frame rate.
- The elapsed times of S1.4k, S1.4k.bgrx, S4 and S5 have intervals across zero. Their CPU time is the better evidence:
  S1.4k and its variant fall clearly, S4 does not change.
- S2 falls far more than predicted: its damage bounds convert 192 paths per frame.
- S3 and S4, which convert no path, did not change measurably.

After the change, `lean_nat_gcd` is on the stack in 3.0 % of S1 (503 samples) and 14.2 % of S6 (1,197), and the
conversion in 3.0 % and 3.3 %. S1 makes 5,006 calls per frame instead of 120,824, and S6 2,800 instead of 37,000.

**Targets.** S6 meets 60 fps in both formats, also under this load, and did before. S1 and S1.4k cannot be judged at this
load; on the quiet machine of [phase 17](../phase17.md) S1.4k already met its 25 ms and S1 missed its 6 ms.

## Not done

- A quiet repeat with all scenes of `scripts/bench.sh`, S8, S9, idle and memory included.
- The rest of S6 is in layout, not in paths: `Scale.edge`, `Len.toRat` and `roundHalf`, about 13 % of the frame. The same
  integer rounding would apply there.
- `Graphics/Fast/Flatten.lean` and `Graphics/Fast/Stroke.lean` from 16.7c stay inactive.

## To repeat it

```sh
git switch --detach 06bbce2 && lake build bench && cp .lake/build/bin/bench /tmp/bench-control
git switch gtk146-paths && lake build bench && cp .lake/build/bin/bench /tmp/bench-candidate
scripts/bench.sh --reference /tmp/bench-control --candidate /tmp/bench-candidate --rounds 10 --out .lake/paths-19.12
```

The data here came from a small driver that also records the CPU time of each process (`wait4`). The calls were counted
with a `gdb` breakpoint on `lean_nat_gcd`, as the difference between runs of one and two frames (one and three for S6).

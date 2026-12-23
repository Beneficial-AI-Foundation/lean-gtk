# Experiment 19.10: closure-free rows for solid paint and images

Follow the [experiment protocol](../protocol.md). Data: [every frame](rows-19.10.csv), [CPU time of every process](rows-19.10-cpu.csv).

**Provisional verdict: admit.** S4 takes 89 % less time per frame and S4.bgrx 82 % less. S1 uses about 15 % less CPU time per
process. No control scene shows a slowdown, but the noise is too high to establish the 2 % rule. The machine was
loaded, so the final trial has to be repeated on a quiet one.

## What changed

* `SolidRow.rows` blends one colour through a mask into one rectangle. `Spans.stamp` calls it.
* `ImageRow.rows` draws an image through an axis-aligned grid with nearest sampling. `Spans.run` calls it for the untransformed
  image and for `transform m (image img .nearest)`.
* One loop, `SolidRow.loop`, serves both. It is specialised to its pixel step and keeps two machine integers: the byte offset
  in the destination and a source position that advances by a constant.

**S4 does not use the plain image case.** Its pages are scaled by 3/2 under a rectangular clip. They went through
`Surface.mapRegion` with the prepared operation of `GridDraw`, a closure per pixel with several `Int` operations
and an `Rgba` object. This is the 92.0 % that [19.7](simd-19.7.md) measured. A loop for scale 1 alone would not have
touched S4, so the image loop takes any prepared grid with a positive horizontal step, and scale 1 is the identity grid.

**Destinations that are not premultiplied.** The reference stores every pixel of the region, also under a clear source, with its
channels clamped to alpha. The loop of 19.7 skipped clear pixels, which is equal only on premultiplied bytes. The new loops
store the clamped pixel, so they equal the reference for all bytes and need no fallback for this.

**Fallbacks.** These still use closures per pixel:

* clips of more than one rectangle, gradients and bilinear images;
* images with a reflected or constant horizontal axis (a reflected vertical axis is fast);
* rows outside the machine range. A test per row selects the reference folds.

## Prediction before measurement

Written before the first run of the candidate:

* S1, S1.4k: 14 to 18 % less frame time, because blend rows were 18 % of S1. S1.bgrx, S1.4k.bgrx: 10 to 17 % less.
* S4: 80 to 90 % less, from 146 ns to 5 to 10 ns a pixel. S4.bgrx: 50 to 75 % less.
* S2, S3, S5, S6: no slowdown above noise.
* Schedule: 10 interleaved rounds, arms swapped every round, first scene rotated.

After that session the intervals of S1 and S6 were too wide. A second session was then fixed before it ran: five scenes, more frames
per process, 20 rounds, CPU time as the primary metric. A first attempt at it was cut off by a time limit; its data were
overwritten without being analysed.

## Reproduction

* Control: commit `06bbce2`. Candidate: the commit of this task. Both arms are `lake build bench`; the choice is made at compile time.
* Linux 7.0.14 aarch64 sandbox, 8 cores, Lean 4.36.0, no pinning. One-minute load 20 to 27 in session 1 and 17 to 19 in
  session 2, from other builds and tests.
* A driver ran `bench SCENE N` for both arms in every round and read the CPU time with `wait4`. Session 1: S1 3, S1.4k 1, S4 20, S1.bgrx 3,
  S1.4k.bgrx 1, S4.bgrx 20, S2 10, S3 20, S5 5, S6 40 (104 s). Session 2: S1 10, S1.4k 4, S1.bgrx 10, S1.4k.bgrx 4, S6 200 (125 s).

## Correctness

* `Proofs.solid_rows`, `Proofs.image_rows` and `Proofs.plain_image_rows` (P-1, R-6, R-7, R-8): the whole surface equals the
  reference for every surface, rectangle, mask, colour, grid and image.
* `Proofs.span_render` still states that the renderer equals its reference; its proof now goes through the new rows.
* `graphics.spansRow` compares both loops and the whole renderer with renamed copies of the reference on random input
  (default seed 1279743051, or `LGTK_SEED`), and checks by address that the destination is not copied.
* All 372 suites passed. No golden changed.
* In the generated C, `Tree/Fast/Spans.c` calls both functions. The three specialised loops contain no closure call, no
  allocation, no `lean_inc` and no `Nat` arithmetic.

## Measurements

The value of a round is the median of its frames, except in the p95 rows. The table gives the median over rounds [order-statistic interval,
at least 95 %]. Ratios are candidate over control, paired by round. CPU time covers the whole process, with start-up, set-up and
checks, so it understates the change of a frame.

| Scene, session | Control, ms | Candidate, ms | Ratio, wall | Ratio, process CPU |
|---|---:|---:|---:|---:|
| S4, 1 | 14.35 [13.38, 29.55] | 1.62 [1.46, 1.78] | 0.106 [0.058, 0.128] | 0.248 [0.222, 0.274] |
| S4 p95, 1 | 21.44 [17.30, 44.18] | 2.48 [1.85, 3.23] | 0.101 [0.052, 0.163] | |
| S4.bgrx, 1 | 17.87 [15.73, 52.23] | 3.26 [3.11, 4.14] | 0.179 [0.147, 0.203] | 0.288 [0.277, 0.313] |
| S4.bgrx p95, 1 | 26.71 [21.93, 80.49] | 5.11 [4.14, 8.19] | 0.179 [0.110, 0.293] | |
| S1, 1 | 37.10 [27.64, 50.50] | 23.16 [20.65, 40.10] | 0.675 [0.522, 1.014] | 0.806 [0.726, 0.985] |
| S1, 2 | 26.34 [24.38, 46.57] | 34.77 [21.22, 38.21] | 0.835 [0.787, 1.507] | **0.849 [0.841, 0.855]** |
| S1.bgrx, 1 | 32.23 [26.07, 68.00] | 26.63 [22.92, 36.08] | 0.751 [0.435, 1.107] | 0.920 [0.850, 1.151] |
| S1.bgrx, 2 | 26.99 [25.08, 40.57] | 21.89 [20.22, 38.75] | 0.820 [0.547, 1.025] | **0.856 [0.838, 0.865]** |
| S1.4k, 1 | 37.70 [31.18, 55.92] | 36.54 [24.94, 63.36] | 0.935 [0.446, 1.807] | 0.984 [0.737, 1.030] |
| S1.4k, 2 | 30.95 [27.33, 34.99] | 42.45 [24.19, 44.53] | 0.928 [0.854, 1.429] | **0.892 [0.865, 0.913]** |
| S1.4k.bgrx, 1 | 58.55 [47.11, 121.17] | 62.22 [46.93, 119.74] | 1.015 [0.677, 1.981] | 0.943 [0.812, 1.282] |
| S1.4k.bgrx, 2 | 49.12 [39.37, 67.68] | 54.59 [34.78, 61.34] | 0.938 [0.859, 1.061] | **0.928 [0.909, 0.941]** |
| S2, control scene, 1 | 11.50 [8.64, 19.47] | 10.37 [9.07, 19.01] | 0.938 [0.702, 1.251] | 0.951 [0.877, 1.137] |
| S3, control scene, 1 | 0.848 [0.835, 0.919] | 0.844 [0.713, 0.869] | 0.952 [0.850, 1.022] | 0.991 [0.938, 1.070] |
| S5, control scene, 1 | 9.76 [8.44, 11.19] | 9.97 [8.44, 19.99] | 1.104 [0.919, 1.410] | 0.998 [0.960, 1.057] |
| S6, control scene, 1 | 5.22 [4.92, 11.22] | 5.72 [5.04, 7.35] | 0.991 [0.702, 1.225] | 1.045 [0.914, 1.109] |
| S6, control scene, 2 | 4.80 [4.59, 6.79] | 4.79 [4.54, 6.46] | 0.985 [0.966, 1.024] | 0.999 [0.985, 1.012] |

* **S1 and its variants in wall time prove nothing here.** In session 2 the median of the candidate is even higher than that of the control in S1, S1.4k
  and S1.4k.bgrx, while the paired ratios are below 1 with intervals that include 1. The S1 frames fall into two
  groups in both arms, near 24 and 48 ms for the control and near 20 and 38 ms for the candidate, so a median jumps between them. The cause was not
  examined. The CPU ratios of session 2 are tight and are the evidence for S1.
* S4 meets its target of 8 ms at p95 in both formats even under this load, in the median over rounds. The upper end of the
  interval for S4.bgrx is 8.19 ms.
* S1 (6 ms) and S1.4k.bgrx (25 ms) miss their targets here. Path flattening, 52.8 % of S1, is not touched by this task.

## Prediction against result

* S4: as predicted (89 %). S4.bgrx: more than predicted (82 % against 50 to 75 %).
* S1: 15 % of the process CPU time against 14 to 18 % of the frame, consistent. S1.4k: 11 %, below the prediction, but the process includes work
  outside the frame.

## Not done

* No profile of the candidate, and no run of S7, S8, S9, idle or memory.
* The rule of at most 2 % slowdown is supported for S6 (CPU 0.985 to 1.012) and open for S2, S3 and S5.
* `Graphics/Fast/{Parallel,Scratch}.lean` keep their own copies of `stamp`, and `Layers.composite` still blends through closures.

## Verdict

Admit provisionally: the output is equal by theorem, and the gains in S4 are far outside the noise. The final phase 19 run on a quiet
machine has to confirm the frame times of S1 and the control scenes.

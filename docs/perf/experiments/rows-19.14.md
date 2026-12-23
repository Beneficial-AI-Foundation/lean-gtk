# Experiment 19.14: closure-free rows for parallel, scratch and layer drawing

Follow the [experiment protocol](../protocol.md). Data: [median, p95 and CPU time of every process](rows-19.14.csv).

**Provisional verdict: admit.** S6 uses 12 % less CPU time per process and its median frame is 14 % shorter. The controls S1, S2 and S4
do not slow down: in the longer session their CPU ratios have upper bounds of at most 1.012. The opt-in parallel and scratch renderers blend
large translucent shapes about 11 times faster. The machine was loaded, so the final trial has to be repeated on a quiet one.

## What changed

* `SolidRow.rowsIn` takes its coverage from a window of any byte buffer (`SolidRow.Cover`: position, size, offset, stride).
  `SolidRow.rows` is the case of a whole mask, with its name and theorem unchanged.
* `Parallel.stamp` passes the mask moved up by the first row of the band. `Scratch.stamp` passes the front of its reused buffer.
* `Layers.composite` blends the cached image with a row loop, `Layers.layerRows`. The old definition stays as `compositeRef`.
* The reference fold of a row is now a separate function in both files. Before, every fast row allocated two closures for a
  fallback that it did not take.

**`Layers.composite` is on the default path**: `Runtime` calls `layerPresent`, `layerRaster?`, `Layers.paint?` and then `composite`.
It is switched on by theorem. The parallel and scratch renderers stay opt-in.

**Fallbacks.** Clips of more than one rectangle and gradients still blend through closures. So do the opacity groups and images of the
parallel renderer (`Parallel.composite` and the `.image` case of its `run`), which this task did not cover.

## Prediction before measurement

Written before the first run of the candidate; a sizing run used the control only.

* S6, S6.bgrx: 3 to 8 % less. S1, S4, S2: no change.
* Parallel and scratch: 50 to 75 % less for big shapes, 10 to 25 % less for small ones, where filling the mask dominates.
* `layers.6`: 60 to 80 % less.
* Session 1: 16 rounds, arms swapped every round, first scene rotated. A scene `layers.100` was dropped before the candidate ran, because
  its set-up took 10 s in every process.

Session 1 left S4 open (CPU 0.997 to 1.044). Session 2 was then fixed before it ran: S4, S1 and S2, 30 rounds, more frames per process.

## Reproduction

* Control: `bench` built from code identical to commit `2aba0b4`. Candidate: the commit of this task. The choice is made at compile time.
* Linux 7.0.14 aarch64 sandbox, 8 cores, Lean 4.36.0, no pinning. One-minute load 21.7 before and 7.5 after session 1, 7.4 and 5.5
  around session 2, from other builds and tests.
* Frames per process, session 1: S6 and S6.bgrx 300, S1 20, S4 60, S2 20, `layers.6` 1000, the others 5. Session 2: S4 300, S1 60, S2 60.
* The opt-in renderers have no bench scene. A temporary program, built against both versions of the four files and not committed, drew on
  1920×1080: `big` is 12 rounded boxes of 420×300 pixels, `small` 1,500 boxes of 12×12, all translucent and antialiased. `parallel1`
  and `parallel3` are `Parallel.renderPremul` with 1 and 3 workers and grain 1, `scratch` is `RasterScratch.drawAll`. `layers.6` calls
  only `Prepared.composite`, for 50 layers of 6×6. Both arms gave the same digest of all pixels in every scene of this program.

## Correctness

* `Proofs.cover_rows`, `cover_storage`, `cover_band`, `layer_rows` and `layer_composite_any` (P-1, P-4, R-6, R-7) hold for every
  input, also for bytes that are not premultiplied. `cover_storage` states that bytes of the buffer outside the window have no effect.
* `parallel_sequential`, `parallel_spans`, the `raster_scratch_*` statements, `layers_composite` and `solid_rows` keep their wording.
* `graphics.spansRowReuse` compares the rows with renamed copies of the reference on random masks, dirty, longer and too short buffers,
  offsets, strides, clips and raw destinations, and checks by address that the destination is not copied.
* In the generated C the loops of `SolidRow`, `ImageRow` and `Layers` contain no closure call, no allocation, no `lean_inc` and no
  `Nat` arithmetic. The three symbols of 19.10 kept their names.

## Measurements

The value of a round is the median (or p95) of its frames. The table gives medians over rounds. Ratios are candidate over control, paired by
round, with an order-statistic interval of at least 95 %. CPU time covers the whole process with start-up, set-up and checks.

| Scene, session | Control, ms | Candidate, ms | p95, ms | Ratio, wall | Ratio, process CPU |
|---|---:|---:|---:|---:|---:|
| S6, 1 | 1.854 | 1.549 | 3.191 → 2.356 | 0.861 [0.844, 0.881] | **0.881 [0.862, 0.904]** |
| S6.bgrx, 1 | 1.837 | 1.574 | 2.938 → 2.685 | 0.860 [0.850, 0.872] | **0.878 [0.870, 0.893]** |
| S1, control scene, 1 | 6.465 | 6.576 | 7.370 → 7.531 | 1.001 [0.985, 1.024] | 1.011 [0.998, 1.037] |
| S1, control scene, 2 | 5.951 | 5.927 | 6.527 → 6.553 | 1.001 [0.989, 1.012] | 1.003 [0.989, 1.012] |
| S4, control scene, 1 | 1.380 | 1.452 | 1.606 → 1.628 | 1.056 [0.992, 1.097] | 1.022 [0.997, 1.044] |
| S4, control scene, 2 | 1.300 | 1.312 | 1.455 → 1.501 | 1.001 [0.997, 1.015] | 1.005 [0.996, 1.012] |
| S2, control scene, 1 | 2.582 | 2.566 | 3.103 → 2.877 | 0.999 [0.971, 1.013] | 0.999 [0.972, 1.021] |
| S2, control scene, 2 | 2.335 | 2.334 | 2.593 → 2.559 | 1.006 [0.997, 1.010] | 1.003 [0.995, 1.007] |
| parallel1.big | 206.5 | 18.5 | 209.3 → 19.1 | 0.088 [0.084, 0.090] | 0.526 [0.515, 0.532] |
| parallel3.big | 146.6 | 18.4 | 172.5 → 22.5 | 0.098 [0.084, 0.127] | 0.509 [0.489, 0.520] |
| scratch.big | 205.1 | 18.4 | 212.7 → 19.4 | 0.088 [0.084, 0.090] | 0.529 [0.524, 0.540] |
| parallel1.small | 89.0 | 53.6 | 96.9 → 56.3 | 0.588 [0.532, 0.621] | 0.867 [0.848, 0.883] |
| parallel3.small | 93.3 | 55.5 | 97.1 → 69.5 | 0.606 [0.580, 0.659] | 0.876 [0.869, 0.901] |
| scratch.small | 88.7 | 53.3 | 92.9 → 55.9 | 0.599 [0.572, 0.633] | 0.868 [0.862, 0.881] |
| layers.6 | 0.281 | 0.043 | 0.312 → 0.053 | 0.155 [0.151, 0.157] | 0.719 [0.713, 0.731] |

* The process CPU time of the synthetic scenes includes building a canvas and hashing the pixels for each frame, so it understates their change.
* **Three workers do not help here.** `parallel3` takes as long as `parallel1` in the candidate. These scenes and this loaded machine say
  nothing about the gain from more cores.

## Prediction against result

* S6: more than predicted. Compositing 50 small layers took 0.28 ms in isolation, about 156 ns a pixel against the 100 ns assumed. The
  difference of 0.24 ms in `layers.6` is somewhat below the 0.31 ms between the medians of S6; that gap is not explained.
* Big shapes: 91 % against 50 to 75 %. Small shapes: 40 % against 10 to 25 %. `layers.6`: 85 % against 60 to 80 %.

## Not done

* No profile of the candidate, and no run of S1.4k, S3, S5, S7, S8, S9, idle or memory.
* The synthetic scenes are not part of `bench`.

## Verdict

Admit provisionally: the output is equal by theorem, S6 gains far outside the noise, and the three control scenes stay within the 2 % rule in
session 2. The final phase 19 run on a quiet machine has to confirm it.

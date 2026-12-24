# Experiment 19.9 — in-place conversion to the window's pixel format

Follow the [experiment protocol](../protocol.md). Data: [every frame sample](format-19.9.csv).

**Provisional verdict: admit.** Frames that present in `.bgrx` take 21 to 68 % less time in S1, S1.4k, S3 and S4.
The `.rgba` controls did not change measurably. The machine was loaded, so the final trial has to be repeated on a
quiet machine.

## Prediction before measurement

- [19.7](simd-19.7.md) timed an unproved version of the same loop at 7.3 times the speed of the old code. It predicted
  S3 in `.bgrx` falling from 4.56 to 1.42 ms (69 % less) and S1 from 35.7 to 29.4 ms (18 % less), under its own load.
- Mechanism: the old loop called `lean_byte_array_push` once per byte. The new one copies a row in bulk and exchanges
  channels in place.
- Primary metric: S3.bgrx.ms. S1, S3 and S4 are controls and should not move.
- Schedule: 12 interleaved rounds, fixed in advance. A few single runs came first, to check that the binaries work;
  they are not in the data.

## Reproduction

- Control: commit `7322d13`, which is `21bc211` plus the new scenes. `21bc211` itself has no `.bgrx` scene.
- Candidate: commit `06b90c2`, the next one, which changes only the conversion and its proofs and tests.
- This differs from the protocol, which asks for one commit with both arms: the replacement is chosen at compile time.
- Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. Lean 4.36.0 with the project's flags. No core pinning.
- One-minute load 14.2 to 16.8. Other builds were running.

```sh
git switch --detach 7322d13 && lake build bench && cp .lake/build/bin/bench /tmp/bench-control
git switch --detach 06b90c2 && lake build bench && cp .lake/build/bin/bench /tmp/bench-candidate
# After bench.py and perf-gate.sh know the new names:
scripts/bench.sh --reference /tmp/bench-control --candidate /tmp/bench-candidate --rounds 12 --out .lake/format-19.9
scripts/perf-gate.sh --pairs .lake/format-19.9/pairs.csv
```

The data here came from a small driver instead, because `bench.py` did not know the new names yet. In every round it
ran, for both arms, `bench SCENE N` with S1 3, S3 20, S4 20, S1.bgrx 3, S1.4k.bgrx 1, S3.bgrx 20, S4.bgrx 20 and
S6.bgrx 40. It rotated the first scene by one per round and reversed the arms in even rounds.

## Correctness

- `LeanGtk.Proofs.transfer_fast` (P-1, R-10): the rectangle and the whole-buffer conversion equal their references for
  every format, surface, rectangle and buffer. `transfer_fast_row` states it for one run. `packed_transfer` still holds.
- All 368 suites passed on the candidate, with every golden and transcript unchanged.
- `graphics.pixelFormat` compares both conversions with renamed copies of the references on random input (default seed
  1279743051, or `LGTK_SEED`), and checks by address that the output buffer is not copied.
- In the generated C, `App/Frame.c`, `Backend/Wayland/Shm.c` and `Backend/Mac/Surfaces.c` call the fast versions.

## Measurements

Median of 12 rounds [interval from order statistics, at least 95 %]. Per round: median for S1 and S3, p95 for S4,
frames over total time for S6.

| Metric | Control | Candidate | Change | Paired difference |
|---|---:|---:|---:|---:|
| S1.bgrx.ms | 23.98 [23.08, 24.42] | 19.03 [18.59, 19.77] | −20.6 % | −4.57 [−5.56, −4.01] |
| S1.4k.bgrx.ms | 62.09 [59.74, 64.41] | 29.34 [28.30, 34.26] | −52.8 % | −32.26 [−34.57, −29.76] |
| S3.bgrx.ms | 3.058 [2.949, 3.135] | 0.976 [0.955, 0.991] | −68.1 % | −2.056 [−2.175, −1.972] |
| S4.bgrx.p95.ms | 20.21 [19.93, 21.01] | 12.27 [12.03, 12.91] | −39.3 % | −8.13 [−8.93, −7.39] |
| S6.bgrx.fps | 273.4 [266.1, 277.4] | 274.2 [257.5, 280.5] | +0.3 % | −1.1 [−8.6, 7.3] |
| S3.bgrx.jitter.p95.ms | 0.85 [0.34, 2.31] | 0.66 [0.36, 1.91] | −23.0 % | −0.03 [−1.14, 1.11] |
| S1.ms, control scene | 18.84 [17.62, 19.58] | 18.52 [17.72, 20.05] | −1.7 % | 0.00 [−0.64, 0.91] |
| S3.ms, control scene | 0.583 [0.567, 0.601] | 0.579 [0.561, 0.599] | −0.7 % | −0.011 [−0.024, 0.019] |
| S4.p95.ms, control scene | 11.27 [11.18, 11.46] | 11.22 [11.16, 11.32] | −0.4 % | −0.03 [−0.36, 0.19] |
| S3.jitter.p95.ms, control scene | 0.52 [0.28, 1.41] | 0.65 [0.27, 1.80] | +25.2 % | 0.01 [−0.30, 0.71] |

- What `.bgrx` adds to an S3 frame fell from 2.48 to 0.40 ms, about 6 times less.
- Jitter is too noisy here to say anything. The conversion is not expected to affect it.
- S6 converts a 120×50 window, so the conversion is a very small part of its frame.

**Targets.** S3.bgrx (2 ms) and S6.bgrx (60 fps) are met even under this load. S1.bgrx (6 ms), S1.4k.bgrx (25 ms) and
S4.bgrx (8 ms) are missed here; S1 and S4 miss their targets in `.rgba` too on this loaded machine. Only a quiet run
can settle them.

## Not done

- No `gdb` profile, and no paired run of S1.4k, S2, S5, S6, S7, S8, S9, idle or memory. Rule 4 of Plan.md §8.1 (no
  other scene more than 2 % slower) is therefore open. The intervals of S1 are also wider than 2 %.
- The `.bgra` path of Wayland and macOS was tested, not timed.

## Verdict

- The gain matches the prediction for S3 (68 % against 69 %) and S1 (21 % against 18 %).
- Admit provisionally. The orchestrator repeats the trial on a quiet machine with all scenes.

## All scenes, repeated by the orchestrator

Ten paired rounds of `scripts/bench.sh` with the same two binaries, [pairs](format-19.9-all.csv), one-minute load 14 to 17 (fuzz tests of
another project). The quiet repeat is therefore still open.

* The gains hold: S3.bgrx 5.16 → 1.54 ms, S1.4k.bgrx 95.8 → 48.9 ms, S4.bgrx 36.3 → 23.3 ms. S1.bgrx (40.6 → 41.0 ms) shows none in this
  run, unlike the first one.
* `scripts/perf-gate.sh` reported four regressions of the median: S1.4k +7.8 %, S5 +14.2 %, S7 +20.0 % and S3.bgrx jitter +12.7 %. The intervals of the arms overlap in all four.
* S1.4k, S5 and S7 were repeated with 30 paired rounds, fixed in advance. Ratio candidate/control, median [95 % interval]:

| Scene | Wall time | CPU time of the process |
|---|---|---|
| S1.4k | 1.025 [0.914, 1.124] | 0.975 [0.894, 1.069] |
| S5 | 0.998 [0.916, 1.123] | 0.989 [0.937, 1.073] |
| S7 | 0.937 [0.824, 1.052] | 0.974 [0.916, 1.037] |

No slowdown was found, but with intervals of about ±10 % the rule of at most 2 % is not established. The jitter was not repeated. The conversion stays
adopted because its output is equal by theorem and its gain in `.bgrx` is far outside the noise; the final phase 19 run has to confirm all scenes.

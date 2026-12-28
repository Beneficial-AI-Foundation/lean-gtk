# Phase 26: a moved page, before and after

Issue #61. Plan: [macos-frames-plan.md](../macos-frames-plan.md) §5.6 to §5.9. All times are from the Linux sandbox (aarch64, 8 cores,
Lean 4.36.0, software rendering) and none is from a Mac (row 26.16).

- *Before:* `bench` of b3dce83, SHA-256 `089e54b16533…`. *After:* `bench` of 26149ea, SHA-256 `fbaf66b88d04…`.
- Ten paired rounds, one-minute load 1.9 at the start and 2.6 at the end. `S1` and `S1.4k` with their `.bgrx` twins 5 frames, `S3` and
  `S3.bgrx` 120, `S9` 20 seconds, the others as in the [protocol](protocol.md). A positive change is worse.
- Observations: [`phase26.csv`](phase26.csv). Profiles: [phase26-profiles.md](phase26-profiles.md).

| Metric | Before | After | Change |
|---|---:|---:|---:|
| S1.ms | 1.571 [1.525, 1.600] | 1.536 [1.516, 1.590] | -2.2 % |
| S1.4k.ms | 2.178 [2.108, 2.307] | 2.173 [2.082, 2.381] | -0.2 % |
| S2.p95.ms | 0.789 [0.776, 0.813] | 0.797 [0.778, 0.836] | +1.1 % |
| S3.ms | 0.363 [0.346, 0.440] | 0.353 [0.334, 0.438] | -2.6 % |
| S3.jitter.p95.ms | 0.090 [0.055, 0.149] | 0.097 [0.061, 0.230] | +7.5 % (flagged) |
| S4.p95.ms | 0.790 [0.776, 0.946] | 0.731 [0.716, 0.772] | -7.5 % |
| S5.p95.ms | 4.724 [4.644, 4.784] | 4.699 [4.621, 5.676] | -0.5 % |
| S6.fps | 2796.11 [2737.38, 2832.74] | 2825.47 [2799.64, 2870.04] | -1.1 % |
| S7.ms | 2.084 [1.963, 2.306] | 1.994 [1.926, 2.451] | -4.3 % |
| S8.ms | 24.838 [24.467, 25.915] | 25.053 [24.582, 25.614] | +0.9 % |
| idle.frames | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| idle.wakes | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| memory.MiB | 25.797 [25.781, 25.797] | 25.812 [25.781, 25.922] | +0.1 % |
| S9.cpu.pct | 0.731 [0.724, 0.745] | 0.717 [0.707, 0.736] | -1.9 % |
| S1.bgrx.ms | 2.089 [2.035, 2.148] | 2.107 [2.073, 2.181] | +0.9 % |
| S1.4k.bgrx.ms | 6.405 [6.243, 6.576] | 6.348 [6.289, 6.426] | -0.9 % |
| S3.bgrx.ms | 0.615 [0.599, 0.682] | 0.610 [0.595, 0.631] | -0.8 % |
| S3.bgrx.jitter.p95.ms | 0.104 [0.061, 0.194] | 0.105 [0.062, 0.151] | +0.8 % |
| S4.bgrx.p95.ms | 1.400 [1.368, 1.446] | 1.336 [1.314, 1.398] | -4.6 % |
| S6.bgrx.fps | 2767.32 [2349.69, 2831.08] | 2802.6 [2684.04, 2845.14] | -1.3 % |
| S10.move.p95.ms | 16.814 [15.928, 17.793] | 1.719 [1.653, 1.784] | -89.8 % |
| S10.scale2.p95.ms | 16.663 [15.391, 17.132] | 4.517 [4.441, 4.636] | -72.9 % |
| S10.pinch.p95.ms | 16.49 [15.460, 16.788] | 4.526 [4.460, 4.948] | -72.6 % |
| S10.bgra.p95.ms | 19.566 [18.466, 19.652] | 4.716 [4.649, 5.476] | -75.9 % |

`S3.jitter` depends on when the system wakes the process. With the same binary in both arms it moved by -18.6 % in ten rounds
([`same-26.csv`](experiments/same-26.csv)), so this run does not say whether it changed.

`S10.scroll` came with row 26.17, so the binary from before does not have it. Against the code just before that row it went
from 1.644 [1.621, 1.766] to 0.965 [0.941, 0.989] ms.

## The experiments

| Row | Change | Verdict | Primary scene |
|---|---|---|---|
| [26.12](experiments/clamp-26.md) | The clamp to alpha is inline and has no branch | admitted | `S10.move` -54 % |
| [26.13](experiments/rowcopy-26.md) | Opaque rows are copied, from the image or from the row above | admitted | `S10.move` -77 % |
| [26.14](experiments/upload-26.md) | BGRA two pixels a round | admitted, small | `S10.bgra` -5 %, and -3.5 % in 40 rounds |
| [26.17](experiments/scroll-26.md) | A vertical scroll of one bare page copies the frame before | admitted | `S10.scroll` -41 % |

Ten rounds of each experiment flagged one or two other scenes by more than 2 %, and so did ten rounds with the same binary in both
arms. The flagged scenes were measured again, with 24 or 40 rounds and the baseline twice, and none was worse by 2 %. That second
stage was not planned; the records and the ledger (Decisions, 2026-12-28) say so.

## What is left

- The conversion to BGRA is still about 3 ms of `S10.bgra`. Lean has no store of a whole word into a `ByteArray`, so the loop does not
  become a bulk loop. A kernel in C or a surface in RGBA order would remove it; both need a decision of the human (D7).
- At a scale other than 1, one row in two at scale 2 is still drawn pixel by pixel.
- A move of an image to the side is drawn in full (D9).

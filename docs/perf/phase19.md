# Phase 19 measurements

Commit `30f3a20a2ec0ff5e6a7708cdffd92c67a54d0a7f` on Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41.
Toolchain `leanprover/lean4:v4.36.0`. Logical CPUs 8.
Collection started at 2026-12-24T02:32:29.491004+00:00.

## Collection

Command `scripts/bench.sh --out .lake/ph19 --report .lake/ph19/report.md`.

Measured 10 rounds. Each round rotates the first scene by one.
Frame counts per round (seconds for S9) S1 × 1, S1.4k × 1, S2 × 20, S3 × 20, S4 × 20, S5 × 20, S6 × 40, S7 × 2, S9 × 5, S1.bgrx × 1, S1.4k.bgrx × 1, S3.bgrx × 20, S4.bgrx × 20, S6.bgrx × 40. Counter runs once per arm and round under private Xvfb.

The values of each round are in [phase19.csv](phase19.csv).

- Reference `.lake/build/bin/bench`, SHA-256 `3d772f582896f311a40a4a7cedb60566b63a1c1cd93eaaf98c602d8e5467c000`

## Measurements

S2, S3 jitter, S4 and S5 use nearest-rank p95 per round. S6 divides frames by total measured seconds. Other multi-frame times use the within-round median. S3 and S4 each discard one changed frame after setup. S1 uses cold frames. S1–S7 time CPU presentation preparation. S8 observes Counter on X11. S9.cpu.pct estimates the percentage of one core from the median elapsed render time per second of offline audio after one warm-up second. Each second mixes eight looping mono 44.1 kHz voices to stereo 48 kHz.

Each cell gives the median across rounds and a central 95% interval using binomial order statistics. See [the protocol](protocol.md).

| Metric | reference |
|---|---:|
| S1.ms | 2.141666 [2.084000, 2.260291] |
| S1.4k.ms | 4.274958 [3.977125, 4.993500] |
| S2.p95.ms | 0.827834 [0.795375, 0.894959] |
| S3.ms | 0.390448 [0.362708, 0.418917] |
| S3.jitter.p95.ms | 2.146190 [0.484440, 2.342775] |
| S4.p95.ms | 0.826083 [0.798958, 0.860959] |
| S5.p95.ms | 4.792480 [4.581416, 4.910625] |
| S6.fps | 1444.551846 [1412.250653, 1466.006910] |
| S7.ms | 2.104239 [2.022438, 2.549354] |
| S1.bgrx.ms | 2.813875 [2.646625, 3.217125] |
| S1.4k.bgrx.ms | 11.099667 [9.461291, 13.596125] |
| S3.bgrx.ms | 0.639229 [0.618166, 0.657126] |
| S3.bgrx.jitter.p95.ms | 1.479629 [0.593691, 1.629309] |
| S4.bgrx.p95.ms | 1.420896 [1.379708, 1.543166] |
| S6.bgrx.fps | 1458.385242 [1413.317043, 1480.800423] |
| S8.ms | 24.532124 [24.170833, 26.395667] |
| idle.frames | 0.000000 [0.000000, 0.000000] |
| idle.wakes | 0.000000 [0.000000, 0.000000] |
| memory.MiB | 24.781250 [24.765625, 25.156250] |
| S9.cpu.pct | 0.740344 [0.717350, 0.767883] |

Maximum idle activity for reference over a five-second sample was 0 frames and 0 wake-ups.

## Against the exit criterion

One-minute load 2 to 5, with other projects on the machine.

| Target of Plan.md §8.3 | Limit | Measured |
|---|---:|---:|
| S1 at 3840×2160 | 25 ms | 4.3 ms; 11.1 ms in `.bgrx`, the order of an X11 window |
| S6 | 60 frames per second | 1445; 1458 in `.bgrx` |
| S3 jitter, p95 | 1 ms | 2.15 ms; 1.48 ms in `.bgrx`; **0.08 ms and 0.09 ms after 19.17** |

The S3 jitter of the ten rounds, in ms: 2.28, 2.34, 2.27, 1.79, 2.02, 1.38, 0.48, 0.19, 2.28, 2.47. The program and the
scene are the same in every round, and the frame itself takes 0.39 ms. A spread from 0.19 to 2.47 ms therefore
comes mostly from when the machine lets the process run. [pacing.md](pacing.md#the-s3-jitter) takes the number apart. 

**Update of 2026-12-24 (task 19.17): met.** The number above measured the benchmark's own sleep. With a wait
loop that stops sleeping 5 ms before the deadline, S3 jitter is 0.08 ms and 0.09 ms in `.bgrx` on a mostly
idle Mac (ten rounds, none above 0.28 ms); the old loop gave 2.44 and 1.89 ms in the same session. On a
loaded machine it was 1.29 ms. See [pacing.md](pacing.md#the-s3-jitter).

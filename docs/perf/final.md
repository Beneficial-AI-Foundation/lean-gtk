# Final benchmark report for 1.0

Task 21.5. Targets are those of Plan.md §8.3, methods those of [protocol.md](protocol.md).
**Every target is met on at least one of two machines.** The one miss is S3 jitter on Linux, measured with a faulty wait loop and not repeated there (note 1).

## Machines

| | Mac | Linux |
|---|---|---|
| Machine | Apple M5 Max, 18 cores, 64 GB, macOS 27.2.1, on mains power | the development sandbox of the plan: a virtual machine, aarch64, 8 processors, 15 GB |
| Date and commit | 2026-12-24, library as of `b6c9d81` | 2026-12-24, `30f3a20` |
| Load | about 93% idle before and after | one-minute load 2 to 5, other projects running |
| Values of each round | [final-mac.csv](final-mac.csv) | [phase19.csv](phase19.csv) |

Both ran ten rounds of the same scenes with the same frame counts and Lean 4.36.0. The Linux figures are
from [phase19.md](phase19.md). They were not repeated on the release branch, whose library changes since
then concern refused commands, docstrings and the AppKit client thread.

## Against the targets

Each figure is the median of ten rounds. p95 is taken within each round.

| Scene | Target | Mac | Linux |
|---|---:|---:|---:|
| S1, cold frame of a settings form, 1280×800 | 6 ms | 2.2 ms | 2.1 ms |
| S1 at 3840×2160 | 25 ms | 4.0 ms | 4.3 ms |
| S2, scrolling 100,000 rows of `LazyVStack` (drawings, not views), p95 | 8 ms | 0.84 ms | 0.83 ms |
| S3, indexed picture at 3×, toolkit time | 2 ms | 0.35 ms | 0.39 ms |
| S3, jitter p95 | 1 ms | 0.48 ms | 2.15 ms with the old wait loop (1) |
| S4, scrolling four pages, p95 | 8 ms | 0.71 ms | 0.83 ms |
| S5, typing in 10,000 lines, p95 | 8 ms | 4.7 ms | 4.8 ms |
| S6, 50 animated layers | 60 frames/s | 1364 | 1445 |
| S7, live resize, per frame | 16 ms | 2.1 ms | 2.1 ms |
| S8, process start to first frame | 100 ms | not measured (2) | 24.5 ms |
| S9, eight voices to 48 kHz stereo | 2% of one core | 0.73% | 0.74% |
| idle for 5 s | 0 frames, 0 wake-ups | not measured (2) | 0 and 0 |
| resident memory of Counter | 40 MiB | not measured (2) | 24.8 MiB |

In `.bgrx`, the format of an X11 window, which decides for X11:

| Scene | Target | Mac | Linux |
|---|---:|---:|---:|
| S1.bgrx | 6 ms | 2.9 ms | 2.8 ms |
| S1.4k.bgrx | 25 ms | 9.4 ms | 11.1 ms |
| S3.bgrx, toolkit time | 2 ms | 0.61 ms | 0.64 ms |
| S3.bgrx, jitter p95 | 1 ms | 0.08 ms | 1.48 ms with the old wait loop (1) |
| S4.bgrx, p95 | 8 ms | 1.3 ms | 1.4 ms |
| S6.bgrx | 60 frames/s | 1362 | 1458 |

1. The old loop measured the sleep of the system. Task 19.17 fixed it, and S3 has not run on Linux since
   ([pacing.md](pacing.md#the-s3-jitter)).
2. S8, idle and memory are measured through a private X server on Linux.

## What the figures do not say

* S1 to S7 time the preparation of a frame on the processor. They contain no window system, compositor or
  screen. What was measured of real pacing, on macOS and with Xvfb, is in [pacing.md](pacing.md).
* S3 jitter depends on the machine. On the same Mac it was 0.08 ms in an earlier session and 1.29 ms while
  other programs used 80 to 90% of the processors, which misses the target.
* The two machines are not compared with each other: hardware, system and load differ.
* No profile was taken for this report.

# Experiment audio — fast sound kernels in the stream and voice paths (scene S9)

Tasks 20.22a (kernels) and 20.22b (wiring and this record). It follows the
[experiment protocol](../protocol.md); the last section lists where it does not.

## Prediction before measurement

- Date and author — 2026-12-22, Claude (task 20.22b)
- Bottleneck and mechanism — the references build a list of `Int` for each buffer and encode it
  sample by sample. The kernels in `LeanGtk/Audio/Fast/` read, compute in 64-bit words and store
  in one loop. `@[csimp]` puts them in place of the references in modules that import them.
- Expected gain — the rough times of task 20.22a (ledger, 2026-12-22): mix of eight voices
  4.6 times faster, gain 5.7, resampling 44 100 → 48 000 Hz 11; eight looping voices 7 to 16 ms
  for one second of sound. These came from a private build under load. No other prediction was
  written, and a trial run of the bench came before this file.
- Primary metric — `voices8 44m`: eight looping 44 100 Hz mono clips converted, resampled and
  mixed to 48 000 Hz stereo, nanoseconds for one second of sound. Target of Plan §8.3, scene S9:
  at most 2 % of one core, provisional.
- Workload — integer saw waves made in Lean, signed 16-bit, in 60 ticks of one display frame
  each. `48s` is 48 000 Hz stereo (800 frames a tick), `44m` is 44 100 Hz mono (735). The module
  doc of `Tests/Bench/Audio.lean` lists the cases.
- Schedule — 40 counted rounds in a run, after one round that is not counted. The first case
  rotates with the round, and the arms alternate which goes first. Runs are repeated until two
  agree within about 10 %; five were made at low load, and all five are reported.

## Reproduction

- Commit — `dca50184a7cadade845dacb0ecba2a6b1beb2d08`, clean working tree; binary SHA-256
  `1ec59d2f2c1aa60f204acd18c932b11be199614fa776f8b57d9748043d2bee2c`
- Machine — the development sandbox: Linux 7.0.14, aarch64 (Apple, virtualised), 8 cores, 15 GiB
  of memory. Host power policy unknown. No display, no sound device.
- Toolchain — `leanprover/lean4:v4.36.0`, default flags of `lake build`
- Arm selection — one binary holds both. The fast arm calls the usual names. The reference arm
  calls copies of the reference bodies, each tied to its original by `example … := rfl`
  (`Tests/Audio/Fast.lean`, `Tests/Bench/Audio.lean`).

```sh
lake build && lake build tests && lake build bench
scripts/check-codegen.sh
.lake/build/bin/bench S9 40
```

## What the compiled paths call

Read from the generated C (`.lake/build/ir/LeanGtk/Audio/{Stream,Voices}.c`), not from the
imports. `Stream.take` and `Stream.demand` both go through `renderFast`.

| Kernel | Stream path before | Stream path now | Voice path (unchanged) |
|---|---|---|---|
| convert | `Pcm.convert`, `Pcm.toFormat` | `Pcm.convertFast`, `Pcm.toFormatFast` | `Pcm.convertFast`, in `Voice.chunk` and after the mix |
| gain | `Pcm.gain` | `Pcm.gainFast` | none: the mixer applies the gains |
| fade | none | none | none |
| mix | none | none | `Pcm.mixFramesFast`, in `Voices.renderFrames` |
| resample | none | none | `Pcm.resampleChunkFast`, in `Voice.chunk` |

Before this task the stream path ran the reference kernels, because `Audio/Stream.lean` did not
import the `@[csimp]` theorems. One import line repairs it. **No path in the library calls a
fade**; the kernel is timed alone.

## Correctness and isolation

- Property — P-1: `fast_convert_eq_reference`, `fast_gain_eq_reference`, `fast_fade_eq_reference`,
  `fast_mix_eq_reference`, `fast_resample_eq_reference`, `fast_gain_cap`,
  `fast_resample_stream_stays_fast` (`LeanGtk/Proofs/Correctness/FastAudio.lean`). They still
  build, and so do the proofs about the stream.
- Goldens — `lake exe tests`: 278 suites, 0 failures, with the sound goldens unchanged.
- Differential check — the bench compares the CRC-32 and the length of the output of both arms in
  every round and stops at a difference. There was none; the CRCs were the same in all runs.
- Codegen guard — the per-sample functions are in `scripts/codegen-hot.txt`.

## Measurements

Microseconds for one second of sound. Each run gives the median of 40 rounds; a cell gives the
median of the five runs and, in brackets, the lowest and the highest of them. The last two
columns are for the fast arm. The time for one second divided by one second is the share of one
core, and also the mean share of a 16.7 ms display frame.

| Case | Reference | Fast | Ratio | ns per frame of sound | Share of a display frame |
|---|---|---|---|---|---|
| queue 48s | no second arm | 23.6 (23.0 to 24.3) | | 0.49 | 0.002 % |
| gain 48s | 2336 (2330 to 2369) | 345.7 (340.2 to 368.5) | 6.8 | 7.20 | 0.035 % |
| fade 48s | 2496 (2471 to 2507) | 450.5 (448.0 to 463.1) | 5.5 | 9.39 | 0.045 % |
| convert 48s to mono | 1215 (1210 to 1220) | 230.3 (226.1 to 231.7) | 5.3 | 4.80 | 0.023 % |
| resample 48s to 44 100 Hz | 4525 (4472 to 4643) | 544.8 (445.7 to 570.3) | 8.3 | 11.35 | 0.054 % |
| stream 48s | 2355 (2345 to 2383) | 359.5 (351.2 to 380.5) | 6.6 | 7.49 | 0.036 % |
| queue 44m | no second arm | 16.0 (15.4 to 17.3) | | 0.36 | 0.002 % |
| gain 44m | 1079 (1075 to 1088) | 157.1 (155.0 to 157.7) | 6.9 | 3.56 | 0.016 % |
| fade 44m | 1156 (1148 to 1165) | 261.3 (260.7 to 262.8) | 4.4 | 5.93 | 0.026 % |
| convert 44m to stereo | 1817 (1805 to 1864) | 223.1 (221.9 to 224.9) | 8.1 | 5.06 | 0.022 % |
| resample 44m to 48 000 Hz | 2633 (2591 to 2635) | 334.9 (331.7 to 337.5) | 7.9 | 7.59 | 0.033 % |
| stream 44m | 2890 (2876 to 2940) | 386.9 (385.8 to 389.1) | 7.5 | 8.77 | 0.039 % |
| mix8 48s | 7294 (7201 to 7358) | 1813.7 (1760.6 to 1829.6) | 4.0 | 37.79 | 0.181 % |
| voices8 48s | 63237 (62853 to 64356) | 6194.1 (5909.3 to 6549.8) | 10.2 | 129.04 | 0.619 % |
| **voices8 44m** (S9) | 65209 (64736 to 66494) | 7325.0 (7300.7 to 7439.2) | 8.9 | 152.60 | 0.733 % |

In the primary case the slowest of the 60 ticks took 141 µs (median over rounds and runs), or
0.85 % of a display frame. The 95 % intervals inside a run (order statistics, as in the protocol)
were 7230 to 7540 µs for the fast arm over all runs and 64 568 to 66 990 µs for the reference.

**Before and after the import.** A bench binary built with the same scene but without the new
import line was run in turn with the final one, twice (the only other difference is the number
of decimals printed). Its real stream path took 2421 and 2370 µs (`48s`) and 2971 and 2901 µs
(`44m`); with the import 359 and 355 µs, 395 and 386 µs. So the reference arm of `stream`
stands for the old path.

**Profile.** `gdb` sampling of `bench S9 100`, all threads, a stop every 10 ms, 2156 stops, with a
private copy of `scripts/profile_agg.py` that knows the scene. Of the 162 stops in
`Voices.render`, 124 were in `Voice.advance`, 119 of them in the resampling loops
(`Fast.chunk`); the mix is most of the rest. Reference stops are mostly in `Pcm.ofFn` and
`Resample.run`.

## What could disturb the numbers

- The machine was shared. Load average (1 minute) at the start of the five runs: 2.57, 2.47,
  2.44, 2.50, 2.13. One to three other busy processes ran on the eight cores (compiled Lean programs
  and test programs of other sessions). The bench uses one core.
- Under heavy load the times grow. Four later runs of the same scene code are not in the table: one
  of 10 rounds with the load not noted, and three of 40 rounds at load averages of 9 to 12, with
  builds and fuzzers running. `voices8 44m` took 9642 to 11 114 µs (0.96 to 1.11 % of a core) and
  its reference 84 520 to 93 417 µs. The ratio stayed at 8.4 to 8.9 and the target was still met.
- `resample 48s` is not stable: its rounds fall into two groups, near 430 µs and near 565 µs, in
  both arm orders, so the medians of the runs differ by 28 %. The cause was not found. The
  case is at least 8.1 times faster than its reference in every run. `voices8 48s`, which runs
  the same loop, differs by 11 % between runs. `queue 44m` differs by 12 % (2 µs). All other
  cases agree within 10 % over all five runs.
- The input is in cache and the ticks follow each other without a pause. In an app each tick
  starts after 16 ms of other work, so expect it to cost more than here. This was not measured.
- Nothing here includes a device, a socket, the session or a thread switch.

## Verdict

- Observed gain — every kernel is faster, by 4.0 to 8.3 times alone, 6.6 and 7.5 times for the
  stream path, 8.9 and 10.2 times for eight voices. Against the prediction: gain is a little
  better (6.8), mix (4.0) and resampling (7.9) are smaller.
- Target — S9 takes 0.73 % of one core against 2 % (at most 1.11 % on the overloaded machine): met. The reference would take 6.5 % and miss
  it. Proposal: confirm the provisional target of Plan §8.3 as it is.
- Decision — admit. The kernels stay, and the stream path now runs them.
- Other scenes — not measured. No module of scenes S1 to S8 calls the changed code.
- Follow-up, none of it done here — a voice whose ratio is 1/1 still goes through the resampler,
  which is most of `voices8 48s`; a short cut there would need its own theorem. `scripts/bench.py`,
  `scripts/profile_agg.py` and `scripts/perf-gate.sh` do not know S9.

## Departures from the protocol

The machine was not quiet. The prediction rests on earlier rough times. The raw rows were not
committed: the command above prints them. `scripts/perf-gate.sh` was not used, because it accepts
only the metrics of S1 to S8.

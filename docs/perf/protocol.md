# Performance experiment protocol

Follow [Plan §8](../../Plan.md#8-performance-plan-phases-1519) for changes
to a verified fast path. Give each experiment a stable ID and copy
[the verdict template](experiments/TEMPLATE.md) to
`docs/perf/experiments/<id>.md`. Keep a record even when the change loses.

## Before measuring

1. Write down the bottleneck, mechanism, primary metric, expected gain and
   reason. Choose the work per round, warm-up, seeds, round count and
   stopping rule before collecting timings.
2. Build both arms from **one clean commit** containing both implementations.
   Keep compiler, flags, assets, backend and machine identical. Record
   the precise switch or entry points selecting the two paths. Verify the
   selection in the generated code if compiler substitution is involved.
3. Record commit, build and run commands, toolchain versions, OS, CPU,
   core count, power policy, memory, display scale and renderer. The
   reference sandbox in the plan has eight aarch64 cores. Label measurements
   from other machines with their actual configuration.
4. Check the relevant P-1 through P-6 theorem and record its Lean name.
   Compare each arm with the same checked-in CPU goldens byte for byte.
   Preserve failures, seeds and differing artifacts. Leave golden updates off.

## Collect paired observations

Use a quiet machine. Stop other builds and measure one arm at a time.
Run at least ten interleaved rounds **per scene**, pairing equivalent
traces and inputs. For example, run A then B in odd rounds and B then A
in even rounds. Rotate scene order between rounds. Record actual order,
warm-ups, frame counts and any interference with the raw samples. Keep
cold starts cold and exclude warm-up frames only as planned. If an
interruption invalidates a pair, document it and repeat the entire pair.

Profile representative runs separately with `gdb` sampling all threads.
Record the sampling interval, sample count, commands and ranked stacks for
each arm. Compare hot functions and thread occupancy. Debugger pauses
invalidate timings. The sandbox does not support `perf`.

For the optional local checker, create a UTF-8 CSV with exactly this header
and one pair for each metric in every round. This excerpt shows the format
with synthetic observations.

```csv
metric,round,reference,candidate
S1.ms,1,7.2,6.9
S6.fps,1,58,60
S9.cpu.pct,1,0.733,0.725
idle.wakes,1,0,0
```

Use consecutive round numbers starting at 1 and plain nonnegative decimal
values without units. Use positive values for times, frame rate, sound processor share and RSS.
Jitter can be zero. Idle counts must be whole numbers. Compute p95 within
each round from its frame samples, using the value at rank ⌈0.95 n⌉ in
ascending order with ranks starting at 1. Record the aggregation used for
other frame metrics and keep it identical between arms.

| CSV metric | Measurement | Plan §8.3 target |
|---|---|---|
| S1.ms | Settings form, cold full frame at 1280×800 | ≤ 6 ms |
| S1.4k.ms | Same at 3840×2160 | ≤ 25 ms |
| S2.p95.ms | Scrolling 100,000 rows, frame p95 | ≤ 8 ms |
| S3.ms | Toolkit frame time, 256×240 indexed at 3× and 60.0988 Hz | ≤ 2 ms |
| S3.jitter.p95.ms | Absolute pacing error at that cadence, p95 | ≤ 1 ms |
| S4.p95.ms | Scroll four pages at 150% on 1920×1080, frame p95 | ≤ 8 ms |
| S5.p95.ms | Type in a 10,000-line editor, key to present p95 | ≤ 8 ms |
| S6.fps | Sustained rate for 50 layers animating opacity and offset | ≥ 60 fps |
| S7.ms | Live resize between 1280×800 and 1920×1080, time per frame | ≤ 16 ms |
| S8.ms | Counter process start to first frame | ≤ 100 ms |
| S9.cpu.pct | Eight looping 44.1 kHz mono clips resampled and mixed to 48 kHz stereo | ≤ 2% of one core |
| S10.move.p95.ms | Opaque page at 1:1 moved by (7, 24) pixels a frame on 3456×1956, frame p95 | none |
| S10.scale2.p95.ms | Same at scale 2 | none |
| S10.pinch.p95.ms | Same page, scale 2 + 0.003 a frame | none |
| S10.bgra.p95.ms | S10.move with the changed rows converted to BGRA | none |
| S10.scroll.p95.ms | Page of S10.move moved by (0, 24) a frame, frame p95. A CSV from before it may omit it | none |
| idle.frames | Counter frames over five seconds without input | 0 |
| idle.wakes | Counter wake-ups in that same interval | 0 |
| memory.MiB | Counter resident set, bytes divided by 1,048,576 | ≤ 40 MiB |

### Scenes in the window's own pixel format

A depth-24 X11 window takes `.bgrx`, so every damaged pixel is converted before it is sent.
The scenes above present in `.rgba` and leave that step out. Five variants include it. They run
the same frames as the scene without the suffix, and only the target format differs.

| Scene | CSV metrics | Target, as for the scene without the suffix |
|---|---|---|
| S1.bgrx | S1.bgrx.ms | ≤ 6 ms |
| S1.4k.bgrx | S1.4k.bgrx.ms | ≤ 25 ms |
| S3.bgrx | S3.bgrx.ms, S3.bgrx.jitter.p95.ms | ≤ 2 ms, ≤ 1 ms |
| S4.bgrx | S4.bgrx.p95.ms | ≤ 8 ms |
| S6.bgrx | S6.bgrx.fps | ≥ 60 fps |

**A target counts as met on X11 only if the `.bgrx` variant meets it.** The `.rgba` result
alone supports no claim about X11. Keep running the older scenes: their names, work and limits
are unchanged, so earlier results stay comparable. Binaries built before task 19.9 do not
know the new names, so both arms of a comparison must contain them.

Outside the clock, the variants check the format and size of each upload and one pixel in 61.
`graphics.pixelFormat` compares the conversion with its reference in full.

CSVs without S10 rows stay valid. One S10 row makes all four S10 metrics mandatory in every round.

Target changes require a ledger Decisions entry. Report absolute target
attainment separately from the relative comparison.

## Collect the sound control

Both baseline and paired runs of `scripts/bench.sh` include S9. Build both
arms with the `bench S9-control N` entry point. It repeats the deployed
`voices8 44m` path from [the audio experiment](experiments/audio.md)
offline, without a sound server or device. The original `bench S9 N`
still compares all kernels with their references and prints a table.

Each sample starts with the same pool and renders one second in 60 ticks
of 800 stereo frames. Discard one warm-up second per process. Sum only
the elapsed nanoseconds of the render calls. Setup and CRC computation
are outside those intervals. For every second including warm-up, require
192,000 bytes of signed 16-bit stereo PCM with CRC-32 `433844864` from
the standalone reference. The collector checks both fields again on
checkpoint replay. The JSON checkpoints retain both fields and `raw.csv`
retains the elapsed times in its existing layout.

Use `--frames S9=N` to set counted seconds per process. Defaults are five
for timing, one for smoke and 100 for `scripts/profile.sh --scene S9`.
Compute `S9.cpu.pct` as 100 times the within-round median nanoseconds
divided by 1,000,000,000. This estimates the equivalent percentage of
one core from elapsed time. Scheduling delays count toward it. Keep
debugger timings out of this calculation. The absolute target of 2% of
one core is independent of the relative regression limit below.

## Check the comparison locally

```sh
scripts/perf-gate.sh --self-test
scripts/perf-gate.sh --pairs /path/to/pairs.csv
```

The optional script reads a complete paired CSV. For legacy CSVs with
no S9 rows it checks all 13 original metrics and reports the missing sound
coverage. A single S9 row makes S9 mandatory in every round. It never builds or runs an
arm. It prints each arm's median and a distribution-free central confidence
interval for its population median assuming independent rounds. For sorted
values and one-based ranks, take endpoints k and n+1−k with the largest k
such that twice the lower binomial tail Pr[Binomial(n, ½) < k] is at most
0.05. Coverage is at least 95%. For ten rounds this uses ranks 2 and 9.
These are per-arm intervals. They do not establish a confidence interval
for the difference between arms.

For reference median A and candidate median B, positive regression is
100(B−A)/A for costs and 100(A−B)/A for throughput. The comparison uses
exact input decimals before display rounding. Exactly 2% is permitted.
Any positive median jitter after a zero baseline is a regression. The
local checker also flags a single nonzero candidate idle observation,
which a median could hide.

| Exit | Meaning |
|---|---|
| 0 | No regression over 2% and no candidate idle activity, or self-test passed |
| 1 | At least one regression or idle violation |
| 2 | Invalid invocation, unreadable file, incomplete or invalid data, or self-test failure |

## Decide and record

Record the raw data location, medians, intervals, signed changes, profiles,
proof references and golden results in the verdict. Check for a measured
gain on the declared primary metric. A successful local check alone cannot
establish that gain, validate build identity or check proofs and goldens.
Admit a verified optimisation only with all four conditions in Plan §8.1.
Revert a change that fails to show a gain and retain its verdict. Record
other failures or inconclusive results and keep the candidate out of the
default path.

## Opt-in GPU and native SIMD work

The 2026-12-21 decision for 19.7 permits experiments only. Use a separate
Lake target or an explicit off-by-default setting outside the verified tree.
The default build, `lake exe tests` and `scripts/gate.sh` must neither
compile nor link the experiment. Check this with clean builds and record
the evidence. Keep the default dependency graph independent of experimental
code. Compare against the verified CPU fast path from the same commit.
Test native shims with ASan and UBSan, and report every difference from the
CPU goldens. Record a separate verdict for each experiment. Even a winning
experiment remains opt-in unless a further Decisions entry authorizes adoption.

# Experiment 26.12 — the clamp to alpha in the fast rows

Follow the [experiment protocol](../protocol.md). Plan: [macos-frames-plan.md](../../macos-frames-plan.md) §5.7,
issue #61 point 1.

**Verdict: admitted.** `S10.move`, `S10.scale2` and `S10.pinch` take 54 % less time and `S10.bgra` 45 % less. The
prediction was 40 to 55 % and 30 to 45 %. No other scene is worse by more than 2 % once it is measured closely (see Measurements). How these rounds are judged was written into the ledger before they
were made (Decisions, 2026-12-28).

- **Arm A2** is in the code: the clamp of the fast rows is inline and has no branch. In the first runs the `S10` scenes
  take about half the time.
- **Arm A1**, the plain `@[inline]` that the plan asked for, made them about twice as slow. Reverted.
- **Arm B**, no clamp for an opaque pixel, showed no gain over A2. Reverted.

## Prediction before measurement

Written before any build or run of a changed binary.

**What I knew.** [page-26.md](page-26.md) (row 26.11) timed `S10.scale2` with generated C that was edited by hand so
that `clampTo` was inline: 17.52 ms fell to 8.33 ms, on a loaded machine. So this is not a blind prediction. §5.7 of
the plan, written before that, expected 25 to 45 % less for `S10.move` and `S10.scale2`.

**Mechanism.** `Surface.clampTo` has no `@[inline]`, so the loop over an image row calls it three times a pixel.
Inlined it is a compare and a select on bytes that are loaded already.

| Scene | Arm A against the baseline |
|---|---|
| S10.move, S10.scale2, S10.pinch | 40 to 55 % less |
| S10.bgra | 30 to 45 % less: the conversion, about 3 to 4 ms, does not change |
| S4 | 5 to 25 % less. Weak: a scroll copies most of the page and draws only a strip |
| all others | within 2 % |

- **Primary metric:** `S10.move.p95.ms`. The other `S10` scenes are secondary.
- **Arm B** (no clamp for an opaque pixel): I expect it not to be needed. After A the clamp is three compares and
  selects without a branch, and B adds a branch on alpha that `put` makes anyway. If it is tried: 0 to 10 % of the
  smaller frame.
- **Schedule:** ten interleaved paired rounds over all scenes, fixed in advance, with the default frame counts.

## The arms

| Arm | Commit | Change |
|---|---|---|
| baseline | `b3dce83` | |
| A1 | `0ff1047` | `@[inline]` on `Surface.clampTo` |
| A2 | `fadb951` | `SolidRow.clamp`, a copy of the clamp for the fast rows, used by `SolidRow.read` |
| B | `a76f1a6` | A2, and `SolidRow.read` tests alpha for 255 first |

`SolidRow.clamp c a` is `a - (a - c) * (decide (c ≤ a)).toUInt8`. The theorem `SolidRow.clamp_eq` says that it equals
`Surface.clampTo`, for every pair of bytes.

**Why A1 is slow.** `clampTo` is an `if`. Inlined into `read`, it stands inside the construction of an `Rgba`. The
compiler splits the code at each `if` and passes the finished colour to the code after it. It then no longer cancels
the structure against its fields, and allocates an `Rgba` on the heap for every pixel. The C that 26.11 edited by hand
kept the four bytes apart, so it could not show this. Without a branch there is nothing to split.

**Generated C.** The plan asks to check `Tree/Fast/Spans.c`. That file never called the clamp: it calls
`ImageRow.rows` and `SolidRow.rows`. The calls were in the pixel loops of three other files. Counted in the compiled
copies of `SolidRow.loop`:

| | baseline | A1 | A2 | B |
|---|---:|---:|---:|---:|
| `ImageRow.c`, calls of `clampTo` / allocations | 15 / 0 | 0 / 4 | 0 / 0 | 0 / 0 |
| `SolidRow.c`, calls of `clampTo` / allocations | 15 / 0 | 0 / 2 | 0 / 0 | 0 / 2 |
| `Layers.c`, calls of `clampTo` / allocations | 18 / 0 | 0 / 4 | 0 / 0 | 0 / 2 |

- In A2 each clamp of the image loop is one `cmp` and one `csel` in the machine code.
- After A2, `clampTo` is still called by the reference (`SolidRow.pixel`, `Surface.get`), by the PNG encoder, and by
  `BlendRows.c` (15 calls) and `Image.c` (6 calls), which this row does not own.

## Was arm B needed?

The plan asks for B only if the clamp still shows after A. An inlined clamp has no frame of its own in a profile, so I
measured a bound instead: A2 with the clamp of the source pixel cut out of the generated `ImageRow.c` by hand. Five
interleaved rounds of 20 frames, load 5 to 6, median of the round medians:

| Scene | A2 (ms) | without the clamp (ms) |
|---|---:|---:|
| S10.move | 7.36 | 6.34 |
| S10.scale2 | 7.29 | 6.30 |
| S10.pinch | 7.27 | 6.28 |

- That is up to 14 %, against my prediction that B would not be needed, so I built B.
- B skips the clamp for an opaque pixel in the machine code too, and is level with A2 in the first runs. So the 14 % is
  not the price of the clamp alone. I did not look for the rest.
- B has a branch in `read` again, and the mask loop and the layer loop allocate because of it. That alone speaks
  against it.

## Reproduction

- Toolchain Lean 4.36.0 with the project's flags. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB. No core pinning.
- The arms are chosen at compile time, so they are neighbouring commits, as in 19.9.

| Binary | SHA-256 |
|---|---|
| bench-base | `089e54b16533ee49828537014244d7fbb9634d6e4b77f409a077a9056faf9acd` |
| bench-A1 | `57317da8e28fdc690cc9b042339e20fd2629013606a34a1b0a7ad3d1cf738209` |
| bench-A2 | `7ace31212ef1f7b02ab04535a26b2731a68c19d5f966e84c37b6605b16be13c3` |
| bench-B | `8a021bf64ea2e056ccedb4b1bba6edda7e957a32cffbbc53ce87dc5d93118f3b` |

```sh
# For each arm: git switch --detach COMMIT && lake build bench && cp .lake/build/bin/bench BIN/bench-ARM
scripts/bench.sh --reference BIN/bench-base --candidate BIN/bench-A2 --rounds 10 --out .lake/clamp-26
scripts/perf-gate.sh --pairs .lake/clamp-26/pairs.csv
cp .lake/clamp-26/pairs.csv docs/perf/experiments/clamp-26.csv
# Afterwards, never at the same time as the timing:
scripts/profile.sh --scene S10.move --scene S10.scale2 --frames S10.move=400 --frames S10.scale2=400 --out .lake/clamp-26/profile.md
```

A paired run writes its report into the `--out` directory and does not touch `docs/perf/baseline.md`.

## Measurements

Ten paired rounds, one-minute load below 2 at the start and at most 2.3 during the run. `S1` and `S1.4k` with their
`.bgrx` twins 5 frames, `S3` and `S3.bgrx` 120, `S9` 20 seconds, the others as in the protocol. Each cell is the median of
the rounds with its 95 % interval. A positive change is worse. Observations: [`clamp-26.csv`](clamp-26.csv).

| Metric | Baseline | A2 | Change |
|---|---:|---:|---:|
| S1.ms | 1.552 [1.484, 1.600] | 1.532 [1.467, 1.553] | -1.3 % |
| S1.4k.ms | 2.129 [2.089, 2.202] | 2.152 [2.075, 2.242] | +1.1 % |
| S2.p95.ms | 0.786 [0.764, 0.819] | 0.795 [0.760, 0.834] | +1.3 % |
| S3.ms | 0.367 [0.345, 0.716] | 0.372 [0.344, 0.631] | +1.4 % |
| S3.jitter.p95.ms | 0.143 [0.072, 0.324] | 0.144 [0.070, 0.208] | +0.2 % |
| S4.p95.ms | 0.798 [0.762, 0.807] | 0.731 [0.716, 0.757] | -8.4 % |
| S5.p95.ms | 4.529 [4.363, 4.720] | 4.482 [4.374, 4.724] | -1.0 % |
| S6.fps | 2796.75 [2779.51, 2900.74] | 2846.18 [2801.14, 2929.4] | -1.8 % |
| S7.ms | 2.067 [1.881, 2.220] | 1.939 [1.865, 2.140] | -6.2 % |
| S8.ms | 24.545 [23.766, 25.395] | 24.447 [23.334, 27.31] | -0.4 % |
| idle.frames | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| idle.wakes | 0 [0, 0] | 0 [0, 0] | +0.0 % |
| memory.MiB | 25.859 [25.828, 25.875] | 26.984 [26.969, 26.984] | +4.4 % (flagged) |
| S9.cpu.pct | 0.715 [0.703, 0.738] | 0.722 [0.697, 0.733] | +1.0 % |
| S1.bgrx.ms | 2.074 [2.015, 2.152] | 2.010 [1.991, 2.101] | -3.1 % |
| S1.4k.bgrx.ms | 6.293 [6.058, 6.402] | 6.345 [6.061, 6.468] | +0.8 % |
| S3.bgrx.ms | 0.616 [0.597, 1.022] | 0.625 [0.595, 0.983] | +1.4 % |
| S3.bgrx.jitter.p95.ms | 0.107 [0.044, 0.200] | 0.123 [0.085, 0.178] | +14.4 % (flagged) |
| S4.bgrx.p95.ms | 1.385 [1.333, 1.425] | 1.335 [1.289, 1.365] | -3.6 % |
| S6.bgrx.fps | 2805.38 [2743.34, 2899.19] | 2840.95 [2810.77, 2932.15] | -1.3 % |
| S10.move.p95.ms | 15.939 [15.243, 16.733] | 7.318 [7.188, 7.926] | -54.1 % |
| S10.scale2.p95.ms | 15.820 [15.252, 17.487] | 7.248 [7.146, 7.561] | -54.2 % |
| S10.pinch.p95.ms | 15.876 [15.324, 16.356] | 7.351 [7.135, 7.847] | -53.7 % |
| S10.bgra.p95.ms | 19.016 [18.352, 19.674] | 10.390 [10.239, 10.751] | -45.4 % |

**Second stage.** The flagged scenes were measured again with three arms in rotating order: the baseline, the change and the
baseline once more. This stage was not planned. It was decided after the ten rounds, because ten rounds with [the same binary
in both arms](same-26.csv) flag scenes as well, and its rule was written down before it ran: more than 2 % worse here and the
change goes.

| Metric | Rounds | Baseline | Change | | Baseline again | |
|---|---:|---:|---:|---:|---:|---:|
| S3.bgrx.jitter.p95.ms | 40 | 0.176 [0.153, 0.194] | 0.165 [0.148, 0.200] | -6.3 % | 0.178 [0.167, 0.195] | +1.3 % |
| memory.MiB | 40 | 25.797 [25.797, 25.797] | 25.797 [25.797, 25.797] | +0.0 % | 25.797 [25.797, 25.797] | +0.0 % |

The jitter of `S3.bgrx` depends on when the system wakes the process. The memory of Counter was 25.86 MiB with one binary and
26.98 with the other in all ten rounds of the first run, and is the same in all three arms here. The binary of arm A2 is also
the baseline of [the row copies](rowcopy-26.md), where it had 26.73 MiB: the number belongs to the run and not to the code.

**First runs, not data.** Five interleaved rounds of 20 frames (S1: 10), one-minute load 5.7 to 6.4. Median of the
round medians, in ms:

| Scene | Baseline | A2 | B |
|---|---:|---:|---:|
| S10.move | 15.56 | 7.61 | 7.79 |
| S10.scale2 | 16.78 | 7.81 | 7.59 |
| S10.pinch | 16.31 | 7.82 | 7.79 |
| S10.bgra | 18.30 | 11.44 | 10.69 |
| S4 | 0.80 | 0.75 | 0.73 |
| S1 | 1.67 | 1.72 | 1.61 |

A1 was run twice for each scene, load 8 to 9: `S10.move` 32.5 and 29.9 ms where the baseline gave 17.9 and 15.9.

## Correctness

- `Proofs.image_rows`, `Proofs.solid_rows` and `Proofs.span_render` (P-1) keep their text.
- `graphics.spansRow` has two new checks: literal bytes of opaque, translucent and non-premultiplied source pixels, and
  every colour byte with every alpha against a minimum computed without `clampTo`. Both also pass on the baseline.
- On the code of A2: all 422 suites pass with every golden unchanged. `check-codegen.sh` and `check-hygiene.sh` pass.
  The three theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.
- `check-codegen.sh` looks for slow calls and not for allocations of a colour in a pixel loop, so it is no guard
  against A1.

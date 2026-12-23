# Experiment 19.13 — snapped edges without `Rat` normalisation

Follow the [experiment protocol](../protocol.md). Data: [every frame sample](layout-19.13.csv).

**Provisional verdict: admit.** Greatest common divisors were on the stack in 12.9 % of an S6 frame and are now in
1.9 %. The process CPU time of S6 falls by about 11 %. S1, S5 and S7 do not change measurably. The machine was heavily
loaded, so the final trial has to be repeated on a quiet one.

## Measured first

The sampler of [19.7](simd-19.7.md), on the control. Shares are of the samples inside the frame.

| On the stack | S6 (1,486 samples) | S1 (103) | S5 (943) | S7 (114) | S2 (141) |
|---|---:|---:|---:|---:|---:|
| `lean_nat_gcd` | 12.9 % | 6.8 % | 4.1 % | 7.0 % | 0.7 % |
| any `Rat` work, including the edge functions | 15.1 % | 9.7 % | 4.7 % | 11.4 % | 0.7 % |
| `Scale.edge`, `Scale.snapRectAt` | 11.8 % | 1.0 % | 0 | 0.9 % | 0.7 % |
| `midPt`, glyph outlines | 0 | 5.8 % | 3.3 % | 7.9 % | 0 |

The 13 % of 19.12 is confirmed for S6. S1, S2 and S7 have so few samples that their small shares are rough.

A debugger counted every call of `lean_nat_gcd` and its callers. S6 makes 2,780 per frame. The table is the whole process:

| Caller | S6, 6 frames | S1, 1 frame |
|---|---:|---:|
| all, inside the runtime | 20,879 | 5,008 |
| `Scale.edge` under `Scale.snapRectAt` in `LaidOut.buildPaint` | 15,800 | 296 |
| `Len.ofRat` in `LaidOut.decoration` | 2,295 | 48 |
| products with the scale in `LaidOut.decoration` | 1,530 | 32 |
| `ViewM.opacity` | 1,252 | 0 |
| `midPt` in `Sfnt.Glyf` | 0 | 3,420 |
| `ShapedGlyph.placement`, with its `Len.toRat` | 0 | 448 |

So the cost in layout is one function, called four times per rectangle. S1, S5 and S7 spend theirs in glyph outlines, which
this task does not own.

## Prediction, written before any timing of the candidate

- S6 frame time −9 % (−6 to −12), process CPU −8 %. S1, S5 and S7 below 1 %, not distinguishable. S2, the control, none.
- 16 rounds, arms alternating, the first scene rotating. Frames per process: S6 120, S1 5, S5 10, S7 2, S2 8.

## What changed

- `Core/Fast/EdgeInt.lean`: `edge`, `ofRat` and `roundHalf` multiply out the fraction and divide once. An edge is
  `(2·u·n + 64·d) / 128·d` for a length of `u` units at scale `n/d`. The arithmetic is on `Int`, which is exact at every
  size, so there is no 64-bit budget and no fallback.
- `Layout/Snap.lean` and `Layout/TextLeaf.lean` import it. That is the switch: `@[csimp]` selects the fast versions there
  and in every module above, `Tree/Paint.lean` included.
- `Len.toRat` keeps its division. After the change, S6 no longer calls it often enough to matter, and in S1 its callers
  are in `Text/`, below `Layout/`.

## Correctness

- `LeanGtk.Proofs.EdgeInt.{edge_exact, ofRat_exact, roundHalf_exact}` (P-1, G-3, G-4): equal to the reference for all
  inputs, with no range condition. `rounding_representation` is the reason, as in 19.12.
- `core.edgeInt` compares with renamed copies of the references: scales and lengths beyond 64 bits, every unit within
  8 px of zero at ten scales, halves of both signs.
- Generated C: `Layout/Snap.c` calls `EdgeInt_edge`. The reference `Scale.edge` is still called from `App/Scene.c`,
  `Widgets/Lazy.c` and `Widgets/TextEditor.c`; the reference rounding also in `Text/Shape.c`,
  `Layout/Frame.c`, `Anim/Transition.c`, `View/Modifiers.c`, `Style/Typography.c` and `App/Runtime.c`. The results are equal,
  so this is a matter of speed only.

## Measurements

Control `2aba0b4` (its `bench` is byte for byte the final binary of [wave 146](wave-146.md)), candidate this branch. Linux
7.0.14 aarch64 sandbox, 8 cores, 15 GB, Lean 4.36.0. **One-minute load 26 to 35**, from other builds. The ratio is the
median of 16 paired ratios, with the 4th smallest and 4th largest in brackets. Time is the median frame of a process; CPU
is the whole process, start-up included.

| Scene | Frame, control → candidate | Paired ratio | CPU | Paired ratio |
|---|---:|---:|---:|---:|
| S6 | 1.910 → 1.626 ms | 0.849 [0.825, 0.921] | 340.0 → 306.8 ms | 0.889 [0.880, 0.927] |
| S1 | 8.674 → 7.466 ms | 1.000 [0.865, 1.345] | 77.3 → 76.8 ms | 0.998 [0.979, 1.023] |
| S5 | 8.639 → 9.496 ms | 0.989 [0.915, 1.263] | 148.0 → 147.7 ms | 0.993 [0.975, 1.013] |
| S7 | 11.633 → 14.875 ms | 1.094 [0.901, 1.806] | 65.5 → 65.1 ms | 0.987 [0.957, 1.008] |
| S2, control | 6.591 → 4.855 ms | 0.875 [0.408, 0.981] | 65.8 → 65.8 ms | 1.002 [0.965, 1.026] |

- **The frame times are not reliable at this load.** The control scene S2 "improves" by 12 % although its CPU time does
  not move. The −15 % of S6 must be read with that in mind; its CPU time is the evidence.
- S6 gains slightly more CPU time than predicted. The other scenes behave as predicted.

After the change S6 makes 354 calls of `lean_nat_gcd` per frame instead of 2,780. The edge functions are on the stack in
0.4 % of 1,355 samples instead of 11.8 %.

## Why the first S6 publication converts 7,200 paths for 50 inputs

50 layers × 6 × 6 pixels × 4 bytes = 7,200. `Layers.source` in `Graphics/Fast/Layers.lean` is written as "build the mask,
then return a function of the pixel". The compiler turns it into one function that also takes the pixel, so the mask is
built again on every call. `Image.ofFn` calls it once per byte. The comment there says the mask is compiled once; the
generated C, where `Layers_source` has three arguments, says otherwise. It happens on every cold capture of a layer, not
only in the benchmark, and grows with the square of the layer's area.

The file belongs to task 19.14, so it is not changed here. [A patch](layout-19.13.layers.patch) builds the mask as a value
in `capture` and passes it to the sampler, with `source_eq` proved again. It was built and tried, then reverted:

- conversions for the 50 captures: 7,200 → 50;
- CPU time of a process that starts and renders one S6 frame: 103.9 → 47.2 ms, medians of 12 alternating pairs, with a gain
  in every pair (53 to 63 ms). The candidate of this task was the control.

The full test suite was not run on the patch. No timed scene shows the gain, because the first publication is not timed.

## Not done

- A quiet repeat with all scenes of `scripts/bench.sh`.
- `midPt` in the glyph outline reader (`Text/Font/Outline.lean`), 76 % of the 4,500 divisors left in S1: half of an integer sum needs none.
- `LaidOut.decoration` in `Tree/Paint.lean` multiplies constants by the scale for every node, and `ViewM.opacity` rounds
  an opacity in `Rat`. Together they are nearly all of the 354 calls left per S6 frame.

## To repeat it

Build `bench` at `2aba0b4` and on this branch, then

```sh
scripts/bench.sh --reference /tmp/bench-control --candidate /tmp/bench-candidate --rounds 16 --out .lake/layout-19.13
```

The data here came from a small driver that also records the CPU time of each process (`wait4`).

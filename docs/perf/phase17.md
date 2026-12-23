# Phase 17 verification

Commit `4f3815a52333ecdd9753b728acfaab4307f2b6fd` on Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41.
Toolchain `leanprover/lean4:v4.36.0`. Logical CPUs 8.
Collection started at 2026-12-23T13:01:20.319365+00:00.

## Collection

Run the [quiet-host wrapper](experiments/png-16.9c.md) with `python3 -I /tmp/gtk-quiet.py --reference .lake/build/bin/bench --rounds 10 --frames S3=240 --frames S6=240 --out .lake/phase17-final --report docs/perf/phase17.md`.

Measured 10 rounds. Each round rotates the first scene by one.
Frame counts per round (seconds for S9) S1 × 1, S1.4k × 1, S2 × 20, S3 × 240, S4 × 20, S5 × 20, S6 × 240, S7 × 2, S9 × 5. Counter runs once per arm and round under private Xvfb.

Raw observations and execution order are in `.lake/phase17-final/raw.csv`. The run manifest is `.lake/phase17-final/manifest.json`.

- Reference `.lake/build/bin/bench`, SHA-256 `7957d42961b563484ea3f2ebeb45e1b185451c9d847bd417e3a153880e3d62c1`

## Measurements

S2, S3 jitter, S4 and S5 use nearest-rank p95 per round. S6 divides frames by total measured seconds. Other multi-frame times use the within-round median. S3 and S4 each discard one changed frame after setup. S1 uses cold frames. S1–S7 time CPU presentation preparation. S8 observes Counter on X11. S9.cpu.pct estimates the percentage of one core from the median elapsed render time per second of offline audio after one warm-up second. Each second mixes eight looping mono 44.1 kHz voices to stereo 48 kHz.

Each cell gives the median across rounds and a central 95% interval using binomial order statistics. See [the protocol](protocol.md).

| Metric | reference |
|---|---:|
| S1.ms | 12.493334 [11.952917, 13.724208] |
| S1.4k.ms | 14.172479 [13.942625, 16.938833] |
| S2.p95.ms | 4.270438 [4.157625, 4.430833] |
| S3.ms | 0.378354 [0.351604, 1.164876] |
| S3.jitter.p95.ms | 2.057730 [1.952483, 4.827275] |
| S4.p95.ms | 7.314416 [7.252333, 8.072625] |
| S5.p95.ms | 7.236938 [7.031792, 7.472209] |
| S6.fps | 427.005724 [418.350485, 433.294657] |
| S7.ms | 12.436948 [12.251125, 12.669854] |
| S8.ms | 29.623000 [28.650584, 32.961500] |
| idle.frames | 0.000000 [0.000000, 0.000000] |
| idle.wakes | 0.000000 [0.000000, 0.000000] |
| memory.MiB | 24.406250 [24.390625, 24.406250] |
| S9.cpu.pct | 0.731989 [0.709921, 0.761417] |

Maximum idle activity for reference over a five-second sample was 0 frames and 0 wake-ups.

## Verification

The [ten rounds](phase17.csv) meet the phase thresholds. S2, S4 and S5 use the median of the frame p95 values, with a limit of 8 ms. S7 uses a 16 ms limit. S4 has the smallest margin and the upper end of its interval crosses 8 ms. All ten five-second idle observations were quiet. S1 and S3 jitter remain above their final targets.

Run `scripts/profile.sh --reference .lake/build/bin/bench --frames S3=120 --interval-ms 10 --out docs/perf/phase17-profiles.md` for the [separate all-thread profiles](phase17-profiles.md). The measured executable matches the accepted [20-pair comparison](experiments/native-17.2j.md), including PR #20 and S9. See the [opt-in sessions](experiments/sessions.md) for separate placement, keyed update and pointer motion timings.

The compiled `.lake/build/bin/fuzz diff 15000 20261223 0` campaign compared each retained frame and replayed upload against a cold per-pixel evaluation. The negative control deliberately changes a byte. To reproduce one scene use `lake exe fuzz diff 1 20261223 INDEX`.

```text
diff seed=20261223 start=0 scenes=15000 frames=104468 negativeControl=passed
```

### Proof coverage

The registered statements in [specs.csv](../../specs.csv) include the following checks.

| Component | Reference agreement or bound |
|---|---|
| Retained nodes and keyed updates | IncrementalPaint, IncrementalPaintFrame, IncrementalReconcile, KeyedMoves, UpdateSession |
| Damage, uploads and occlusion | IncrementalFrame, PartialPresent, PackedTransfer, Occlusion |
| Translation and animation | Tiles, Scroll, PageShift, ScrollFrame, RowBlocks, Layers, LayerFrame |
| Placement and list work | LayoutCache, Relayout, LayoutSession, LazyWork |
| Text | IncrementalText, IncrementalShape, IncrementalEditor, EditorReflow, PreparedControl, PropertyStartup, FastGrapheme, AppendEdit, FastBoundaries, FastSegments |
| Events and accessibility | Coalescing, IncrementalInput, IncrementalA11y |

Use the [migration notes](../migration/editor-control.md) for prepared editors and runtime records. Motion reduction requires an explicit choice. Custom observers that depend on every position must keep every sample.

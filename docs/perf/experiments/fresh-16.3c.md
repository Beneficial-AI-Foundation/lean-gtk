# Certified fresh canvas and packed blend rows

## Prediction before collection

On 2026-12-22 OpenAI Codex predicted at least 2× better S1 latency than production. The [first span trial](spans-16.2d2.md) normalized every damaged pixel, including the pixels of a fresh solid surface. Here the fresh branch starts with a proved premultiplied canvas, skips normalization, and applies bounded spans with packed source-over. Raw input still uses the general path. Both paths use prepared image grids. The direct indexed blit stays unchanged.

Follow the [protocol](../protocol.md) with ten rotating rounds, alternating arms and all 13 metrics. Keep one cold settings frame per size, 20 frames for S2, S4 and S5, two for S7. Extend S3 and S6 to 240 frames per round to reduce the influence of single scheduling delays on p95 jitter and sustained throughput. Discard one changed warm-up in S3 and S4. Stop on correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Use the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable.

Both arms start at `2a40f91df0ffdb2d7968214d963c73defd829f50`. Apply this generator only to the trial arm before building.

```python
from pathlib import Path
p = Path('LeanGtk/App/Fast/Surface.lean')
source = p.read_text()
old = 'p.render (.ofRect p.visualBounds) (FastSolid.image t.w t.h t.background)'
new = 'Spans.renderFresh p (.ofRect p.visualBounds) t.w t.h t.background'
assert source.count(old) == 1
p.write_text('import LeanGtk.Tree.Fast.Spans\n' + source.replace(old,new).replace(
    'rw [clippedRaster,PaintedTree.render_eq', 'rw [clippedRaster,← Spans.renderFresh_eq,PaintedTree.render_eq'))
p = Path('LeanGtk/App/Frame.lean')
source = p.read_text()
i = source.index('namespace LeanGtk')
p.write_text('import LeanGtk.Tree.Fast.Spans\n' + source[:i] +
    'attribute [local csimp] LeanGtk.Spans.renderGrid_eq\n\n' + source[i:])
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk103-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/fresh103
scripts/perf-gate.sh --pairs .lake/fresh103/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk103-arm/.lake/build/bin/bench --interval-ms 10 --out .lake/profile103.md
```

## Verdict

**Rejected.** Median S1 improved from 43.09 to 13.76 ms. S3 time and jitter worsened by 6.42% and 8.01%. Both crossed the rejection threshold. The production path remains unchanged. The trial cannot establish a speedup from SWAR alone. Its measured improvement includes fewer pixel visits and removal of the normalization pass. See [paired metrics](fresh-16.3c.csv) and [separate all-thread profiles](fresh-16.3c-profiles.md).

Both arms passed 279 suites including CPU goldens, 462 differential frames with a negative control and the generated C guard. Generated C calls Spans.renderFresh in clippedRaster and Spans.renderGrid in Frame. The substitution proofs are Spans.renderFresh_eq and Spans.renderGrid_eq. S3 uses the direct integer blit. Its profile recorded just 20 stops per arm, dominated by reference generation during setup. These samples provide insufficient evidence to attribute the S3 difference to a particular function.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 43.0902 [37.8238, 49.4713] | 13.7638 [13.1351, 18.8915] | -68.0582% | ok
S1.4k.ms | 38.8633 [37.6075, 45.2583] | 14.2785 [13.708, 16.8128] | -63.2596% | ok
S2.p95.ms | 132.076 [129.308, 135.497] | 40.7516 [40.3122, 41.5297] | -69.1453% | ok
S3.ms | 1.85302 [1.54471, 2.58065] | 1.97207 [1.26748, 2.70538] | +6.42477% | REGRESSION
S3.jitter.p95.ms | 1.89375 [1.58506, 4.26202] | 2.0455 [1.6609, 4.13448] | +8.01301% | REGRESSION
S4.p95.ms | 8302.41 [8219.24, 8428.98] | 605.715 [598.101, 634.037] | -92.7043% | ok
S5.p95.ms | 90.3088 [88.7685, 93.7388] | 83.2084 [81.0893, 86.0506] | -7.8624% | ok
S6.fps | 115.711 [112.914, 117.205] | 116.081 [114.004, 119.52] | -0.319755% | ok
S7.ms | 38.5366 [37.5935, 41.6612] | 12.898 [12.6116, 13.134] | -66.5306% | ok
S8.ms | 20.1496 [19.8125, 20.9328] | 14.3759 [13.9826, 15.2925] | -28.654% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.125 [22.125, 22.1406] | 22.1719 [22.1719, 22.1719] | +0.211864% | ok
```

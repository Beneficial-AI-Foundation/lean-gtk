# Span composition and prepared image grids

## Prediction before collection

On 2026-12-22 OpenAI Codex predicted at least a 2× improvement in S1 through bounded mask passes and solid rectangle copies. S4 should also improve by at least 2× because grid preparation moves the diagonal inverse and source bounds out of the pixel loop. This tests the combined path, including Blend.rows. It cannot assign a speedup to the blend instructions in isolation.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds, alternating arms, one cold frame per settings size, 20 frames each for S2 through S5, 40 for S6 and two for S7. Discard one changed warm-up in S3 and S4. Keep all 13 metrics. Stop for correctness or collection failure. Reject regressions over 2%.

## Reproduction

Build both arms from `7b55ad2dab50a80c39c1a26e68045d31345881ed` with pinned assets. Run this generator in the candidate checkout only, then run `lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh`. The generated C calls Spans.renderGrid in the fresh, damaged and clipped paths. The substitution uses the theorem `Spans.renderGrid_eq`.

```python
from pathlib import Path
for file in ['Frame','Fast/Surface']:
    p = Path('LeanGtk/App/'+file+'.lean')
    source = p.read_text()
    i = source.index('namespace LeanGtk')
    p.write_text('import LeanGtk.Tree.Fast.Spans\n' + source[:i] +
        'attribute [local csimp] LeanGtk.Spans.renderGrid_eq\n\n' + source[i:])
```

```sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk101-arm/.lake/build/bin/bench --out .lake/spans101
scripts/perf-gate.sh --pairs .lake/spans101/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk101-arm/.lake/build/bin/bench --interval-ms 10 --out .lake/profile101.md
```

## Verdict

**Rejected.** S3 pacing jitter rose from 4.074 to 4.767 ms at p95, a 16.99% regression. The overlapping intervals and the direct indexed path bypassing the span renderer make attribution uncertain. The same rule applies regardless. The production build retains its original dispatch. Both arms passed 276 suites including CPU goldens, the 462-frame differential test with negative control and the generated C guard.

The candidate reached a median cold S1 of 21.570 ms, just under one tenth of the phase 15 baseline. This does not meet the milestone on the production path. S4 p95 dropped from 11.54 s to 584 ms. In the [separate profiles](spans-16.2d2-profiles.md), the reference spent 2780 of 2817 S4 stops in Surface.mapRegion. The candidate needed 140 stops with the same interval. Both arms showed one busy thread and two mostly waiting threads. The cold frame intervals were wide. The [ten paired rounds](spans-16.2d2.csv) include every observation used for the verdict.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 49.5602 [41.5366, 213.525] | 21.5698 [15.3724, 87.7853] | -56.4775% | ok
S1.4k.ms | 38.4483 [36.3148, 228.046] | 16.847 [15.6015, 94.7963] | -56.1828% | ok
S2.p95.ms | 123.432 [120.014, 757.689] | 38.8929 [37.5806, 243.097] | -68.4904% | ok
S3.ms | 1.63939 [1.47879, 1.73206] | 1.61383 [1.38148, 1.81198] | -1.55862% | ok
S3.jitter.p95.ms | 4.07446 [2.98002, 5.85164] | 4.76663 [4.31657, 5.74682] | +16.9879% | REGRESSION
S4.p95.ms | 11537.7 [8113.98, 12365.9] | 584.184 [562.444, 911.805] | -94.9367% | ok
S5.p95.ms | 105.996 [86.1192, 187.298] | 101.979 [76.9053, 131.387] | -3.78983% | ok
S6.fps | 93.4005 [70.5606, 120.552] | 93.4163 [66.8367, 123.081] | -0.0168464% | ok
S7.ms | 48.2894 [36.1134, 63.2542] | 19.1315 [14.8128, 25.2751] | -60.3815% | ok
S8.ms | 21.5654 [19.8702, 26.7846] | 15.6714 [14.4605, 80.9866] | -27.3308% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.125 [22.125, 22.1406] | 22.1719 [22.1562, 22.1719] | +0.211864% | ok
```

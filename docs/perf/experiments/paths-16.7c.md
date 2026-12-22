# Integer cubic fill and stroke subdivision

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect a 3% improvement on S1 through fewer endpoint evaluations and integer additions in cubic strokes. Straight segments are unchanged. The selectors are FastFlatten.flattenPath_eq and FastStroke.strokePath_eq.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `196284357ea837e36fbed46065e3d739e6313b53`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
for file,anchor in [('Graphics/Denote','namespace LeanGtk\n'),('Tree/Fast/Spans','namespace LeanGtk.Spans\n')]:
    p = Path('LeanGtk/'+file+'.lean')
    source = p.read_text()
    assert anchor in source
    p.write_text('import LeanGtk.Graphics.Fast.Flatten\nimport LeanGtk.Graphics.Fast.Stroke\n' +
      source.replace(anchor, anchor +
        'attribute [local csimp] LeanGtk.Raster.FastFlatten.flattenPath_eq\n' +
        'attribute [local csimp] LeanGtk.Raster.FastStroke.strokePath_eq\n',1))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk117-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/paths-16.7c117
scripts/perf-gate.sh --pairs .lake/paths-16.7c117/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk117-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile117.md
```

## Verdict

Rejected. The [first pass](paths-16.7c-initial.csv) overlapped a load spike during rounds 8–10. Repeat these three complete rounds with --resume after load subsides. The replacement rounds peaked at 1.63. The final S1 speedup of 1.97% fell short of the predicted 3%. S6 throughput regressed 2.32% and Counter startup regressed 4.94%. Generated C confirmed FastFlatten.flattenPath and FastStroke.strokePath at the trial call sites. The original paths remain active.

See the [paired observations](paths-16.7c.csv) and [separate profiles with executable hashes](paths-16.7c-profiles.md). The maximum one-minute load sampled every 30 seconds was 12.46. Both arms passed 297 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 13.1371 [12.4213, 16.5379] | 12.8785 [12.4705, 14.1589] | -1.96913% | ok
S1.4k.ms | 15.1087 [14.3695, 16.0614] | 14.5152 [13.9993, 17.0929] | -3.9286% | ok
S2.p95.ms | 44.5769 [41.3992, 45.9593] | 42.4506 [41.3395, 46.7996] | -4.76985% | ok
S3.ms | 0.51324 [0.409353, 1.03254] | 0.465146 [0.436062, 0.9615] | -9.37067% | ok
S3.jitter.p95.ms | 1.72611 [0.617148, 1.99015] | 1.62015 [1.3821, 1.76648] | -6.13865% | ok
S4.p95.ms | 632.234 [608.34, 649.886] | 619.993 [598.255, 649.7] | -1.93628% | ok
S5.p95.ms | 86.2082 [81.6531, 97.6492] | 87.2951 [83.9438, 96.1967] | +1.26083% | ok
S6.fps | 114.209 [110.272, 118.571] | 111.562 [105.682, 119.068] | +2.31739% | REGRESSION
S7.ms | 12.8854 [12.7375, 13.7554] | 12.7127 [12.5087, 13.5933] | -1.34018% | ok
S8.ms | 13.7106 [13.1762, 14.6993] | 14.3874 [13.7161, 15.073] | +4.93658% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1875 [22.1719, 22.1875] | 22.1406 [22.1406, 22.1406] | -0.211268% | ok
```

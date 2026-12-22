# Bounded atlas in each glyph run

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect no S1 speedup. Within a run, different device positions typically prevent reuse of a glyph mask. A 256×256 page with 128 entries and 4096 outline commands per entry is scoped to the run. A future persistent cache spanning frames could have different hit rates. Use AtlasCache.render_eq to establish whole-run equality.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `9926db990a137389d04b33cd56543cf4ffc8ce08`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p = Path('LeanGtk/Tree/Fast/Spans.lean')
s = 'import LeanGtk.Text.Fast.AtlasRender\n' + p.read_text()
i = s.index('  | .glyphRun gs paint =>')
j = s.index('  | other =>',i)
s = s[:i] + '''  | .glyphRun gs paint =>
    ((AtlasCache.empty 256 256 128 4096).render ⟨gs, paint⟩ clip s).1
''' + s[j:]
i = s.index('  · next gs paint =>')
j = s.index('  · rw [(prep d).property]',i)
s = s[:i] + '''  · next gs paint =>
    rw [AtlasCache.render_eq, LeanGtk.render]
    exact map_after s outer clip f _ _ sub (by intros; rfl)
''' + s[j:]
p.write_text(s)
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk116-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/atlas-16.6d116
scripts/perf-gate.sh --pairs .lake/atlas-16.6d116/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk116-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile116.md
```

## Verdict

Rejected. The [first pass](atlas-16.6d-initial.csv) regressed S1 by 8.21%. Load rose during rounds 3–5 and 8–10. Repeating these rounds in full with --resume yielded an 8.24% S1 regression and still saw load up to 6.51. The host was shared, so exact timings are uncertain. Neither pass supports adoption. Generated C called AtlasCache.render. Two GDB stops per cold arm are too few for attribution. This trial does not test keeping the page across frames.

See the [paired observations](atlas-16.6d.csv) and [separate profiles with executable hashes](atlas-16.6d-profiles.md). The maximum one-minute load sampled every 30 seconds was 6.77. Both arms passed 297 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.9135 [12.6337, 14.1331] | 13.977 [13.5299, 14.9284] | +8.23571% | REGRESSION
S1.4k.ms | 15.2738 [14.2646, 17.7489] | 15.7153 [15.2614, 17.2401] | +2.89084% | REGRESSION
S2.p95.ms | 42.6154 [42.0415, 45.924] | 43.0811 [40.9187, 46.9714] | +1.09272% | ok
S3.ms | 0.439594 [0.39175, 0.519354] | 0.436895 [0.414292, 0.522541] | -0.613805% | ok
S3.jitter.p95.ms | 1.60498 [0.790601, 2.37573] | 1.79904 [1.1881, 2.11157] | +12.0915% | REGRESSION
S4.p95.ms | 627.788 [609.62, 686.23] | 634.115 [613.222, 662.232] | +1.00783% | ok
S5.p95.ms | 96.8146 [84.2592, 109.652] | 93.4298 [83.6982, 110.429] | -3.49624% | ok
S6.fps | 112.246 [106.964, 114.088] | 111.704 [104.811, 116.711] | +0.482709% | ok
S7.ms | 13.1275 [12.4898, 14.8858] | 13.7712 [13.4069, 15.8199] | +4.90327% | REGRESSION
S8.ms | 13.8442 [13.4135, 16.1782] | 14.5299 [13.9209, 15.9963] | +4.95319% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.4688 [22.3125, 22.5] | 22.75 [22.75, 22.75] | +1.25174% | ok
```

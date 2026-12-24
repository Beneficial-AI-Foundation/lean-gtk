# Combine page scrolling and size-sensitive damage repaint (17.2d and 17.3e)

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect S2 below 8 ms, S4 much faster from translating 1056 rows and redrawing 24, S6 close to baseline because non-page targets below 65536 pixels (256 KiB RGBA) avoid the extra damage pass. S4 strip sampling and narrow upload copies may still exceed 8 ms. Use the whole front already available to the presenter. Tile retention remains optional and is checked by the scroll suite.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `a77b682aa652c75043c648b6b41a4407d3a86487`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p=Path('LeanGtk/App/Fast/Scroll.lean')
s=p.read_text().replace('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.Frame')
needle='| none => reuseChoice target (some b) f'
assert s.count(needle)==1
s=s.replace(needle,'''| none =>
      -- On small surfaces the extra damage pass costs more than it saves.
      if target.w * target.h < 65536 then reuseChoice target (some b) f
      else incrementalChoice target (some b) f''')
p.write_text(s)
p=Path('LeanGtk/App/Runtime.lean')
s=p.read_text()
assert 'import LeanGtk.App.Fast.Reuse' in s and 'Presentation.present_eq_reusePresent' in s
p.write_text(s.replace('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.Scroll').replace('Presentation.present_eq_reusePresent','Presentation.present_eq_scrollPresent'))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk124-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/scroll-17.2d124
scripts/perf-gate.sh --pairs .lake/scroll-17.2d124/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk124-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile124.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. S2 and S4 median p95 meet the 8 ms target, though the S4 interval extends above it. S3 jitter rose by 11.63% and S6 throughput fell by 2.83%. Both fail the 2% limit despite overlapping intervals. Runtime.c selected scrollPresent. The small-surface fallback still pays for page detection, and the S6 profile includes 189 hits in the ordinary presenter. Next dispatch before detection for small canvases and direct nearest blits. The peak load below includes time spent waiting for quiet between pairs.

See the [paired observations](scroll-17.2d.csv) and [separate profiles with executable hashes](scroll-17.2d-profiles.md). The maximum one-minute load sampled every 30 seconds was 35.56. Both arms passed 309 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 13.0612 [12.448, 14.467] | 12.7185 [12.5363, 13.6747] | -2.62372% | ok
S1.4k.ms | 14.6899 [14.1395, 16.955] | 14.8059 [14.0512, 16.1545] | +0.789944% | ok
S2.p95.ms | 43.6935 [40.9192, 47.4645] | 4.61165 [4.24563, 5.16667] | -89.4455% | ok
S3.ms | 0.453958 [0.42227, 0.827542] | 0.456219 [0.42927, 0.542917] | +0.497898% | ok
S3.jitter.p95.ms | 1.89054 [1.51282, 2.36669] | 2.11044 [1.6226, 2.3154] | +11.6316% | REGRESSION
S4.p95.ms | 660.516 [601.452, 762.075] | 7.875 [7.61517, 8.8965] | -98.8078% | ok
S5.p95.ms | 91.6072 [83.797, 114.641] | 89.9241 [80.2147, 119.885] | -1.83737% | ok
S6.fps | 114.051 [74.3982, 118.085] | 110.824 [80.2962, 116.77] | +2.83011% | REGRESSION
S7.ms | 13.2138 [12.6133, 14.7335] | 13.2277 [12.4647, 15.3848] | +0.105239% | ok
S8.ms | 14.1269 [13.231, 20.1753] | 13.7954 [13.3905, 14.8524] | -2.34659% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1875 [22.1719, 22.1875] | 22.1562 [22.1406, 22.1719] | -0.140845% | ok
```

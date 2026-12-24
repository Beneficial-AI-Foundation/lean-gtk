# Damage-driven runtime repaint

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect a lower S2 and S5 p95 from packed clears and premultiplied spans on changed frames. A second damage comparison may offset gains and S4 may remain expensive when the upload hull covers almost all pixels. Expect unchanged S3 row reuse.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `24f42e1bb8d8153dd5d6fca9ef58c7900afaf956`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p=Path('LeanGtk/App/Runtime.lean')
s=p.read_text()
assert 'import LeanGtk.App.Fast.Reuse' in s and 'Presentation.present_eq_reusePresent' in s
p.write_text(s.replace('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.Frame').replace('Presentation.present_eq_reusePresent','Presentation.present_eq_incrementalPresent'))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk123-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/damage-17.2c123
scripts/perf-gate.sh --pairs .lake/damage-17.2c123/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk123-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile123.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. S2 meets 8 ms but S6 throughput fell 9.51%, S1 grew 2.10% and S3 jitter rose 5.08%. S6 has 127 inclusive incrementalChoice hits across 169 active samples. Its small surface does little pixel work to amortize the extra damage computation. Keep the original path on small surfaces in the next candidate. Runtime.c called incrementalPresent. On the candidate, scripts/x11-smoke.sh verified exact initial and updated counter screenshots and 113.39 RGB24 frames per second. scripts/x11-windows.sh passed independent window, resize, close and reopen checks. The registered PartialPresent suite also exercised four offset requests and fallback.

See the [paired observations](damage-17.2c.csv) and [separate profiles with executable hashes](damage-17.2c-profiles.md). The maximum one-minute load sampled every 30 seconds was 5.76. Both arms passed 309 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.649 [12.3839, 15.209] | 12.915 [12.3691, 16.3512] | +2.10326% | REGRESSION
S1.4k.ms | 14.7683 [13.9649, 16.5525] | 14.8271 [14.0859, 15.4617] | +0.39838% | ok
S2.p95.ms | 41.9612 [41.0681, 43.9225] | 4.25538 [4.21638, 4.60096] | -89.8588% | ok
S3.ms | 0.490896 [0.409729, 0.92175] | 0.495635 [0.43102, 0.899917] | +0.965429% | ok
S3.jitter.p95.ms | 2.16167 [1.60794, 2.44052] | 2.2715 [1.79102, 2.41564] | +5.08073% | REGRESSION
S4.p95.ms | 598.78 [588.523, 706.17] | 384.193 [371.025, 799.294] | -35.8373% | ok
S5.p95.ms | 87.4045 [83.0088, 99.9388] | 86.345 [82.5743, 98.3011] | -1.2122% | ok
S6.fps | 116.896 [109.752, 117.769] | 105.781 [97.0498, 108.225] | +9.5083% | REGRESSION
S7.ms | 13.0683 [12.7578, 16.2949] | 13.0433 [12.2555, 15.56] | -0.190747% | ok
S8.ms | 13.8641 [13.6251, 16.0323] | 14.0196 [13.3471, 15.2596] | +1.12176% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1797 [22.1719, 22.1875] | 22.1875 [22.1719, 22.2031] | +0.0352237% | ok
```

# Nested damage in equal rectangular clips (PR #20)

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Compare the exact PR #20 revision against our phase 17 branch including sound. Expect fewer changed pixels in nested controls and lower S5 paint cost. Many moving siblings may increase damage comparison or region membership work on S2 and S6. S3 and S4 need particular verification because their image content moves or changes at each tick. This is a comparison of the incoming fix alone. No other compiler selectors or application wiring change.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 14 metrics including S9 (five timed seconds of eight-voice mixing after one warm-up second). Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `dd27331ca12f3298d5674d4838a84b0d2c40cadd`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
import subprocess
head='7af41a69b05d8299c8afc595d702748895c1afcc'
for name in ['LeanGtk/Graphics/Damage.lean','Tests/Graphics/Damage.lean','Tests/X11/Multi.lean']:
    p=Path(name)
    assert p.read_bytes()==subprocess.check_output(['git','show',head+'^:'+name])
    p.write_bytes(subprocess.check_output(['git','show',head+':'+name]))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk134-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/nested-17.13134
scripts/perf-gate.sh --pairs .lake/nested-17.13134/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk134-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile134.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

The incoming PR alone fails the performance criteria on the pre-existing renderer. S2 p95 rose 191.26%, S4 rose 27.86%, S3 jitter rose 6.52% and S6 lost 40.58% of its throughput. The S2 profile repeatedly samples GRegion membership inside pixel loops. A single changed control differs from the many moving siblings in these scenes. The upstream hover results do not predict broad repaint cost. Include this exact revision as a dependency of phase 17 per the user request. Evaluate the combined path against the pre-PR control before calling it a speedup. Phase 17 uses the clipped upload hull for incremental raster work, retaining the nested damage for publication.

See the [paired observations](nested-17.13.csv) and [separate profiles with executable hashes](nested-17.13-profiles.md). The maximum one-minute load sampled every 30 seconds was 13.34. Both arms passed 348 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.3768 [12.2295, 12.7025] | 12.3825 [12.1831, 12.7359] | +0.0462882% | ok
S1.4k.ms | 14.3489 [13.9739, 15.201] | 14.3174 [13.7949, 14.9893] | -0.219818% | ok
S2.p95.ms | 42.1886 [40.7368, 45.4346] | 122.878 [118.687, 136.562] | +191.26% | REGRESSION
S3.ms | 0.454 [0.389084, 0.911312] | 0.424792 [0.3735, 0.91625] | -6.43359% | ok
S3.jitter.p95.ms | 4.71437 [4.21106, 5.10573] | 5.02171 [4.60757, 5.31177] | +6.51915% | REGRESSION
S4.p95.ms | 603.868 [595.759, 616.43] | 772.088 [757.357, 783.609] | +27.857% | REGRESSION
S5.p95.ms | 80.9733 [79.4436, 85.2113] | 82.3808 [79.5561, 83.3538] | +1.73828% | ok
S6.fps | 117.032 [115.223, 119.1] | 69.5429 [66.9345, 72.2733] | +40.5781% | REGRESSION
S7.ms | 12.612 [12.4797, 13.0871] | 12.5489 [12.4098, 13.1447] | -0.500103% | ok
S8.ms | 31.9489 [31.2887, 33.6978] | 32.1903 [31.265, 34.9388] | +0.755438% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 24.2656 [24.25, 24.2812] | 24.2656 [24.25, 24.2812] | +0% | ok
S9.cpu.pct | 0.737462 [0.716562, 0.763367] | 0.721659 [0.705491, 0.75145] | -2.14298% | ok
```

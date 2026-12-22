# Reuse of identical source rows at 3× zoom

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect a 25% S3 toolkit improvement because most adjacent source rows at the same vertical position are identical across frames. Check both sources for opacity, compare row bytes, and copy expanded rows only on equality. The presentation selector is Presentation.present_eq_reusePresent.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `46fb86d4677c56c0712118d7d8b208eb9035c365`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p = Path('LeanGtk/App/Runtime.lean')
source = p.read_text()
assert source.count('Presentation.present_eq_surfacePresent') == 1
p.write_text(source.replace('import LeanGtk.App.Fast.Surface', 'import LeanGtk.App.Fast.Reuse')
    .replace('Presentation.present_eq_surfacePresent', 'Presentation.present_eq_reusePresent'))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk113-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/reuse-16.4p113
scripts/perf-gate.sh --pairs .lake/reuse-16.4p113/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk113-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile113.md
```

## Verdict

Adopt. S3 toolkit time dropped 44.64% to 1.513 ms. The 95% interval of 1.484–1.558 ms is below 2 ms. The largest regression was 1.01% on S1, which still runs in 15.573 ms against the 218.43 ms baseline. S3 jitter remains at 4.531 ms, above the phase 19 target. Nonwaiting S3 thread observations dropped from 49 to 38. Generated C calls Presentation.reusePresent and the production benchmark is byte-identical to the trial binary.

See the [paired observations](reuse-16.4p.csv) and [separate profiles with executable hashes](reuse-16.4p-profiles.md). The maximum one-minute load sampled every 30 seconds was 1.91. Both arms passed 297 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 15.4172 [12.6659, 19.6383] | 15.5726 [12.5957, 19.3017] | +1.00807% | ok
S1.4k.ms | 15.0642 [14.0195, 16.6511] | 14.8766 [14.1156, 15.8392] | -1.24536% | ok
S2.p95.ms | 39.4478 [38.9438, 40.0027] | 39.0654 [38.2345, 40.0499] | -0.969476% | ok
S3.ms | 2.73296 [2.66123, 2.80862] | 1.513 [1.48435, 1.55846] | -44.6387% | ok
S3.jitter.p95.ms | 4.56135 [4.45582, 5.04444] | 4.53096 [4.41357, 4.5946] | -0.666272% | ok
S4.p95.ms | 578.057 [567.245, 588.95] | 575.092 [569.073, 577.803] | -0.512997% | ok
S5.p95.ms | 80.0645 [78.0877, 80.701] | 78.0836 [77.3162, 80.0987] | -2.47405% | ok
S6.fps | 121.219 [120.025, 122.327] | 121.545 [119.581, 122.783] | -0.268632% | ok
S7.ms | 12.5815 [12.2067, 12.9306] | 12.5141 [12.2904, 12.8339] | -0.535261% | ok
S8.ms | 14.1518 [13.093, 15.3] | 14.1028 [12.7967, 15.0523] | -0.34639% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1719 [22.1406, 22.1875] | 22.1875 [22.1719, 22.1875] | +0.0704722% | ok
```

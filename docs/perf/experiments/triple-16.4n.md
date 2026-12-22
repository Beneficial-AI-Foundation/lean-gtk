# Machine-word cursor for 3× image rows

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect a 10% improvement in S3 toolkit time and a median below 2 ms. The candidate moves input bounds checks outside the pixel loop and avoids three channel clamps for opaque pixels. The selector is Image.Fast.TripleCursor.row_eq.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `ce24d281f8bc0d7b2084c42f637afe1eaa8152b8`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p = Path('LeanGtk/Graphics/Fast/Image.lean')
s = p.read_text()
anchor = 'private def tripleBytes'
assert s.count(anchor) == 1
p.write_text('import LeanGtk.Graphics.Fast.TripleCursor\n' + s.replace(
    anchor, 'attribute [local csimp] TripleCursor.row_eq\n\n' + anchor))
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk110-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/triple-16.4n110
scripts/perf-gate.sh --pairs .lake/triple-16.4n110/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk110-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile110.md
```

## Verdict

Rejected. S3 fell 3.09% to 2.689 ms, missing both predictions. Counter launch regressed 2.38%. The generated C called TripleCursor.row. Of 481 reference and 487 candidate S3 thread observations, 433 and 439 respectively had wait symbols. Neither profile establishes a reduction in pixel expansion cost. The default remains Triple.row.

See the [paired observations](triple-16.4n.csv) and [separate profiles with executable hashes](triple-16.4n-profiles.md). The maximum one-minute load sampled every 30 seconds was 2.04. Both arms passed 291 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 15.5402 [12.6836, 19.6169] | 15.4376 [12.5134, 19.6904] | -0.659983% | ok
S1.4k.ms | 15.414 [13.972, 16.4051] | 14.7273 [14.2428, 16.4082] | -4.45523% | ok
S2.p95.ms | 39.4309 [38.6044, 40.1402] | 39.2451 [38.3466, 40.0582] | -0.471025% | ok
S3.ms | 2.77482 [2.62725, 2.85571] | 2.689 [2.61744, 2.79263] | -3.09291% | ok
S3.jitter.p95.ms | 4.65806 [4.47764, 4.87614] | 4.57173 [4.23665, 4.69189] | -1.85339% | ok
S4.p95.ms | 585.819 [578.18, 602.322] | 565.811 [555.134, 592.324] | -3.41547% | ok
S5.p95.ms | 77.5306 [76.5792, 79.0028] | 79.0743 [77.4312, 80.8513] | +1.9911% | ok
S6.fps | 120.439 [119.164, 121.672] | 119.982 [118.634, 122.161] | +0.379588% | ok
S7.ms | 12.4493 [12.2004, 12.6983] | 12.518 [12.1301, 12.7781] | +0.551906% | ok
S8.ms | 14.1165 [13.0739, 15.093] | 14.452 [12.9711, 15.1508] | +2.3765% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.4219 [22.4062, 22.4375] | 22.1719 [22.1562, 22.1719] | -1.11498% | ok
```

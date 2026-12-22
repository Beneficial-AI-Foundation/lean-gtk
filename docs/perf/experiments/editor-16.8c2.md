# Paragraph cache on the 10,000-line typing trace

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect less than a 2% gain in S5 p95. A cached result can avoid reflow on unchanged publications but a character appended to the text invalidates the full paragraph. Use the tested CachedLayout model with two entries and a 32768-byte retention bound. Carry it through the same native key and commit events with identical validation and timing boundaries.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `8dc20e2dbaa60f7464ac78646100f07a010c9c87`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
p = Path('Tests/Bench/Motion.lean')
s = 'import LeanGtk.Text.Fast.CachedLayout\n' + p.read_text()
fixture = Path('Tests/Text/CachedLayout.lean').read_text()
helpers = fixture[fixture.index('private abbrev Fonts'):fixture.index('private abbrev App')]
helpers += fixture[fixture.index('private def viewport'):fixture.index('private def reference')]
helpers += fixture[fixture.index('private def prepare'):fixture.index('private def same')]
helpers = helpers.replace('App (Model fonts)', 'Program (Model fonts) String Empty Unit')
s = s[:s.index('private def editor')] + helpers + s[s.index('private def typing'):]
s = s.replace('check {α : Type}', 'check {σ α : Type}').replace('sample {α : Type}', 'sample {σ α : Type}')
s = s.replace(': State α)', ': Runtime.State σ α .default)')
s = s.replace('let app := editor font', 'let fonts : Fonts := {primary := font}\n  let app := candidate fonts')
s = s.replace('(config font 160 64) text', '(config font 160 64) (prepare (ParagraphCache.empty fonts 2 32768) text)')
s = s.replace('next.model == state.model.push ch', 'next.model.text == state.model.text.push ch && next.model.result.isOk')
p.write_text(s)
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk114-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/editor-16.8c2114
scripts/perf-gate.sh --pairs .lake/editor-16.8c2114/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk114-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile114.md
```

## Verdict

Rejected. Typing p95 rose 4.48% from 81.43 to 85.08 ms. Counter startup also regressed 5.82%. S5 had 186 and 193 nonwaiting thread observations respectively. Whole-text keys cannot reuse a paragraph after each append. The generated C called CachedLayout.ofString. The proofs are cached_layout_make and cached_layout_string. The benchmark keeps its original model. Incremental reflow is still needed in phase 17.

See the [paired observations](editor-16.8c2.csv) and [separate profiles with executable hashes](editor-16.8c2-profiles.md). The maximum one-minute load sampled every 30 seconds was 1.71. Both arms passed 297 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 14.0532 [12.3644, 19.6514] | 14.045 [12.3676, 19.0228] | -0.0581149% | ok
S1.4k.ms | 14.4966 [13.8842, 17.2259] | 14.3207 [13.8957, 15.7034] | -1.21293% | ok
S2.p95.ms | 40.7035 [38.8617, 42.8972] | 40.2127 [38.9582, 41.4547] | -1.20582% | ok
S3.ms | 1.48433 [1.15681, 1.51338] | 1.49324 [1.1719, 1.5114] | +0.600017% | ok
S3.jitter.p95.ms | 4.2751 [2.01902, 4.71352] | 4.19075 [2.01436, 4.83727] | -1.97308% | ok
S4.p95.ms | 589.165 [576.649, 610.619] | 587.419 [575.898, 615.909] | -0.29627% | ok
S5.p95.ms | 81.4349 [77.7572, 88.4472] | 85.084 [81.279, 92.0134] | +4.48103% | REGRESSION
S6.fps | 120.016 [114.915, 121.552] | 120.217 [116.883, 122.748] | -0.16717% | ok
S7.ms | 12.7188 [12.3422, 13.0391] | 12.7522 [12.2244, 12.9348] | +0.262977% | ok
S8.ms | 13.5108 [13.0977, 14.6858] | 14.2971 [13.3753, 14.9936] | +5.82019% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.3047 [22.2812, 22.3281] | 22.0781 [22.0625, 22.0781] | -1.01576% | ok
```

# Indexed decoding, opaque blit and fresh spans

## Prediction before collection

On 2026-12-22 OpenAI Codex predicted a 10% reduction in S3 median toolkit time. The trial removes the option allocation from each successful palette lookup and uses bounded machine-word indices for both decoding and opacity scanning. It also uses the [fresh renderer](fresh-16.3c.md) for other scenes. S1 should again improve by at least 2× through bounded draws and an already normalized canvas. S3 jitter remains a control metric because host wake-up delays also affect this measurement.

Follow the [protocol](../protocol.md) with ten rotating rounds, alternating arms and all 13 metrics. Keep one cold settings frame per size, 20 frames for S2, S4 and S5, two for S7. Extend S3 and S6 to 240 frames per round to reduce the influence of single scheduling delays on p95 jitter and sustained throughput. Discard one changed warm-up in S3 and S4. Stop on correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Use the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable.

Both arms start at `a6d4413b4b1df3882e5a29aa7730b96272406184`. Run the generator in the trial checkout only. Profile 120 S3 frames to capture more than initial reference generation.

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
p = Path('LeanGtk/Tree/PixelStore.lean')
source = p.read_text()
assert source.count('attribute [local csimp] packed_decode_equiv') == 1
p.write_text(source.replace('attribute [local csimp] packed_decode_equiv',
                            'attribute [local csimp] cursor_decode_equiv'))
p = Path('LeanGtk/App/Fast/Blit.lean')
source = p.read_text()
assert source.count('open BlitOpacity\n') == 1
p.write_text(source.replace('open BlitOpacity\n',
    'open BlitOpacity\nattribute [local csimp] BlitOpacity.scan_eq_scanFast\n'))

```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk105-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/cursor105
scripts/perf-gate.sh --pairs .lake/cursor105/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk105-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile105.md
```

## Collection interrupted

**No verdict or substitution.** The final S8 pair failed twice, including one attempt with `--resume`. The Counter main thread had not gone to sleep by the first idle sampling boundary. The eight-core host reported a one-minute load average of 30.49 and only 213 MiB available memory during diagnosis. Independent builds were running. The 89 saved scene pairs in `.lake/cursor105` cannot satisfy the quiet-machine protocol. Discard the run for decision purposes and collect a fresh set after contention subsides. No profiles were collected.

Both arms passed 282 suites including goldens, 462 differential frames with negative control and the generated C guard. The generated calls were Spans.renderFresh, Spans.renderGrid, BlitOpacity.scanFast and PixelBuffer.Fast.decodeCursor. Their proofs are renderFresh_eq, renderGrid_eq, scan_eq_scanFast and decodeCursor_eq respectively.

* Reference SHA-256 `1017d79c887563ef72203aa8bc364728a3a171bb7af64d22afacb1f26b4ea88b`
* Trial SHA-256 `fbf91fc27abb93474b178dd66bf73da96c00b825c8c1fb4f1b87c93d7016f720`

## Independent repeat

Start over at b66e46c5c5eb1a01171a3d9e877c5cd5105d1657 with the same prediction, generator, ten rounds and rejection criteria. Use paths ending in 108 in place of 105 in the commands above. No observations from the interrupted run carry forward. Sample the one-minute load average and available memory every 30 seconds during timing. Inspect these separately for signs of competing work.

The [load log](cursor-16.4l-host.csv) shows a spike to 6.37 during round 5, with elevated load into round 6. The [initial readings](cursor-16.4l-initial.csv) passed all controls. As required by the protocol, quarantine both rounds in full and rerun both arms for every affected pair. Move the 18 `round-005-*.json` and `round-006-*.json` checkpoints aside and use the same bench command with `--resume`. The repeated rounds ran after round 10 with load 0.61–1.36 and at least 4.5 GiB available. This changed the S3 candidate median from 1.928 to 2.110 ms. The [final observations](cursor-16.4l.csv) include both complete replacement rounds.

## Verdict

**Adopt.** S1 fell from 38.48 to 12.68 ms, a 17.23× speedup over the phase 15 baseline of 218.43 ms. S4 p95 fell from 8414 to 641 ms but remains far above the 8 ms goal. S3 median improved by 6.65%, short of the predicted 10%. Toolkit time still exceeds 2 ms and pacing jitter still exceeds 1 ms. All 13 controls passed, with the largest regression at 0.212% in resident memory. Both idle counters stayed at zero.

Both builds passed 288 suites including CPU goldens and the 462-frame differential run with negative control. The four proved call sites were checked in generated C. The hashes match those in the interrupted run, and the adopted benchmark matched the candidate byte for byte. The [separate profiles](cursor-16.4l-profiles.md) show 180 and 164 stops for S3 with 494 of 538 and 450 of 490 thread observations in waits. This is an end-to-end comparison. It does not isolate individual kernel gains.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 38.4792 [36.8318, 44.0668] | 12.675 [12.301, 19.3617] | -67.06% | ok
S1.4k.ms | 39.3698 [37.4451, 40.6811] | 14.9911 [13.9316, 15.7879] | -61.9224% | ok
S2.p95.ms | 131.8 [128.956, 136.554] | 40.7917 [40.5746, 42.3785] | -69.0503% | ok
S3.ms | 2.26023 [0.988479, 2.5144] | 2.10997 [0.899958, 2.40067] | -6.64801% | ok
S3.jitter.p95.ms | 2.00129 [1.39732, 3.67244] | 1.90883 [1.42102, 3.53661] | -4.61997% | ok
S4.p95.ms | 8414.17 [8158.15, 8666.5] | 640.802 [601.712, 652.991] | -92.3843% | ok
S5.p95.ms | 90.3146 [87.7242, 99.763] | 84.1649 [79.0755, 89.2334] | -6.80916% | ok
S6.fps | 113.352 [110.794, 116.181] | 115.386 [114.371, 118.941] | -1.79494% | ok
S7.ms | 37.9796 [37.0794, 38.7106] | 12.7062 [12.4351, 13.076] | -66.5448% | ok
S8.ms | 21.1103 [19.9895, 22.3092] | 13.6243 [13.3178, 14.9687] | -35.4612% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.125 [22.125, 22.3125] | 22.1719 [22.1562, 22.1719] | +0.211864% | ok
```

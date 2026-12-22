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

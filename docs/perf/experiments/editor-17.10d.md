# Certified incremental editing on 10000 lines

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect S5 to improve from avoiding repeated shaping, segmentation, wrapping and reflow. The model carries two certified checkpoints and computes them inside the existing update. Keep the same document, font, viewport, events, changed frame checks and keydown-to-commit timer. Compare identical string updates and require successful layout. Prefix comparison, list rebuilding and offscreen line traversal may still exceed 8 ms. ASCII property tables may change startup time.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `a2e66f1be6422f62a429fb4018ba928648f3d265`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
def select(name, *selectors):
    p=Path('LeanGtk/Text/'+name+'.lean')
    s=p.read_text()
    mods=['Grapheme']
    if name=='EditCommands': mods.append('Insert')
    head=''.join('import LeanGtk.Text.Fast.'+x+'\n' for x in mods)
    pos=s.index('\n',s.index('namespace LeanGtk'))
    attr='\n\nattribute [local csimp] '+' '.join('LeanGtk.'+x for x in selectors)
    p.write_text(head+s[:pos]+attr+s[pos:])
clusters='Grapheme.clusters_eq_fast'
line='Unicode.lineBreak_eq_fast'
category='Unicode.generalCategory_eq_fast'
select('Buffer',clusters)
select('EditCommands','TextBuffer.apply_eq_applyFast',line)
select('Shape',clusters,category)
select('Break',clusters,line)
select('Unicode/LineBreak',line,category,'Unicode.extendedPictographic_eq_fast','Unicode.eastAsianWidth_eq_fast')
p=Path('Tests/Bench/Motion.lean')
s=p.read_text().replace('import LeanGtk.Widgets.TextEditor','import LeanGtk.Widgets.Fast.Editor')
s=s.replace('check {α : Type} (s : State α)','check {σ α : Type} (s : Runtime.State σ α .default)')
s=s.replace('sample {α : Type}', 'sample {σ α : Type}').replace('(old next : State α)','(old next : Runtime.State σ α .default)')
s=s[:s.index('private def editor')]+'''private def prepare {fonts : Fallback .default} (cache : IncrementalEditor.Cache fonts)
    (text : String) := IncrementalEditor.ofString cache text ⟨160,64⟩ 12 16

private def editor (fonts : Fallback .default) :
    Program (IncrementalEditor.Model fonts) String Empty Unit where
  init := (prepare ({} : IncrementalEditor.Cache fonts) "",[])
  update value prior := (prepare prior.cache value,[])
  scene model := Window "Typing" <| Id.run do
    let .ok e := model.result | return Text "Invalid layout"
    return TextEditor.editablePrepared "Document" e id

'''+s[s.index('private def typing'):]
s=s.replace('let app := editor font','let fonts : Fallback .default := {primary := font}\n  let app := editor fonts')
s=s.replace('(config font 160 64) text','(config font 160 64) (prepare ({} : IncrementalEditor.Cache fonts) text)')
s=s.replace('next.model == state.model.push ch','next.model.result.isOk && next.model.text == state.model.text.push ch')
p.write_text(s)
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk130-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/editor-17.10d130
scripts/perf-gate.sh --pairs .lake/editor-17.10d130/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk130-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile130.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. S5 improved from 80.80 to 8.22 ms but still missed 8 ms. S8 startup increased by 5.50%, beyond the control threshold. Generated Buffer.c, EditCommands.c and Motion.c called clustersFast, applyFast and editablePrepared. Remaining sampled stacks include Unicode.LineBreak classification, segmentsBy, shaped prefix reconstruction and caret lookup. Optimize repeated break analysis and reduce startup table initialization before adoption.

See the [paired observations](editor-17.10d.csv) and [separate profiles with executable hashes](editor-17.10d-profiles.md). The maximum one-minute load sampled every 30 seconds was 2.71. Both arms passed 318 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 15.8438 [12.5165, 20.0279] | 14.7482 [12.3371, 19.8916] | -6.91479% | ok
S1.4k.ms | 15.0254 [13.8154, 16.6978] | 14.2937 [13.8624, 16.1125] | -4.86953% | ok
S2.p95.ms | 40.5049 [38.8693, 42.4257] | 39.8325 [39.0215, 42.0444] | -1.65993% | ok
S3.ms | 0.975292 [0.949001, 1.0649] | 0.9585 [0.919063, 1.07046] | -1.72172% | ok
S3.jitter.p95.ms | 3.28465 [1.83211, 4.42352] | 3.25858 [1.76777, 4.60948] | -0.793555% | ok
S4.p95.ms | 587.02 [576.963, 606.846] | 584.774 [573.106, 594.871] | -0.382699% | ok
S5.p95.ms | 80.7986 [79.0298, 82.4167] | 8.21581 [8.07033, 8.50508] | -89.8317% | ok
S6.fps | 120.075 [118.801, 121.122] | 119.421 [116.721, 120.165] | +0.54513% | ok
S7.ms | 12.6848 [12.2769, 12.8694] | 12.3343 [12.1935, 12.7804] | -2.76339% | ok
S8.ms | 13.7285 [12.9993, 14.899] | 14.4838 [13.0328, 15.485] | +5.50194% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1719 [22.1719, 22.2031] | 22.2188 [22.2031, 22.2188] | +0.211416% | ok
```

# Incremental painting, animation and prepared editing

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect S2 and S4 under 8 ms and S6 above 300 fps from the damage, scroll and layer policies in 17.2f. Expect S5 below 8 ms by adding the fused boundary and segment selectors to 17.10d. Keep input, viewport and keydown-to-commit clock identical, including shaping and cache updates. Demand-driven tables should avoid the earlier S8 startup regression. Double the number of pairs to reduce uncertainty on the cold start and jitter controls.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run twenty rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `81539b2df25f5e730867d7c70117e53a0dde5972`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
def edit(name,*pairs):
    p=Path('LeanGtk/App/'+name+'.lean')
    s=p.read_text()
    for a,b in pairs:
        assert s.count(a)==1,(name,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)
p=Path('LeanGtk/App/Fast/Frame.lean')
p.write_text('import LeanGtk.Tree.Fast.Cull\n'+p.read_text())
edit('Fast/Frame',('else Spans.renderPremul','else Occlusion.renderPremul'),
    ('← Spans.renderPremul_eq','Occlusion.renderPremul_eq,← Spans.renderPremul_eq'))
edit('Fast/Scroll',('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.Frame'),
    ('end LeanGtk.Presentation','''/-- Skip page analysis for small targets and direct nearest images. -/
def dispatchPresent (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  if prev.isNone || t.w * t.h < 65536 then reusePresent t prev f
  else if f.displayList matches .clip (.rect _) (.container [.clip (.rect _) (.image _ .nearest)]) then
    reusePresent t prev f
  else if (prev.bind fun b => pageScroll? t b f.displayList |>.map PageScroll.dy).isSome then
    scrollPresent t prev f
  else incrementalPresent t prev f

/-- The choice of repaint strategy never changes the published result. -/
theorem present_eq_dispatchPresent : @present = @dispatchPresent := by
  funext σ μ ε lim t prev f
  unfold dispatchPresent
  rw [← present_eq_reusePresent,← present_eq_scrollPresent,← present_eq_incrementalPresent]
  simp

end LeanGtk.Presentation'''))
edit('Runtime',('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.LayerFrame'),
    ('Presentation.present_eq_reusePresent','Presentation.present_eq_dispatchPresent'),
    ('  bounded : surface.Bounded lim','  bounded : surface.Bounded lim\n  /-- Certified opacity layers from this publication. -/\n  layerCache : Layers.Cache := []'),
    ('  animation : WindowAnimation.State\n  transitions : Transitions.State','  layerCache : Layers.Cache\n  animation : WindowAnimation.State\n  transitions : Transitions.State'),
    ('''  let front ← Presentation.present s.cfg.target (s.front.map Cache.toFront) (a.frame s)
  return ⟨front,a.animation s''','''  let old := (s.front.map Cache.layerCache).getD []
  let pair ← Presentation.layerPresent Presentation.dispatchPresent old s.cfg.target
    (s.front.map Cache.toFront) (a.frame s)
  return ⟨pair.1,pair.2,a.animation s'''),
    ('exact ⟨_,_,by assumption,by assumption,by assumption,rfl,rfl,rfl,rfl,rfl⟩',
    '''exact ⟨_,_,by assumption,by assumption,
    Presentation.layerPresent_ok (congrFun (congrFun (congrFun (congrFun
      Presentation.present_eq_dispatchPresent σ) μ) ε) lim) (by assumption),rfl,rfl,rfl,rfl,rfl⟩'''),
    ('⟨f.front,bounded,capture⟩','⟨f.front,bounded,f.layerCache,capture⟩'),
    ('⟨front,a.animation body','⟨front,[],a.animation body'))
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
def use(name,mod,rule):
    p=Path('LeanGtk/Text/'+name+'.lean')
    s=p.read_text()
    pos=s.index('\n',s.index('namespace LeanGtk'))
    p.write_text('import LeanGtk.Text.Fast.'+mod+'\n'+s[:pos]+'\n\nattribute [local csimp] LeanGtk.'+rule+s[pos:])
use('Fast/Segments','Boundaries','Unicode.LineBreak.boundaries_eq_fast')
use('Measure','Segments','LineBreak.segmentsBy_eq_fast')
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk132-arm/.lake/build/bin/bench --rounds 20 --frames S3=240 --frames S6=240 --out .lake/combined-17.2g132
scripts/perf-gate.sh --pairs .lake/combined-17.2g132/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk132-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile132.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. All four phase 17 timing targets pass, including the upper interval endpoints. S3 CPU time increased 7.08% and S8 startup 2.12%, beyond the limit. S3 jitter remains outside the phase 19 target. Runtime.c used layerPresent and Measure.c specialized the fused collector with boundariesFast. Look for repeated previous-source checks and upload conversion costs.

See the [paired observations](combined-17.2g.csv) and [separate profiles with executable hashes](combined-17.2g-profiles.md). The maximum one-minute load sampled every 30 seconds was 2.9. Both arms passed 321 suites including CPU goldens and 462 differential frames with a negative control.

```text
20 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.6904 [12.515, 12.899] | 12.6718 [12.5256, 12.8782] | -0.146603% | ok
S1.4k.ms | 14.4597 [14.2633, 15.01] | 14.6045 [14.2833, 14.9931] | +1.00091% | ok
S2.p95.ms | 41.7477 [41.4029, 42.0886] | 4.27298 [4.24812, 4.32475] | -89.7648% | ok
S3.ms | 0.417334 [0.390667, 0.431646] | 0.446896 [0.403855, 0.468166] | +7.0836% | REGRESSION
S3.jitter.p95.ms | 4.87969 [2.32573, 5.18439] | 4.88177 [2.20743, 5.13002] | +0.0425334% | ok
S4.p95.ms | 607.28 [593.711, 611.731] | 7.51046 [7.35396, 7.64575] | -98.7633% | ok
S5.p95.ms | 82.4329 [80.0802, 86.7125] | 7.21825 [7.12879, 7.45029] | -91.2435% | ok
S6.fps | 116.673 [114.705, 119.653] | 425.02 [420.135, 428.795] | -264.282% | ok
S7.ms | 12.8345 [12.4537, 12.9542] | 12.627 [12.2769, 12.7739] | -1.61658% | ok
S8.ms | 13.5702 [13.145, 14.0332] | 13.8582 [13.3004, 14.0617] | +2.12214% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1875 [22.1875, 22.1875] | 22.3438 [22.3438, 22.3438] | +0.704225% | ok
```

The two builds predate the phase 20 sound merge. They describe the earlier performance stack only. Subsequent integrated comparisons include S9 on the merged baseline.

# Combined runtime including PR #20 and S9

## Prediction before collection

Recorded on 2026-12-23 by OpenAI Codex. Compare the complete change, including PR #20, against the pre-PR control. Run twenty pairs. Expect S2 and S6 to lose the cost of repeated region scans with packed damage clears and prepared layers. S4 should reuse translated rows, S5 should reuse checkpoints, S8 should benefit from packed BGRX conversion and S3 from direct 3× output block writes. Expect unchanged eight-voice rendering.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run twenty rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 14 metrics including S9 (five timed seconds of eight-voice mixing after one warm-up second). Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `a2553da652a09d14589554f850d1c85b2104a270`. For the reference checkout only, undo the three incoming files with the following script. The resulting sources match dd27331. Both arms include sound and the S9 control.

```python
from pathlib import Path
import subprocess
for name in ['LeanGtk/Graphics/Damage.lean','Tests/Graphics/Damage.lean','Tests/X11/Multi.lean']:
    p=Path(name)
    assert p.read_bytes()==subprocess.check_output(['git','show','7af41a69b05d8299c8afc595d702748895c1afcc:'+name])
    p.write_bytes(subprocess.check_output(['git','show','7af41a69b05d8299c8afc595d702748895c1afcc^:'+name]))
```

Apply this next generator only in the candidate checkout.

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
def substitute(name,mod,rule):
    p=Path('LeanGtk/App/'+name+'.lean')
    s=p.read_text()
    pos=s.index('\n',s.index('namespace LeanGtk'))
    p.write_text('import LeanGtk.Graphics.Fast.'+mod+'\n'+s[:pos]+'\n\nattribute [local csimp] LeanGtk.'+rule+s[pos:])
substitute('Frame','Transfer','Transfer.rectBytes_eq_fast')
substitute('Fast/Reuse','RowBlocks','Image.Fast.scaleNearestReuse_eq_blocks')
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference /tmp/gtk135-base/.lake/build/bin/bench --candidate /tmp/gtk135-arm/.lake/build/bin/bench --rounds 20 --frames S3=240 --frames S6=240 --out .lake/native-17.2j135
scripts/perf-gate.sh --pairs .lake/native-17.2j135/pairs.csv
scripts/profile.sh --reference /tmp/gtk135-base/.lake/build/bin/bench --candidate /tmp/gtk135-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile135.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Adopt the combined runtime. The 20 pairs pass all 14 controls. S2, S4, S5 and S7 meet the phase 17 targets even at the upper interval endpoints. S3 jitter remains above the phase 19 goal and the ordinary settings frame remains above the final 6 ms goal. The audio path consumes an estimated 0.734% of one core. Both the measured and deployed benchmark executables have SHA-256 7957d42961b563484ea3f2ebeb45e1b185451c9d847bd417e3a153880e3d62c1. Runtime and compiler substitutions were checked in generated C. The transfer cursor also passed the fixed-width codegen guard. The maximum load includes waiting between pairs.

See the [paired observations](native-17.2j.csv) and [separate profiles with executable hashes](native-17.2j-profiles.md). The maximum one-minute load sampled every 30 seconds was 18.38. Both arms passed 348 suites including CPU goldens and 462 differential frames with a negative control.

```text
20 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.4762 [12.37, 12.6449] | 12.4309 [12.2777, 12.5135] | -0.362687% | ok
S1.4k.ms | 14.2285 [13.9147, 14.97] | 14.3178 [13.7917, 15.0017] | +0.62726% | ok
S2.p95.ms | 40.8457 [40.6003, 41.4795] | 4.26721 [4.23958, 4.3885] | -89.5529% | ok
S3.ms | 0.354791 [0.348251, 0.396792] | 0.350563 [0.342979, 0.365855] | -1.1919% | ok
S3.jitter.p95.ms | 5.15556 [4.50443, 5.29882] | 4.93008 [4.66573, 5.25115] | -4.37358% | ok
S4.p95.ms | 601.005 [591.311, 614.045] | 7.38642 [7.11242, 7.45454] | -98.771% | ok
S5.p95.ms | 80.5427 [79.148, 82.3499] | 7.21419 [7.10783, 7.27617] | -91.043% | ok
S6.fps | 118.487 [116.845, 119.827] | 426.24 [425.015, 429.828] | -259.734% | ok
S7.ms | 12.5948 [12.3967, 12.8629] | 12.4168 [12.2332, 12.5399] | -1.41304% | ok
S8.ms | 31.612 [31.1021, 32.4923] | 29.594 [28.8301, 30.1197] | -6.38372% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 24.2656 [24.2656, 24.2656] | 24.4062 [24.4062, 24.4062] | +0.579524% | ok
S9.cpu.pct | 0.730202 [0.717658, 0.763325] | 0.733862 [0.72753, 0.754167] | +0.501272% | ok
```

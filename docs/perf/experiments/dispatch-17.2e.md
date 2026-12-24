# Damage, translation, layer retention and occlusion

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect S2 and S4 to improve as in 17.2d, S6 to gain throughput from reusing the 50 opacity layers instead of preparing and painting them again. The new layer cache belongs to the published front and cannot survive a discarded publication. Direct nearest images and small canvases avoid page detection. Occlusion tests may add work on eligible misses. Full-screen chrome uses the scroll selector with no layer retention.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `a6c55ad773e2cf206b53ca18f4b2adcbfc034bf9`. Apply this generator only in the candidate checkout.

An initial cutoff inside scrollChoice broke the small-page scroll test. Before timing, moved the policy to a separate dispatcher and preserved the explicit selector.

```python
from pathlib import Path
def edit(name,*pairs):
    p=Path('LeanGtk/App/'+name+'.lean')
    s=p.read_text()
    for a,b in pairs:
        assert s.count(a)==1,(name,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)
edit('Fast/Surface',('  Spans.renderFresh p','  Occlusion.renderFresh p'),
    ('← Spans.renderFresh_eq','Occlusion.renderFresh_eq,← Spans.renderFresh_eq'))
p=Path('LeanGtk/App/Fast/Surface.lean')
p.write_text('import LeanGtk.Tree.Fast.Cull\n'+p.read_text())
edit('Fast/Frame',('else Spans.renderPremul','else Occlusion.renderPremul'),
    ('← Spans.renderPremul_eq','Occlusion.renderPremul_eq,← Spans.renderPremul_eq'))
edit('Fast/Scroll',('import LeanGtk.App.Fast.Reuse','import LeanGtk.App.Fast.Frame'),
    ('end LeanGtk.Presentation','''/-- Skip page analysis for small targets and direct nearest images. -/
def dispatchPresent (t : Target) (prev : Option Front) (f : Snapshot.Frame σ μ ε lim) :
    Result (Output σ μ ε lim) :=
  if t.w * t.h < 65536 then reusePresent t prev f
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
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk127-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/dispatch-17.2e127
scripts/perf-gate.sh --pairs .lake/dispatch-17.2e127/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk127-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile127.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. S2 and S4 both pass even at the upper interval endpoint. Layer reuse raised S6 from 115 to 424 fps, but S1.4k grew 2.48%. Its cold settings frame cannot reuse previous damage and now performs an extra occlusion check. Keep the next occlusion test confined to damage repaint. The candidate generated Runtime.c called layerPresent. Maximum load includes the wait for a quiet machine.

See the [paired observations](dispatch-17.2e.csv) and [separate profiles with executable hashes](dispatch-17.2e-profiles.md). The maximum one-minute load sampled every 30 seconds was 26.2. Both arms passed 315 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.6362 [12.442, 15.7428] | 12.7003 [12.5739, 14.7718] | +0.507634% | ok
S1.4k.ms | 15.1496 [13.8383, 16.9013] | 15.5252 [14.2402, 17.2626] | +2.47902% | REGRESSION
S2.p95.ms | 42.2147 [41.0673, 45.8293] | 4.23575 [4.12287, 4.60275] | -89.9662% | ok
S3.ms | 0.428031 [0.369354, 0.465687] | 0.423479 [0.390292, 0.449417] | -1.06342% | ok
S3.jitter.p95.ms | 2.98459 [1.60348, 4.25185] | 2.36017 [1.54531, 3.51435] | -20.9214% | ok
S4.p95.ms | 621.038 [600.376, 761.007] | 7.61233 [7.49313, 7.97021] | -98.7743% | ok
S5.p95.ms | 85.1323 [81.4948, 90.3468] | 83.0505 [80.6447, 90.5833] | -2.44539% | ok
S6.fps | 114.75 [113.55, 117.233] | 424.139 [408.121, 427.045] | -269.621% | ok
S7.ms | 12.6684 [12.4813, 12.8874] | 12.885 [12.2936, 13.1387] | +1.71013% | ok
S8.ms | 13.5208 [13.323, 14.1628] | 13.3825 [13.102, 14.0171] | -1.02265% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1875 [22.1719, 22.2031] | 22.1172 [22.1094, 22.1406] | -0.316901% | ok
```

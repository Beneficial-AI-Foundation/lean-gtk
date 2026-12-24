# Preserve the cold rendering path

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Compared to 17.2e restore the original clipped fresh raster, keep occlusion tests only on partial damage, and route missing fronts directly to reusePresent in the fallback dispatcher. Expect S1.4k near reference, S2 and S4 within 8 ms and S6 above 300 fps. Retain the bounded animation cache on successful publications.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `a69ca241680f9655e85c812441f11ccf5edaea45`. Apply this generator only in the candidate checkout.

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
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk128-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/repaint-17.2f128
scripts/perf-gate.sh --pairs .lake/repaint-17.2f128/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk128-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile128.md
```

For collection replace `scripts/bench.sh` with `python3 -I /tmp/gtk-quiet.py` from [the PNG control run](png-16.9c.md). Start each pair with one-minute load at most 2.5 and repeat interrupted pairs ending above 4.

## Verdict

Rejected. S2 and S4 are under 8 ms and 4K now passes, but the regular cold settings frame grew by 2.014% and jitter rose 3.31%. Although both 95% intervals overlap, the protocol uses the medians. Keep the existing default. Address cold text and jitter costs before further integration. Generated Runtime.c selected layerPresent.

See the [paired observations](repaint-17.2f.csv) and [separate profiles with executable hashes](repaint-17.2f-profiles.md). The maximum one-minute load sampled every 30 seconds was 8.91. Both arms passed 315 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.5039 [12.3424, 14.5811] | 12.7557 [12.3773, 14.4678] | +2.01354% | REGRESSION
S1.4k.ms | 14.8 [13.7794, 16.5858] | 14.9986 [14.326, 15.4929] | +1.34192% | ok
S2.p95.ms | 41.6717 [40.756, 44.2965] | 4.21306 [4.18079, 4.28062] | -89.8899% | ok
S3.ms | 0.421583 [0.407854, 0.44725] | 0.413833 [0.372959, 0.438312] | -1.83837% | ok
S3.jitter.p95.ms | 3.10273 [2.43727, 3.87153] | 3.20538 [2.86498, 3.60468] | +3.30836% | REGRESSION
S4.p95.ms | 603.891 [587.025, 618.151] | 7.63146 [7.44137, 7.88967] | -98.7363% | ok
S5.p95.ms | 82.3197 [81.0207, 84.7977] | 82.774 [79.2473, 85.2382] | +0.551761% | ok
S6.fps | 115.987 [114.717, 118.111] | 424.436 [418.11, 429.009] | -265.933% | ok
S7.ms | 12.9432 [12.4062, 13.0048] | 12.7754 [12.2268, 13.0756] | -1.29621% | ok
S8.ms | 13.5324 [13.2079, 14.2576] | 13.5357 [13.132, 13.9046] | +0.0243268% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.1875 [22.1719, 22.1875] | 22.125 [22.1094, 22.125] | -0.28169% | ok
```

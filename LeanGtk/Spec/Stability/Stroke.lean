import LeanGtk.Graphics.StrokeLemmas

/-!
# Stroking: bounded size and bounded work (Plan.md §4.1 S-6, S-7)

Statements about the stroker of `Graphics/Stroke.lean` (ported from safe-pdf
`SafePdf/Core/Raster/Stroke.lean`). `Raster.Stroke.strokePath cfg t style p` strokes the path
`p` (user units) through the map `t` (user → device pixels) with the stroke parameters `style`
(width, caps, joins, mitre limit, dash pattern) into polygon edges in device subpixel units,
filled with the non-zero rule. The caps come from the raster configuration `cfg`: `segCap`
chords per curve, `polyCap = 4·arcCap` vertices per pen polygon, `maxDashSteps` dash steps per
path. `strokePathC` is its counted twin (`Graphics/StrokeLemmas.lean`): the same computation
with a step counter (one step per path command, two per flattened point, one per iteration of
the solid and dash loops, one per subpath end).
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Stroke

/-- PRIMARY SPEC
Stroking has a size bound fixed in advance: a path of `n` commands, under any map and with any
width, caps, joins, mitre limit and dash pattern (including huge or degenerate ones), strokes to
at most `3·polyCap·(max 2 segCap·n + maxDashSteps + n + 1)` polygon edges, where `polyCap`,
`segCap` and `maxDashSteps` are the raster caps of the configuration (S-7). -/
def stroke_size_bound : Prop :=
  ∀ (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path),
    (strokePath cfg t style p).size ≤
      3 * cfg.polyCap * (max 2 cfg.segCap * p.cmds.size + cfg.maxDashSteps + p.cmds.size + 1)

/-- PRIMARY SPEC
Stroking does bounded work: its step-counted twin computes exactly the stroker's edges, and for a
path of `n` commands it counts at most `n + 3·max 2 segCap·n + maxDashSteps + n + 1` steps,
whatever the map and the stroke parameters; each step emits at most `3·polyCap` edges. Dash
patterns too fine for `maxDashSteps` are stroked solid instead of looping (S-6). -/
def stroke_work_bound : Prop :=
  ∀ (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path),
    (strokePathC cfg t style p).1 = strokePath cfg t style p ∧
      (strokePathC cfg t style p).2 ≤
        p.cmds.size + 3 * (max 2 cfg.segCap * p.cmds.size) + cfg.maxDashSteps + p.cmds.size + 1

end LeanGtk.Spec

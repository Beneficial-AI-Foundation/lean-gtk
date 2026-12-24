import LeanGtk.App.Fast.Frame
import LeanGtk.Widgets.Toggle
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Repaint on a translucent canvas (Plan.md §8.4 R-4, P-1, P-3) -/

namespace Tests.App.IncrementalFrame

open LeanGtk LeanGtk.Presentation

private def app : Program Bool Bool Empty Unit where
  init := (false,[])
  update msg _ := (msg,[])
  scene active := Window "Choice" (Toggle "Save" ⟨active,id⟩)

private def compareFrames (cfg : Snapshot.Context .default) (t : Target) (full : Bool) :
    Bool := Id.run do
  let .ok a := Snapshot.run cfg app none false [] | return false
  let .ok b := Snapshot.run cfg app (some a.tree) true [] | return false
  let .ok first := incrementalPresent t none a | return false
  let prev := some first.front
  if (reuseChoice t prev b).isSome || (incrementalChoice t prev b).isNone then return false
  let .ok ref := present t prev b | return false
  let .ok next := incrementalPresent t prev b | return false
  let #[op] := next.ops | return false
  let #[want] := ref.ops | return false
  let .ok steady := incrementalPresent t (some next.front) b | return false
  return (op.rect == next.front.surface.bounds) == full &&
    op.rect == want.rect && op.format == want.format && op.bytes == want.bytes &&
    next.front.surface == ref.front.surface && steady.ops.isEmpty &&
    steady.front.surface == next.front.surface

/-- Compare a small widget and a cropped full repaint with reference presentation. -/
def suite : Suite where
  name := "app.incrementalFrame"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "incremental font" false
    let cfg : Snapshot.Context .default := {fonts := .single face,constraints := .unbounded}
    let t : Target := {w := 240,h := 120,background := .ofStraight ⟨33,61,98,141⟩}
    let a ← expect "partial and unchanged toggle" (compareFrames cfg {t with format := .bgra} false)
    let b ← expect "full RGBA and unchanged toggle" (compareFrames cfg {t with w := 8,h := 6} true)
    return a+b

end Tests.App.IncrementalFrame

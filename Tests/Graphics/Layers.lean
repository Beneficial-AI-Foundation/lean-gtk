import LeanGtk.Graphics.Fast.Layers
import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import Tests.Kit.Suite

/-! # Composite-only S6 animation and cache invalidation (Plan.md §8.4 R-6, R-7, P-3) -/

namespace Tests.Graphics.Layers
open LeanGtk LeanGtk.Layers

-- The live S6 scene from Tests.Bench.Motion, including the fully opaque endpoint.
private def animation : Program Bool Bool Empty Unit where
  init := (false,[])
  update target _ := (target,[])
  scene right := Window "Layers" <|
    ZStack (alignment := {horizontal := .leading,vertical := .top}) do
      for i in [:50] do
        let x := 12 * (i % 10) + (if right then 4 else 0)
        let y := 10 * (i / 10)
        (View.Spacer ⟨6,6⟩ 0).background (.ofRgb 16 120 216)
          |>.offset ⟨.ofPx x,.ofPx y⟩ |>.opacity (if right then 1 else 1/4) |>.id i

private def motion (fonts : LayoutFonts .default) : Bool := Id.run do
  let cfg : Runtime.Config Bool .default := {
    context := {fonts,constraints := .tight ⟨120,50⟩},target := {w := 120,h := 50}}
  let (initial,_) := Runtime.start animation cfg
  let tick := 16666667
  let (armed,_) := Runtime.step animation initial (.retry [
    {message := true,animation := some (.linear (20*tick))}])
  let dst := Image.ofFn 120 50 fun _ _ => cfg.target.background
  let apply := paint? .default 7200
  let some first := armed.front | return false
  let some cold := apply [] (.ofRect dst.bounds) dst (Image.ofFn_premul _ _ _) first.displayList
    | return false
  if cold.hits != 0 || cold.surface != first.surface then return false
  let mut cache := cold.cache
  let mut state := armed
  for i in [:20] do
    let (next,out) := Runtime.step animation state (.clock ((i+1)*tick))
    let some front := next.front | return false
    let some hot := apply cache (.ofRect dst.bounds) dst (Image.ofFn_premul _ _ _) front.displayList
      | return false
    if !out.errors.isEmpty || hot.hits != 50 || bytes hot.cache != 7200 ||
        hot.surface != front.surface then return false
    cache := hot.cache
    state := next
  let some last := state.front | return false
  return (last.surface.get 0 0).a == 0 && (last.surface.get 5 3).a == 255

private def mixed : Bool := Id.run do
  let dst := Image.ofFn 8 5 fun _ _ => .ofStraight ⟨55,41,38,108⟩
  let ink := fun n => Image.ofFn 5 4 fun x y => .ofStraight ⟨n,x.toUInt8,y.toUInt8,127⟩
  let group := fun (r : IRect) (a n : UInt8) => DisplayList.clip (.rect r)
    (.opacityGroup a (.container [.image (ink n) .nearest,.image (ink 51) .nearest]))
  let a : IRect := ⟨-1,0,4,4⟩
  let b : IRect := ⟨2,1,6,5⟩
  let region : IRegion := .ofRect ⟨1,1,5,4⟩
  let run := fun n old ds => render? .default n old region dst (Image.ofFn_premul _ _ _) ds
  let some cold := run 144 [] [group a 72 1,group b 255 2] | return false
  let both := [group a 201 1,group b 0 2]
  let some hot := run 144 cold.cache both | return false
  let changed := [group a 201 9,group b 118 2]
  let some one := run 144 hot.cache changed | return false
  let some reordered := run 144 one.cache changed.reverse | return false
  return hot.hits == 2 && hot.surface == render (.container both) region dst &&
    one.hits == 1 && one.surface == render (.container changed) region dst &&
    reordered.hits == 0 && reordered.surface == render (.container changed.reverse) region dst &&
    (run 143 hot.cache both).isNone && (run 144 hot.cache [.container []]).isNone

/-- Verify real animated frames, clipped overlapping draws and stale cache slots. -/
def suite : Suite where
  name := "graphics.layers"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default font | return ← expect "animation font" false
    let a ← expect "S6 fifty hits through opacity and displacement" (motion (.single face))
    let b ← expect "overlap, content change, reorder and budget" mixed
    return a+b

end Tests.Graphics.Layers

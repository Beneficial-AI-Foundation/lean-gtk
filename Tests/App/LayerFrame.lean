import LeanGtk.App.Fast.LayerFrame
import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import Tests.Kit.Suite

/-! # Stateful S6 layer presentation (Plan.md §8.4 R-6, R-7, P-3) -/

namespace Tests.App.LayerFrame
open LeanGtk LeanGtk.Presentation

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

private abbrev Frame := Snapshot.Frame Bool Bool Empty Limits.default

private def same (a b : Output Bool Bool Empty .default) : Bool :=
  a.front.surface == b.front.surface && a.ops.size == b.ops.size &&
    (a.ops.zip b.ops).all fun (u,v) =>
      u.rect == v.rect && u.format == v.format && u.bytes == v.bytes

private def checkFallback (cache : Layers.Cache) (t : Target) (prev : Option Front)
    (f : Frame) : Bool :=
  match layerPresent reusePresent cache t prev f, present t prev f with
  | .ok (a,next),.ok ref => next.isEmpty && same a ref
  | .error e,.error expected => e == expected
  | _,_ => false

private def motion (cfg : Runtime.Config Bool .default) : Bool := Id.run do
  let (initial,_) := Runtime.start animation cfg
  let tick := 16666667
  let (armed,_) := Runtime.step animation initial (.retry [
    {message := true,animation := some (.linear (20*tick))}])
  let mut state := armed
  let mut cache : Layers.Cache := []
  for i in [:20] do
    let e := HostInput.clock ((i+1)*tick)
    let incoming := Runtime.receiveInput animation state e
    let staged := (Runtime.update .ordinary animation state incoming [] e).state
    let .ok f := Runtime.render .ordinary animation staged | return false
    let prev := staged.front.map Runtime.Cache.toFront
    let t := staged.cfg.target
    let some result := layerRaster? .default cache t f.snapshot.displayList | return false
    if result.val.hits != (if i == 0 then 0 else 50) then return false
    let .ok (candidate,next) := layerPresent scrollPresent cache t prev f.snapshot | return false
    let .ok ref := present t prev f.snapshot | return false
    if !same candidate ref || Layers.bytes next != 7200 then return false
    if i == 0 then
      let forced := {t with force := true,format := .bgra}
      let .ok (full,_) := layerPresent reusePresent next forced prev f.snapshot | return false
      let .ok expected := present forced prev f.snapshot | return false
      if !same full expected ||
          !checkFallback next {t with w := 10,h := 10} prev f.snapshot ||
          !checkFallback next {t with h := Limits.default.side+1} prev f.snapshot then
        return false
    if i == 19 && !checkFallback [] t prev f.snapshot then return false
    state := (Runtime.step animation state e).1
    cache := next
  return true

private def bypass : Bool :=
  let r : IRect := ⟨0,0,10,10⟩
  let img := Image.ofFn 10 10 fun _ _ => .ofRgb 1 2 3
  let one := fun d => DisplayList.clip (.rect r) (.container [.clip (.rect r) d])
  !layerCandidate [] (one (.image img .nearest)) &&
    !layerCandidate [] (one (.container [.transform Aff.id (.image img .nearest)])) &&
    !layerCandidate [] (.clip (.rect r) (.container []))

/-- Compare every live S6 sample with the ordinary presenter and exercise
delegation for cold opaque, over-budget, over-limit and unrelated draws. -/
def suite : Suite where
  name := "app.layerFrame"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default font | return ← expect "animation font" false
    let a ← expect "stateful S6 presentation, retention and fallback" (motion {
      context := {fonts := .single face,constraints := .tight ⟨120,50⟩},target := {w := 120,h := 50}})
    let b ← expect "direct image and unrelated root bypass" bypass
    return a+b

end Tests.App.LayerFrame

import LeanGtk.App.Route
import LeanGtk.Driver.Assets
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Layer
import Tests.Kit.Suite

/-! # Layer placement and routing on actual view trees (Plan.md §4.6 H-1) -/

namespace Tests.Widgets.Layer
open LeanGtk

private def geometry : Bool :=
  let w : Rect := ⟨10,20,210,160⟩
  let a : Rect := ⟨80,40,130,60⟩
  Placement.place w ⟨170,135,190,150⟩ ⟨70,40⟩ .below 4 == ⟨140,91,210,131⟩ &&
    Placement.place w a ⟨30,20⟩ .below 4 true == ⟨100,64,130,84⟩ &&
    Placement.place w a ⟨30,20⟩ .trailing 4 true == ⟨46,40,76,60⟩ &&
    Placement.place w a ⟨30,20⟩ .trailing 4 == ⟨134,40,164,60⟩ &&
    Placement.place w a ⟨300,300⟩ == w &&
    Placement.place w a ⟨-5,10⟩ .above (-1) == ⟨80,30,80,40⟩

private def window : Size := ⟨240,140⟩

private def place (fonts : LayoutFonts .default) (layers : Array (LeanGtk.Layer Nat))
    (direction : LayoutDirection := .ltr) : Result (LaidOut Nat .default) := do
  let v := LeanGtk.Layer.stack window (Button "Base" 1) layers direction
  let t ← (build v.one).toLayout fonts
  return (← t.place (.tight window)).root

private def frames (fonts : LayoutFonts .default) : Bool := Id.run do
  for d in [LayoutDirection.ltr,.rtl] do
    for size in [⟨80,40⟩,⟨290,170⟩] do
      let layer : LeanGtk.Layer Nat := .popover "menu" ⟨85,45,112,57⟩ size (Button "OK" 2)
      let .ok root := place fonts #[layer] d | return false
      let some wrapper := root.children[1]? | return false
      let some panel := wrapper.children[0]? | return false
      if panel.frame != layer.frame window d then return false
  return true

private def click (root : LaidOut Nat .default) (p : Point) : List Nat :=
  let cfg : Route.Config Nat .default := {}
  let pointer := fun action => RawEvent.pointer {action,position := p}
  (Route.batch cfg (Route.present cfg .empty 0 root).state 1
    [pointer .enter,pointer (.down 1),pointer (.up 1)]).messages

private def stacked (fonts : LayoutFonts .default) : Bool := Id.run do
  let a : Rect := ⟨0,0,0,0⟩
  let low : LeanGtk.Layer Nat := .popover "one" a ⟨130,80⟩ (Button "Low" 2) .below 0
  let high : LeanGtk.Layer Nat := .popover "two" a ⟨130,80⟩ (Button "Top" 3) .below 0
  let tip : LeanGtk.Layer Nat := .tooltip "hint" a ⟨120,60⟩ "Tip" .below 0
  let p : Point := ⟨9,12⟩
  for (layers,msg) in [(#[tip],1),(#[low,tip],2),(#[low,high,tip],3),(#[high,low],2)] do
    let .ok root := place fonts layers | return false
    if click root p != [msg] then return false
  let .ok root := place fonts #[low,high,tip] | return false
  let some blank := hitTest root ⟨100,60⟩ | return false
  return blank.node.source.kind == .scrollView && (hitTest root ⟨240,12⟩).isNone &&
    (hitTest root ⟨-1,12⟩).isNone && (click root ⟨100,60⟩).isEmpty

/-- Verify directional anchoring, popup frames and click-through policy. -/
def suite : Suite where
  name := "widgets.layer"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "layer font" false
    let fonts := LayoutFonts.single face
    let a ← expect "flip, slide, directional sides and shrink" geometry
    let b ← expect "laid out LTR and RTL panel bounds" (frames fonts)
    let c ← expect "upper viewport receives hits and tooltip passes them through" (stacked fonts)
    return a+b+c

end Tests.Widgets.Layer

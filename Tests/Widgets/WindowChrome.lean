import LeanGtk.Widgets.WindowChrome
import LeanGtk.Widgets.Tooltip
import LeanGtk.Widgets.Canvas
import LeanGtk.View.Offset
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Protected bands and passive tooltip timing (Plan.md §4.6, R-PDF-6, R-PDF-9) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Widgets.WindowChrome
open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Chrome := LeanGtk.WindowChrome
private def chrome : Chrome := ⟨⟨160,128⟩,"Reader",true,some "Page 3 of 7"⟩

private def layout (fonts : Fonts) (size : Size) (v : View Nat) : Result (LaidOut Nat .default) := do
  let t ← (build v.one).toLayout fonts
  return (← t.place (.tight size)).root

private def geometry : Bool :=
  let short : Chrome := {chrome with size := ⟨100,16⟩}
  let plain : Chrome := {chrome with fullScreen := false,status := none}
  chrome.strip == ⟨0,0,160,32⟩ && chrome.body == ⟨0,32,160,104⟩ &&
    chrome.statusFrame == ⟨0,104,160,128⟩ && short.strip == ⟨0,0,100,16⟩ &&
    decide short.body.IsEmpty && decide short.statusFrame.IsEmpty &&
    decide plain.strip.IsEmpty && plain.body == ⟨0,0,160,128⟩

private def guarded (fonts : Fonts) (scale : Scale) : Bool := Id.run do
  let color := Rgba.ofRgb 255 0 0
  let huge : DisplayList := .fill (.rect (-200) (-200) 900 900) .nonzero (.solid color)
  let content : View Nat := (Canvas huge ⟨500,400⟩).offset ⟨0,-18⟩ |>.onTap 9
  let .ok root := layout fonts chrome.size (chrome.view content) | return false
  let some panel := root.locate [0,0] | return false
  let some canvas := root.locate [0,0,0] | return false
  let some hit := hitTest root ⟨10,40⟩ | return false
  if panel.frame != chrome.body || !panel.box.clip || hit.handlers.onTap != some 9 ||
      !decide (canvas.frame.contains ⟨10,24⟩) || (hitTest root ⟨10,24⟩).isSome ||
      (chrome.hit root ⟨10,24⟩ (fun _ => true)).isSome || (hitTest root ⟨10,105⟩).isSome then
    return false
  let .ok trusted := layout fonts chrome.size chrome.bars | return false
  let .ok bars := trusted.paint scale | return false
  let .ok painted := root.paint scale | return false
  let width := (scale.edge chrome.size.w).toNat
  let height := (scale.edge chrome.size.h).toNat
  let .ok dst := Surface.new .default width height | return false
  let clip : IRegion := .ofRect dst.bounds
  let reference := bars.render clip dst
  let actual := painted.render clip dst
  let y0 := (scale.edge chrome.body.y0).toNat
  let y1 := (scale.edge chrome.body.y1).toNat
  for y in [:height] do
    if y < y0 || y ≥ y1 then
      if actual.row y != reference.row y then return false
  let p : Px := (3,3)
  let composite := chrome.composite scale huge bars.displayList
  return actual.get 3 3 == Theme.light.color .accent &&
    actual.get 3 (height-2) == Theme.light.color .surface &&
    actual.get 3 (y0+2) == color && ⟦composite⟧ p .transparent == reference.get 3 3

private def timing (fonts : Fonts) : Bool := Id.run do
  let size : Size := ⟨140,64⟩
  let base := Button "Base" (1 : Nat)
  let .ok initial := layout fonts size (Layer.stack size base #[]) | return false
  let some hit := hitTest initial ⟨9,12⟩ | return false
  let session := (Lifecycle.step Lifecycle.empty (some initial.source)).1
  let reused := (Lifecycle.step (Lifecycle.step session none).1 (some initial.source)).1
  let t : Tooltip.Target := {
    id := hit.id,title := "Hint",anchor := ⟨0,0,0,0⟩,
    size := ⟨120,60⟩,side := .below,gap := 0}
  let event := fun action => Event.mk (.pointer {action,position := ⟨9,12⟩}) false
  let timing : Tooltip.Timing := ⟨10,20⟩
  let start := Tooltip.State.handle {} session 100 (event .enter) (some t) timing
  let moved := start.handle session 109 (event .move) (some t) timing
  let shown := moved.advance session 110
  let some tip := shown.layer session | return false
  let .ok root := layout fonts size (Layer.stack size base #[tip]) | return false
  let some under := hitTest root ⟨9,12⟩ | return false
  let expired := shown.advance session 130
  let again := expired.handle session 200 (event .move) (some t) timing
  let leave := shown.handle session 111 (event .leave) (some t) timing
  let press := shown.handle session 112 (event (.down 1)) (some t) timing
  let lost := shown.handle session 112 ⟨.window (.focus false),false⟩ none timing
  return moved.wakeAt == some 110 && (moved.visible session).isNone &&
    shown.wakeAt == some 130 && (shown.advance session 80).now == 110 &&
    (shown.visible reused).isNone && (shown.advance reused 111).wakeAt.isNone &&
    (shown.advance session 129).visible session == some t && (expired.layer session).isNone &&
    expired.wakeAt.isNone && again.wakeAt.isNone && (again.visible session).isNone &&
    leave.visit.isNone && press.visit.isNone && lost.visit.isNone &&
    under.id == hit.id && under.handlers.onTap == some 1

/-- Check logical and device containment and actual click-through behavior. -/
def suite : Suite where
  name := "widgets.windowChrome"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "window chrome font" false
    let fonts := LayoutFonts.single face
    let a ← expect "identity priority and optional bands" geometry
    let b ← expect "offset oversized canvas and protected hits" (guarded fonts .one)
    let c ← expect "fractional scale and trusted pixels" (guarded fonts ⟨3/2,by decide +kernel⟩)
    let d ← expect "tooltip dwell, expiry, cancellation and click-through" (timing fonts)
    return a+b+c+d

end Tests.Widgets.WindowChrome

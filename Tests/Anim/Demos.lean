import LeanGtk.Backend.Headless
import LeanGtk.Test.Trace
import LeanGtk.View.Builder
import LeanGtk.View.Offset
import LeanGtk.View.Transition
import LeanGtk.Widgets.Icon
import LeanGtk.Widgets.Toggle
import Tests.Apps.Counter

/-! # Fixed-time animation demos (Plan.md §4.8 A-5…A-8, §5.6, §9)

The virtual clock, native inputs and appearance changes go through the
ordinary headless host. Compare whole rendered PNGs at named times. Replay
also checks the intervening frames, transfers, clocks and callback counts.
-/

namespace Tests.Anim.Demos
open LeanGtk

private abbrev Program := LeanGtk.Program Bool Bool Empty Unit
private abbrev Machine := Headless.Machine Bool Bool Empty .default

private def night := Rgba.ofRgb 17 36 58
private def mint := Rgba.ofRgb 100 230 201
private def mist := Rgba.ofRgb 190 211 233
private def ink := Rgba.ofRgb 25 46 82
private def blue := Rgba.ofRgb 38 83 181
private def paper := Rgba.ofRgb 235 242 251
private def white := Rgba.ofRgb 255 255 255
private def gold := Rgba.ofRgb 255 191 80

private def title (symbol : Symbol) (name note : String) (dark : Bool := false) : View Bool :=
  (HStack (spacing := 9) do
    Icon symbol (size := 22) |>.foreground (if dark then mint else blue)
    Text name |>.font .headline |>.foreground (if dark then white else ink)
    View.Spacer
    Text note |>.font .caption |>.foreground (if dark then mint else blue))
  |>.frame (width := some 280) (height := some 28)

-- The demos use a fixed 1× canvas. Place the original rounded shapes
-- directly in the snapped frame so the renderer can prepare each mask once.
private structure Shape where
  rect : Rect
  radius : Len
  color : Rgba

private def illustration (shapes : List Shape) (size : Size) : View Bool :=
  .emit {kind := .custom "Illustration",props.minimum := size,props.draw := some fun r _ _ =>
    let origin : Point := ⟨.ofPx r.x0,.ofPx r.y0⟩
    .container (shapes.map fun shape =>
      .roundedRect (shape.rect.translate origin) shape.radius (.solid shape.color))}

-- Keyboard input changes only a model target. The runtime interpolates the
-- carriage position, including when the direction reverses during a trip.
private def rail : List Shape :=
  ([Shape.mk ⟨18,31,262,35⟩ 2 mint] ++
    ([18,79,140,201,262] : List Len).flatMap (fun x =>
      [.mk ⟨x-6,27,x+6,39⟩ 6 mint,
       .mk ⟨x-3,30,x+3,36⟩ 3 night]))

private def train : List Shape :=
  [
    .mk ⟨0,2,36,28⟩ 7 gold,
    .mk ⟨4,6,16,16⟩ 2 night,
    .mk ⟨20,6,32,16⟩ 2 night,
    .mk ⟨5,20,10,24⟩ 2 white,
    .mk ⟨26,20,31,24⟩ 2 white,
    .mk ⟨6,26,14,33⟩ 3 gold,
    .mk ⟨22,26,30,33⟩ 3 gold]

private def route (east : Bool) : View Bool :=
  (VStack (spacing := 14) do
    title .arrowRight "Coastal express" "LINE 04" true
    ZStack (alignment := {horizontal := .leading,vertical := .top}) do
      illustration rail ⟨280,40⟩
      (illustration train ⟨36,34⟩).offset ⟨if east then 244 else 0,0⟩
    (HStack do
      Text "Harbor"
      View.Spacer
      Text "Marina"
      View.Spacer
      Text "Cliffs") |>.frame (width := some 280) |>.foreground mist)
  |>.animation (.linear 160000000) (value := east)

private def file (icon : Symbol) (name size : String) (fresh : Bool := false) : View Bool :=
  (HStack (spacing := 10) do
    Icon icon (size := 18) |>.foreground (if fresh then mint else blue)
    Text name |>.foreground (if fresh then white else ink)
    View.Spacer
    Text size |>.font .caption |>.foreground (if fresh then mint else blue))
  |>.frame (width := some 256) (height := some 32)
  |>.insets {leading := 12,trailing := 12}
  |>.background (if fresh then night else white)

private def files (downloaded : Bool) : View Bool :=
  (VStack (spacing := 6) do
    title .folderOpen "Trip files" "OFFLINE"
    file .file "Itinerary.pdf" "42 KB"
    file .image "Harbor.jpg" "1.8 MB"
    ZStack do
      View.Spacer ⟨280,32⟩ 0
      if downloaded then
        (file .circleCheck "Island map.pdf" "680 KB" true)
          |>.transition .opacity)
  |>.insets {top := 11,bottom := 11}
  |>.animation (.linear 160000000) (value := downloaded)

private def waveform : List Shape :=
  ((List.range 56).map fun (i : Nat) =>
    let x := Len.ofPx (5*i)
    let h := Len.ofPx (2 + (i*13 + i*i*7 + (i/7)*5)%16)
    .mk ⟨x,18-h,x+3,18+h⟩ 1 (if i < 33 then mint else mist))

private def audio (active : Bool) : View Bool :=
  (VStack (spacing := 14) do
    title .volume2 "Playback" "STEREO" true
    illustration waveform ⟨280,36⟩
    Toggle "Normalize audio" ⟨active,id⟩)
  |>.insets {top := 16,bottom := 16}

private def demo (view : Bool → View Bool) : Program where
  init := (false,[])
  update value _ := (value,[])
  scene value := Window "Coast" (view value)
  subscriptions value := [.rawKeys (fun k => if k.down then k.logical == .right else value)]

private inductive Action where
  | send (input : HostInput Bool Unit)
  | capture (ms : Nat) (label : String) (active : Bool)
  | repeatFrame (ms : Nat) (label : String) (active : Bool)

private def key (right : Bool) (down : Bool := true) : Action :=
  .send (.native (.key {physical := if right then 1 else 2,
                        logical := if right then .right else .left,down}))

private def clock (ms : Nat) : Action := .send (.clock (ms * 1000000))

private def pointer (action : PointerAction) : Action :=
  .send (.native (.pointer {action,position := ⟨160,134⟩}))

private def railScript : List Action := [
  .capture 0 "start" false,key true,key true false,
  clock 80,.capture 80 "crossing" true,clock 160,.capture 160 "arrival" false,
  key false,key false false,clock 240,.repeatFrame 240 "crossing" true,
  key true,key true false,
  clock 320,.capture 320 "reversed" true,
  .send (.appearance {reduceMotion := true}),.repeatFrame 320 "arrival" false]

private def filesScript : List Action := [
  .capture 0 "start" false,key true,key true false,
  clock 80,.capture 80 "entering" true,clock 160,.capture 160 "saved" false,
  key false,key false false,clock 220,.capture 220 "leaving" true,clock 320,.repeatFrame 320 "start" false]

private def audioScript : List Action := [
  .capture 0 "start" false,pointer .enter,pointer (.down 1),
  clock 60,.capture 60 "pressed" true,pointer (.up 1),
  clock 140,.capture 140 "switching" true,clock 220,.capture 220 "enabled" false]

private abbrev Frames := Array (String × ByteArray)

private def sample (m : Machine) (ms : Nat) (active : Bool) : Result ByteArray := do
  let some step := m.steps.back? | throw (.notFound "headless sample")
  if step.time != ms * 1000000 || !step.output.published ||
      step.output.frame != active || step.output.wakeAt.isSome != active then
    throw (.invalidArgument s!"unexpected animation schedule at {ms} ms")
  m.png

private def render (fonts : LayoutFonts .default) (bg : Rgba)
    (view : Bool → View Bool) (script : List Action) : Result Frames := do
  let p := demo view
  let cfg : Runtime.Config Bool .default := {
    context := {fonts,constraints := .tight ⟨320,164⟩,clip := some ⟨0,0,320,164⟩}
    target := {w := 320,h := 164,background := bg}
    controlMotion := true }
  let mut m ← Headless.start p cfg
  let mut trace : Headless.Trace Bool Unit := .initial m
  let mut shots : Frames := #[]
  let mut known : Frames := #[]
  for step in script do
    match step with
    | .send event =>
      m ← Headless.send p m event
      trace := trace.push event m
    | .capture ms label active =>
      let png ← sample m ms active
      if known.any (fun shot => shot.1 == label || shot.2 == png) then
        throw (.invalidArgument s!"duplicate frame at {ms} ms")
      known := known.push (label,png)
      shots := shots.push (s!"{ms}-{label}",png)
    | .repeatFrame ms label active =>
      let png ← sample m ms active
      if !known.contains (label,png) then
        throw (.invalidArgument s!"expected the {label} frame at {ms} ms")
  for observed in trace.samples do
    if let some error := observed.errors.head? then throw error
  let replay ← trace.replay p cfg
  if replay.state.model != m.state.model then throw (.invalidArgument "replay model")
  return shots

private def check (name : String) (frames : Result Frames) : IO Nat := do
  match frames with
  | .error e => expect s!"{name} trace: {e}" false
  | .ok shots =>
    let mut failures ← expect s!"{name} captures four distinct frames" (shots.size == 4)
    for (suffix,png) in shots do
      failures := failures + (← Kit.golden ("anim" / s!"{name}-{suffix}.png") png)
    return failures

/-- Run every input trace twice and check the displayed pixels at fixed times. -/
def suite : Suite where
  name := "anim.demos"
  run := do
    let .ok fonts := Apps.fonts | return ← expect "animation demo fonts" false
    let a ← check "route" (render fonts night route railScript)
    let b ← check "files" (render fonts paper files filesScript)
    let c ← check "audio" (render fonts night audio audioScript)
    return a+b+c

end Tests.Anim.Demos

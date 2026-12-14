import Tests.Apps.Counter
import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Progress
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Stepper
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.Toggle

/-! # Wave studio, the interactive control gallery (Plan.md §4.9, §5.5, §7 phase 8)

The studio simulates a clip editor. Selecting a sample, setting a cue and
queuing a preset only change the local model. The time axis follows reading
direction. A single program drives both the native demo and the PNG matrix.
-/
namespace Tests.Apps.Gallery
open LeanGtk

/-- Native logical width at scale one. -/
def width : Nat := 1024
/-- Native logical height at scale one. -/
def height : Nat := 644

/-- Gallery appearance, clip settings and local queue. -/
structure Model where
  theme : Theme := .light
  scale : Rat := 1
  direction : LayoutDirection := .ltr
  clip : Nat := 0
  cue : Nat := 24
  gain : Rat := 70
  loops : Int := 2
  fade : Bool := true
  normalize : Bool := false
  name : String := "Morning mix"
  format : String := "WAV"
  queue : List String := []
  details : Bool := false
  pin : String := ""
  stereo : Bool := true

private abbrev Msg := Update Model
private def clips := #["Dawn chorus","Night ferry","Summer rain"]
private def clock (s : Nat) := s!"{s/60}:{s/10%6}{s%10}"

-- The trace uses two detuned envelopes and a deterministic high frequency
-- component. Keep its centerline, grid and playhead crisp at device scale.
private def waveform (m : Model) : PixelBuffer := Id.run do
  let level := fun i p => (i % (2*p) - p) + (p - i % (2*p))
  let strong := m.theme == .highContrast || m.theme == .highContrastDark
  let cursor := 28 + 920 * m.cue / 60
  let mut bytes := ByteArray.emptyWithCapacity (976*104*3)
  for y in [:104] do
    let dy := (52-y) + (y-52)
    for col in [:976] do
      let x := if m.direction == .ltr then col else 975-col
      let bar := (x-28)/5
      let n := bar + 19*m.clip
      let h := 3 + (level n 16 + level (n+7) 11 + 4) * (8 + (n*73+n*n*7)%27) / 24
      let marker := (x-cursor)+(cursor-x)
      let (r,g,b) := if marker ≤ 1 || (y < 9 && marker + y ≤ 8) then (255,198,103)
        else if x < 28 || x ≥ 948 then (19,32,56)
        else if dy ≤ h && (x-28)%5 < 3 then
          if x < cursor then (78,230,198) else if strong then (255,255,255) else (125,158,218)
        else if dy == 0 || (x-28)%115 == 0 then (46,64,89)
        else (19,32,56)
      bytes := ((bytes.push r.toUInt8).push g.toUInt8).push b.toUInt8
  return .rgb24 bytes 976 104

private def mark (theme : Theme) : View Msg :=
  let bars := [12,24,36,20,28,12].zipIdx.map fun (h,i) =>
    DisplayList.roundedRect ⟨.ofPx (i*6),.ofPx ((36-h)/2),.ofPx (i*6+4),.ofPx ((36+h)/2)⟩
      2 (.solid (theme.color (if i < 3 then .accent else .positive)))
  Canvas (.container bars) ⟨34,36⟩

private def header (m : Model) : View Msg :=
  (HStack (spacing := 12) do
    mark m.theme
    Text "Wave studio" |>.font .title
    View.Spacer
    for (theme,title) in [(Theme.light,"Light"),(.dark,"Dark"),(.highContrast,"Contrast")] do
      Button.styled title (fun s => {s with theme})
        (if theme == m.theme then .prominent else .plain)
    Button (if m.scale == 1 then "125%" else "100%")
      (fun s => {s with scale := if s.scale == 1 then 5/4 else 1})
    Button (if m.direction == .ltr then "RTL" else "LTR")
      (fun s => {s with direction := if s.direction == .ltr then .rtl else .ltr}))
    |>.frame (width := some 976) (height := some 48)

private def preview (m : Model) : View Msg :=
  (VStack (spacing := 0) do
    (HStack (spacing := 12) do
      Icon .volume2 (size := 20) |>.foreground (.ofRgb 78 230 198)
      Text (clips[m.clip]?.getD "Clip") |>.font .headline |>.foreground (.ofRgb 255 255 255)
      View.Spacer
      Text (clock m.cue ++ "   /   1:00") |>.font .monospaced |>.foreground (.ofRgb 212 228 253))
      |>.frame (width := some 920) (height := some 56)
    PixelView (waveform m) (label := some "Waveform"))
    |>.background (.ofRgb 19 32 56)

private def panel (title : String) (icon : Symbol) (content : ViewM Msg PUnit) : View Msg :=
  (VStack (spacing := 16) (alignment := .leading) do
    Label title icon (iconSize := 21) |>.font .headline |>.foreground .accent
    content)
    |>.frame (width := some 272) (height := some 248)
      (alignment := {horizontal := .leading,vertical := .top})
    |>.padding 20 |>.background .surface

-- Tiny cover illustrations share the audio preview's cool shadows and warm highlights.
private def cover (i : Nat) : Image := Image.ofFn 34 34 fun x y =>
  let dx := x - 21 + (21 - x)
  let dy := y - 12 + (12 - y)
  if i == 0 then
    if y > 29 - x/3 then .ofRgb 20 53 79
    else if y > 14 + x/3 then .ofRgb 157 67 98
    else if dx*dx + dy*dy ≤ 36 then .ofRgb 255 250 206
    else .ofRgb 255 (131+3*y).toUInt8 94
  else if i == 1 then
    if y > 20 then
      if dx ≤ (y*5)%8 && y % 3 == 0 then .ofRgb 147 201 250 else .ofRgb 20 83 137
    else if dx*dx + dy*dy ≤ 25 || (3*x+17*y)%73 == 0 then .ofRgb 222 243 255
    else .ofRgb 27 37 (71+2*y).toUInt8
  else if (x*2+y)%11 < 2 && (x+3*y)%17 < 12 then .ofRgb 157 252 223
  else .ofRgb 14 (108+y).toUInt8 (154-y).toUInt8

private def library (m : Model) : View Msg :=
  panel "Library" .folderOpen do
    (ListView #[0,1,2] id (label := "Samples") fun i => HStack (spacing := 12) do
      View.Image (cover i)
      Button.styled (clips[i]?.getD "Clip") (fun s => {s with clip := i,cue := 0})
        (if i == m.clip then .prominent else .plain))
      |>.frame (width := some 272) (height := some 140) (alignment := {horizontal := .leading})
    HStack (spacing := 10) do
      Chip "48 kHz"
      Chip "24 bit"
      Chip (if m.stereo then "Stereo" else "Mono")

private def mixer (m : Model) : View Msg :=
  panel "Mixer" .settings do
    HStack do
      Text "Gain"
      Text s!"{m.gain}%" |>.monospacedDigits |>.foreground .secondary
    Slider "Gain" ⟨m.gain,fun gain s => {s with gain}⟩ 0 100 5 272
    Stepper "Loops" ⟨m.loops,fun loops s => {s with loops}⟩ 1 8
    Toggle "Fade in" ⟨m.fade,fun fade s => {s with fade}⟩
    Checkbox "Normalize" ⟨m.normalize,fun normalize s => {s with normalize}⟩

private def output (m : Model) : View Msg :=
  panel "Output" .download do
    VStack (spacing := 6) (alignment := .leading) do
      Text "Clip name" |>.font .headline
      TextField.singleLine "Clip name" ⟨m.name,fun name s => {s with name}⟩
    Picker "Format" ⟨m.format,fun format s => {s with format}⟩
      #[("WAV","WAV"),("FLAC","FLAC"),("MP3","MP3")] .segmented
    Button.prominent "Add to queue" (fun s => {s with queue := (s.name ++ "." ++ s.format) :: s.queue})
      |>.disabled (m.name.isEmpty || m.queue.length ≥ 4)

private def details (m : Model) : View Msg :=
  HStack (spacing := 20) do
    panel "Channels" .volume2 do
      RadioGroup "Mode" ⟨m.stereo,fun stereo s => {s with stereo}⟩ #[(true,"Stereo"),(false,"Mono")]
    panel "Sharing" .lock do
      Form (Section "Local preview" do
        SecureField "Access code" ⟨m.pin,fun pin s => {s with pin}⟩
        Text "Code stays in memory" |>.font .caption)
    panel "Queue" .list do
      if m.queue.isEmpty then Text "No clips yet" |>.foreground .secondary
      for file in m.queue do Text file |>.font .caption
      (Button.destructive "Clear queue" (fun s => {s with queue := []})).disabled m.queue.isEmpty

private def footer (m : Model) : View Msg :=
  let position := fun (n : Nat) => if m.direction == .rtl then 60 - n else n
  (HStack (spacing := 14) do
    IconButton (if m.direction == .ltr then .skipBack else .skipForward) "Previous cue"
      (fun s => {s with cue := s.cue - 6})
    Slider "Cue" ⟨position m.cue,fun cue s => {s with cue := position cue.floor.toNat}⟩ 0 60 1 170
    IconButton (if m.direction == .ltr then .skipForward else .skipBack) "Next cue"
      (fun s => {s with cue := min 60 (s.cue + 6)})
    View.Spacer
    ProgressView "Queue" m.queue.length 4 154 |>.font .caption
    View.Spacer
    Link "Reset" (fun s => {theme := s.theme,scale := s.scale,direction := s.direction})
    DisclosureGroup.header "Details" ⟨m.details,fun details s => {s with details}⟩)
    |>.frame (width := some 976) (height := some 40)

/-- The native program and all twelve snapshots use the same view. -/
def view (m : Model) : View Msg :=
  (VStack (spacing := 20) do
    header m
    preview m
    if m.details then details m
    else
      HStack (spacing := 20) do
        library m
        mixer m
        output m
    footer m)
    |>.padding 24 |>.background .canvas |>.theme m.theme
    |>.environment .textScale m.scale |>.environment .layoutDirection m.direction

/-- Start at the requested palette, text scale and layout direction. -/
def program (theme : Theme := .light) (scale : Rat := 1) (direction : LayoutDirection := .ltr) :=
  App.simple ({theme,scale,direction} : Model) view "Gallery"

private def screenshot (f : LayoutFonts .default) (theme : Theme) (scale : Rat)
    (direction : LayoutDirection) : Result ByteArray := do
  let m ← Headless.start (program theme scale direction) {
    context := {fonts := f,constraints := .tight ⟨.ofPx width,.ofPx height⟩}
    target := {w := width,h := height,background := theme.color .canvas} }
  for step in m.steps do
    if let some e := step.output.errors.head? then throw e
  let some root := m.state.host.route.root | throw (.notFound "gallery layout")
  for n in A11y.nodes root do
    if let some p := n.paragraph then
      let o := n.textOrigin
      let r := n.visibleFrame
      if o.x < r.x0 || o.y < r.y0 || o.x + p.contentWidth > r.x1 || o.y + p.size.h > r.y1 then
        throw (.invalidArgument s!"clipped {A11y.nameOf n.source} at {o.x},{o.y} size {p.contentWidth}×{p.size.h} in {r.x0},{r.y0}…{r.x1},{r.y1}")
  m.png

private def editQueue : UITest Unit := do
  let app ← launch (program .dark (5/4) .rtl)
  app.tap (.button "Add to queue")
  app.expect (.text "25%")
  app.tap (.button "Details")
  app.expect (.text "Morning mix.WAV")
  app.tap (.button "Clear queue")
  app.expect (.text "No clips yet")
  app.expect (.text "0%")

/-- Check the initial native program's layout and exact full-window pixels. -/
def suite : Suite where
  name := "apps.gallery"
  run := do
    let .ok f := fonts | return ← expect "gallery fonts" false
    let mut failures := 0
    for (theme,t) in [(Theme.light,"light"),(.dark,"dark"),(.highContrast,"contrast")] do
      for (scale,k) in [((1 : Rat),"100"),(5/4,"125")] do
        for (direction,d) in [(LayoutDirection.ltr,"ltr"),(.rtl,"rtl")] do
          let name := s!"{t}-{k}-{d}"
          match screenshot f theme scale direction with
          | .ok png => failures := failures + (← Kit.golden ("gallery" / s!"{name}.png") png)
          | .error err => failures := failures + (← expect s!"{name}: {err}" false)
    match UITest.run {fonts := f,width,height,background := Theme.dark.color .canvas} editQueue with
    | .ok _ => return failures
    | .error e => return failures + (← expect s!"gallery queue: {e}" false)

end Tests.Apps.Gallery

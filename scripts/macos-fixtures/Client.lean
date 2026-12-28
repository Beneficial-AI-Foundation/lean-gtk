import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Modifiers
import LeanGtk.View.DragDrop
import LeanGtk.View.Primitives

/-! # Portable AppKit driver link and teardown test (Plan.md §3.4, §4.10 B-9) -/
open LeanGtk

private def app : Program Nat Nat Nat Nat where
  init := (0,[.clipboardRead fun _ => 99,.app 1])
  update n _ := (n,[])
  onEffect id n := if id == 0 then some n else none
  scene n := Window "Mac λ" (Text (toString n))

/-- Enough coloured frames for every answer that the stand-in gives. -/
private def frames : Program Nat Nat Nat Nat where
  init := (0,[.app 1])
  update n _ := (n,if n < 30 then [.app (n+1)] else [])
  onEffect _ n := some n
  scene n := Window "Mac λ" (Text (toString n))

/-- Draws a second frame only when the message for About arrives. -/
private def answered : Program Nat Nat Nat Nat where
  init := (0,[])
  update n _ := (n,[])
  scene n := Window "Mac λ" (Text (toString n))

private inductive Choice where
  | plain
  | activated (token : UserActivation)
  | ended (result : Mac.Panels.Completion)

/-- Open… in the menu bar: a panel for a choice of the user, and a message without one. -/
private def opening : Program Nat Choice String Nat where
  init := (0,[])
  update msg n := (n+1,match msg with
    | .plain => [.app "plain"]
    | .activated token => [.app "asked",.openDialog token {id := 5,mode := .openFile,title := "Open",types := ["nes"]}]
    | .ended (.selected grant) => [.app grant.path]
    | .ended (.cancelled _) => [.app "cancelled"]
    | .ended (.failed _) => [.app "failed"])
  scene n := Window "Mac λ" (Text (toString n))

/-- Pictures arrive all the time, and each is a frame. The model has their number and that of the choices. A
message is a picture or, from the menu, the number of pictures for which the menu was made. -/
private def zooming : Program (Nat × Nat) (Option Nat) String Nat where
  init := ((0,0),[.app "picture"])
  update msg m := match msg with
    | none => ((m.1+1,m.2),if m.1 < 9 then [.app "picture"] else [])
    | some n => ((m.1,m.2+1),[.app s!"zoom {n}"])
  onEffect _ _ := some none
  scene m := Window "Mac λ" (Text s!"{m.1} {m.2}")

/-- Files can be dropped on the left half. -/
private def taking : Program Nat DroppedFiles String Nat where
  init := (0,[])
  update d n := (n+1,d.files.toList.map fun f => .app f.path)
  scene _ := Window "Mac λ" (HStack (spacing := 0) do
    (View.Spacer ⟨16,32⟩ 0).onFileDrop id
    View.Spacer ⟨16,32⟩ 0)

private def bar : Image := Image.ofFn 32 1 fun _ _ => .ofRgb 42 53 65

/-- The stand-in corrupts the first readback. Retry in a new window and
require the application effect to produce a second checked publication. Then
run many checked frames through surfaces, and two through images only. The fifth window
has a message for About, the sixth opens panels from its menu,
files are dropped on the seventh, opened with the program in the eighth, the ninth has full screen, an
input method writes into the tenth, the pointer has two shapes over the eleventh, effects of the twelfth are
answered later, two fingers pinch over the thirteenth, choices in the menu of the fourteenth are read one
frame late, every other message of the timer of the fifteenth changes nothing in view, and in the last two much input waits:
scrolls of a trackpad, which merge, and clicks of a wheel, which do not. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Mac.Loop.Config Nat .default := {
    backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true}
  let calls ← IO.mkRef #[]
  let run := Driver.Mac.run app cfg (services := {
    appearance := true
    accessibility := true
    pasteboard := true
    menu := some fun n => MenuCommands.build n [
      {group := "File",key := "run",title := "Run λ",message := n},
      {group := "File",key := "stop",title := "Stop",message := n,enabled := fun _ => false}]}) fun n => do
    calls.modify (·.push n)
    return some 7
  try
    discard run
    return 1
  catch e =>
    unless e.toString.contains "layer readback mismatch" do throw e
  let stats ← run
  unless stats == {frames := 2,checked := 2,surfaces := 2} && (← calls.get) == #[1] do
    throw (.userError s!"unexpected AppKit transcript {repr stats}")
  let cfg := {cfg with backend.background := .ofRgb 200 120 40}
  let stats ← Driver.Mac.run frames cfg fun n => return some n
  IO.println s!"AppKit driver: {repr stats}"
  -- 31 models and a resize. Four images: once while all three surfaces are
  -- held, and after a failed write, assignment and creation. Three surfaces
  -- are created for each size.
  unless stats == {frames := 32,checked := 32,surfaces := 28,reused := 22} do
    throw (.userError "unexpected use of surfaces")
  if (← Driver.Mac.room) != ⟨1440,800⟩ then throw (.userError "wrong room on the screen")
  let stats ← Driver.Mac.run {frames with
      update := fun n _ => (n,[])
      scene := fun n => {frames.scene n with options :=
        {minimum := some ⟨20,8⟩,maximum := some ⟨32,48⟩}}}
    {cfg with layerSurfaces := false} fun n => return some n
  -- The stand-in chose About in this window, which has no message for it.
  let unsolicited := Error.protocol "AppKit" "unsolicited About"
  unless stats == {frames := 2,checked := 2,refused := 1,refusal := some unsolicited} do
    throw (.userError s!"unexpected use of images {repr stats}")
  let stats ← Driver.Mac.run answered {cfg with layerSurfaces := false} (services := {about := some 7})
  unless stats == {frames := 2,checked := 2} do
    throw (.userError s!"unexpected answer to About {repr stats}")
  let log ← IO.mkRef #[]
  let stats ← Driver.Mac.run opening
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    (fun entry => do log.modify (·.push entry); return none)
    (services := {
      panel := some .ended
      menu := some fun n => MenuCommands.build n [
        {group := "File",key := "open",title := "Open",message := .plain,activated := some .activated}]})
  -- The record with an unknown cause, the one with the revision 0, and the path with a line break.
  unless stats.frames == 6 && stats.refused == 3 &&
      (← log.get) == #["plain","asked","failed","asked","/chosen.NES"] do
    throw (.userError s!"unexpected panels from the menu {repr stats} {← log.get}")
  log.set #[]
  let stats ← Driver.Mac.run taking
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    fun entry => do log.modify (·.push entry); return none
  -- A bad record, a drop that is gone, a bad name, a reply for another drop, and opened files without a handler.
  unless stats.frames == 1 && stats.unchanged == 1 && stats.refused == 5 && (← log.get) == #["/a b.pdf","/ø.pdf"] do
    throw (.userError s!"unexpected file drops {repr stats} {← log.get}")
  log.set #[]
  let stats ← Driver.Mac.run {
      init := (0,[])
      update := fun path n => (n+1,[.app path])
      scene := fun n => Window "Mac λ" (Text (toString n)) : Program Nat String String Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    (fun entry => do log.modify (·.push entry); return none) (services := {opened := some (·.path)})
  -- A name with a line break, and a batch that is gone.
  unless stats.frames == 5 && stats.refused == 2 &&
      (← log.get) == #["/z.nes","/ø.nes","/a b.nes","/last.nes"] do
    throw (.userError s!"unexpected opened files {repr stats} {← log.get}")
  let heard ← IO.mkRef #[]
  let stats ← Driver.Mac.run {
      init := (0,[])
      update := fun on n => (n+1,[.app on])
      subscriptions := fun _ => [.fullScreen id]
      scene := fun n => {Window "Mac λ" (Text (toString n)) with
        options := {fullScreen := n < 2,maximum := some ⟨32,48⟩}} : Program Nat Bool Bool Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    fun on => do heard.modify (·.push on); return none
  -- The record with a state that is none.
  unless stats.frames == 4 && stats.refused == 1 && (← heard.get) == #[false,true,false] do
    throw (.userError s!"unexpected full screen {repr stats} {← heard.get}")
  log.set #[]
  let stats ← Driver.Mac.run {
      init := ("",[])
      update := fun s _ => (s,[.app s])
      scene := fun s => Window "Mac λ" (TextField "Name" ⟨s,id⟩) : Program String String String Nat}
    {backend := {fonts := .single face,controlMotion := false},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    fun entry => do log.modify (·.push entry); return none
  -- The record of a text that was lost.
  unless stats.refused == 1 && (← log.get) == #["a","a日","a本"] do
    throw (.userError s!"unexpected text of an input method {repr stats} {← log.get}")
  let stats ← Driver.Mac.run {
      init := (0,[])
      update := fun _ n => (n,[])
      scene := fun _ => Window "Mac λ" (HStack (spacing := 0) do
        (View.Spacer ⟨16,32⟩ 0).pointer .text
        (View.Spacer ⟨16,32⟩ 0).pointer .northWest) : Program Nat Nat Nat Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
  -- The shape that the stand-in refused.
  unless stats.frames ≥ 1 && stats.refused == 1 && stats.refusal == some (.unsupported "AppKit mouse pointer") do
    throw (.userError s!"unexpected shapes of the pointer {repr stats}")
  -- The handler answers the first effect before it returns, another thread the second one 50 ms later, and
  -- nobody the third one. The stand-in closes the window while that one waits.
  let late : Driver.Late Nat ← Driver.Late.new
  let seen ← IO.mkRef (#[] : Array (EffectId × Nat))
  let answers ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Bool)))
  let early ← late.answer 0 (some 5)
  let handler := fun (id : EffectId) (n : Nat) => do
    seen.modify (·.push (id,n))
    if n == 1 then discard (late.answer id (some n))
    if n == 2 then answers.set (some (← IO.asTask (prio := .dedicated) do
      IO.sleep 50
      let first ← late.answer id (some n)
      let second ← late.answer id (some 8)
      let unknown ← late.answer (id+1000) (some 9)
      return first.isOk && second.isOk && unknown.isOk))
    return .later
  let stats ← Driver.Mac.run {
      init := (0,[.app 1])
      update := fun n _ => (n,[.app (n+1)])
      onEffect := fun _ n => some n
      scene := fun n => Window "Mac λ" (Text (toString n)) : Program Nat Nat Nat Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    (late := some ⟨late,handler⟩)
  let some answers ← answers.get | throw (.userError "no second effect")
  let after ← late.answer 0 (some 5)
  -- The second answer and the unknown id.
  unless (← IO.ofExcept (← IO.wait answers)) && !early.isOk && !after.isOk && stats.code == 0 &&
      stats.frames == 3 && stats.refused == 2 && stats.refusal matches some (.notFound _) &&
      (← seen.get).map (·.2) == #[1,2,3] do
    throw (.userError s!"unexpected late answers {repr stats} {← seen.get}")
  log.set #[]
  let side := fun (name : String) =>
    (View.Spacer ⟨16,32⟩ 0).onMagnify fun e => s!"{name} {repr e.phase} {e.position.x.units / 64} {e.change}"
  let stats ← Driver.Mac.run {
      init := (0,[])
      update := fun line n => (n,[.app line])
      scene := fun _ => Window "Mac λ" (HStack (spacing := 0) do side "a"; side "b") : Program Nat String String Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    fun entry => do log.modify (·.push entry); return none
  let phase := fun (name : String) (p : MagnifyPhase) (rest : String) => s!"{name} {repr p} {rest}"
  -- The record with a field that must be zero is refused. A place counts from the view, and a change is limited.
  unless stats.refused == 1 && (← log.get) == #[phase "a" .began "4 0",phase "a" .changed "28 6554",
      phase "a" .ended "28 0",phase "b" .began "4 0",phase "b" .changed "5 -32768",phase "b" .cancelled "5 0",
      phase "a" .began "4 655",phase "a" .ended "4 0"] do
    throw (.userError s!"unexpected pinches {repr stats} {← log.get}")
  log.set #[]
  let stats ← Driver.Mac.run zooming
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
    (fun entry => do
      if entry == "picture" then return some 0
      log.modify (·.push entry)
      return none)
    (services := {menu := some fun m => MenuCommands.build m [
      {group := "View",key := "undo",title := "Undo",message := none,enabled := fun m => m.1 > 1 && m.1 % 2 == 0},
      {group := "View",key := "out",title := "Zoom out",message := some m.1}]})
  -- Each choice gets the message of the menu of now, which is that of a later frame than the choice.
  unless stats.refused == 0 && (← log.get) == #["zoom 1","zoom 3","zoom 5"] do
    throw (.userError s!"unexpected menu choices one frame late {repr stats} {← log.get}")
  log.set #[]
  let stats ← Driver.Mac.run {
      init := (0,[.after 1000000 1])
      update := fun n _ => (n,.app s!"tick {n}" :: if n < 7 then [.after 1000000 (n+1)] else [])
      scene := fun n => Window "Mac λ" (Text (toString (n/2))) : Program Nat Nat String Nat}
    {backend := {fonts := .single face},size := ⟨32,32⟩,checkFrames := true}
    fun entry => do log.modify (·.push entry); return none
  -- The pictures 0 to 3 are shown, each once. A surface that is used again gets what it missed.
  unless stats == {frames := 4,checked := 4,surfaces := 4,reused := 2,unchanged := 4} &&
      (← log.get) == (Array.range 7).map (s!"tick {·+1}") do
    throw (.userError s!"unexpected frames for ticks that change nothing {repr stats} {← log.get}")
  let burst := do
    log.set #[]
    Driver.Mac.run {
        init := (0,[])
        update := fun d n => (n+d,[.app (if d == 0 then "press" else s!"scroll {d}")])
        scene := fun n => Window "Mac λ" (.emit {
          kind := .custom "Page"
          props := {minimum := ⟨32,32⟩,clipped := true
                    draw := some fun _ _ _ => .transform ⟨1,0,0,1,0,((n % 32 : Int) : Rat)⟩ (.image bar .nearest)}
          handlers := {
            onTap := some 0
            onAdjust := some fun
              | .wheel d => some (d.y.units / 64)
              | _ => none}}) : Program Int Int String Int}
      {backend := {fonts := .single face,controlMotion := false},size := ⟨32,32⟩,checkFrames := true,layerSurfaces := false}
      fun entry => do log.modify (·.push entry); return none
  let stats ← burst
  -- Two groups, because nothing is merged across the press. The first picture is a frame too, and so is the press,
  -- which marks the view.
  unless stats.frames == 4 && stats.checked == 4 && stats.merged == 198 && stats.refused == 0 &&
      (← log.get) == #["scroll 120","press","scroll 80"] do
    throw (.userError s!"unexpected frames for 200 scrolls that waited {repr stats} {← log.get}")
  let stats ← burst
  unless stats.frames == 22 && stats.merged == 0 && stats.refused == 0 &&
      (← log.get) == .replicate 12 "scroll 1" ++ #["press"] ++ .replicate 8 "scroll 1" do
    throw (.userError s!"unexpected clicks of a wheel {repr stats} {← log.get}")
  return 0

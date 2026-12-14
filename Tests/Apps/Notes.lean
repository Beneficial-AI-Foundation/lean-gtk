import Tests.Scenes.Notes
import Tests.Apps.Counter
import LeanGtk.Backend.X11.XdndRoute
import LeanGtk.Backend.Headless

/-! # Two real windows under scripted input (Plan.md §4.6 H-5/H-7, §4.11 C-3/C-4) -/

namespace Tests.Apps.Notes
open LeanGtk LeanGtk.X11 Tests.Scenes.Notes

private abbrev M := Windows.Machine Model Msg Empty Unit .default
private abbrev Out := Windows.Output Msg Empty

private def check (ok : Bool) (label : String) : Result Unit :=
  if ok then .ok () else .error (.invalidArgument ("Notes " ++ label))

private def settled (m : M) (out : Out) : Result M := do
  if let some err := out.errors[0]? then throw err
  check (!m.busy) "unconsumed input"
  return m

private def boot (f : LayoutFonts .default) : Result M := do
  let cfg : Runtime.Config Msg .default := {
    context := {fonts := f,constraints := .tight size}
    target := {w := 608,h := 496}}
  let (m,out) ← Windows.start program cfg .ordinary true
  check (out.frames.size == 2) "missing initial window"
  settled m out

private def window (m : M) (key : WindowKey) : Result (Windows.WindowState Msg .default) :=
  match m.state.lookup key with
  | some w => .ok w
  | none => .error (.invalidArgument "missing window")

private def owner (m : M) (key : WindowKey) : Result WindowRoster.Owner :=
  match m.state.roster.owner? key with
  | some o => .ok o
  | none => .error (.invalidArgument "missing owner")

private def nodes (m : M) (key : WindowKey) : Result (List (LaidOut Msg .default)) := do
  let some root := (← window m key).host.route.root | throw (.invalidArgument "missing root")
  return A11y.nodes root

private def center (b : Rect) : Point :=
  ⟨⟨(b.x0.units+b.x1.units)/2⟩,⟨(b.y0.units+b.y1.units)/2⟩⟩

private def find (m : M) (label : String) (key : WindowKey := .main) : Result Point := do
  for n in (← nodes m key) do
    if A11y.nameOf n.source == label && !decide n.visibleFrame.IsEmpty then
      return center n.visibleFrame
  throw (.invalidArgument ("missing control " ++ label))

private def send (m : M) (raw : RawEvent) (key : WindowKey := .main) : Result (M × Out) := do
  let (n,out) ← Windows.step program m (.native (← owner m key) raw)
  return (← settled n out,out)

private def press (m : M) (label : String) (key : WindowKey := .main) : Result (M × Out) := do
  let p ← find m label key
  let (m,_) ← send m (.pointer {position := p,action := .down 1}) key
  send m (.pointer {position := p,action := .up 1}) key

private def click (m : M) (label : String) (key : WindowKey := .main) : Result M := do
  return (← press m label key).1

private def capture (m : M) (key : WindowKey) : Result (ByteArray × List String) := do
  let some front := (← window m key).front | throw (.invalidArgument "missing surface")
  let mut coords := #[]
  for n in (← nodes m key) do
    let label := A11y.nameOf n.source
    if !label.isEmpty && !decide n.visibleFrame.IsEmpty then
      let p := center n.visibleFrame
      coords := coords.push s!"{label} ({p.x.toRat.floor},{p.y.toRat.floor})"
  return (← Png.encode front.surface,coords.toList)

/-- Write real published surfaces and print label centers for the live X11 script. -/
def inspect (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let .ok f := Tests.Apps.fonts | throw (IO.userError "missing Notes fonts")
  let .ok start := boot f | throw (IO.userError "Notes boot failed")
  let cases : List (String × WindowKey × Result M) := [
    ("editor",.main,.ok start),("library",libraryKey,.ok start),
    ("file",.main,click start "File"),("edit",.main,click start "Edit"),
    ("rename",.main,click start "Rename"),
    ("open",.main,click start "Open sample" libraryKey)]
  for (name,key,result) in cases do
    match result.bind (capture · key) with
    | .error e => IO.println s!"{name} failed {e}"
    | .ok (png,coords) =>
      IO.FS.writeBinFile (dir / (name ++ ".png")) png
      IO.println (name ++ " " ++ String.intercalate ", " coords)


private def chord (m : M) (logical : LogicalKey) (ctrl := true) (shift := false) : Result M := do
  let k : KeyEvent := {physical := 28,logical,down := true,modifiers := {control := ctrl,shift}}
  let (n,_) ← send m (.key k)
  return (← send n (.key {k with down := false})).1

private def dialogs (m : M) : Result M := do
  let m ← click m "Tide pools" libraryKey
  check (m.state.model.selected == 1 && (← window m .main).title == "Field Notes - 2 - Selected")
    "selection did not propagate"
  let m ← click m "File"
  check (m.state.model.menu == some "File") "File menu"
  let (m,out) ← press m "Open sample"
  let live := (← window m .main).host.route.activation
  let main ← owner m .main
  check (out.records.any fun (o,r) => match r.request with
    | .privileged act (.openDialog request) => o == main && request.mode == .openFile &&
        live.accepts .default act
    | _ => false) "missing activated open dialog"
  let m ← click m "Morning ferry.txt"
  check (m.state.model.opened.isNone) "selection alone granted access"
  let m ← click m "Open"
  check (m.state.model.opened.map (·.path) == some "/Samples/Morning ferry.txt" &&
    m.state.model.note.title == "Morning ferry") "chooser confirmation"
  let m ← click m "Rename"
  check m.state.model.dialog.isSome "missing rename sheet"
  let blocked ← click m "Tide pools" libraryKey
  let blocked ← click blocked "New note"
  check (blocked.state.model.selected == 3 && blocked.state.model.dialog.isSome &&
    blocked.state.model.notes.size == 4) "modal escape to a background control"
  let m ← chord (← click blocked "Note name") (.character 'a')
  let (m,_) ← send m (.text (.commit "Sunrise"))
  let m ← click m "Save"
  check (m.state.model.note.title == "Sunrise" && m.state.model.dialog.isNone) "rename commit"
  let m ← chord m (.character 'r')
  check m.state.model.dialog.isSome "rename shortcut"
  let m ← chord m .escape false
  check (m.state.model.dialog.isNone && m.state.model.note.title == "Sunrise") "escape sheet"
  return m

private def slot (m : M) : Result (WindowRoster.Owner × Clipboard.Request Msg .default) := do
  let some (o,r) := m.clipboard | throw (.invalidArgument "missing clipboard receipt")
  let live := (← window m o.key).host.route.activation
  let some request ← Clipboard.request .default live r.request
    | throw (.invalidArgument "not a clipboard command")
  return (o,request)

private def reply (m : M) (o : WindowRoster.Owner) (msg : Msg) : Result M := do
  let (n,out) := Windows.resume program (← m.completeClipboard o (some msg))
  settled n out

private def clipboard (m : M) : Result M := do
  let m ← click m "Note body"
  let (m,_) ← send m (.text (.commit "Café"))
  let text := m.state.model.note.body
  check (text.contains "Café") "text commit"
  let m ← click (← click m "Edit") "Copy note"
  let (o,.copy payload) ← slot m | throw (.invalidArgument "missing copy")
  check (payload.bytes == text.toUTF8) "clipboard bytes"
  let m ← chord (← m.completeClipboard o none) (.character 'n')
  check (m.state.model.selected == 4 && m.state.model.note.body.isEmpty) "new note shortcut"
  let m ← chord m (.character 'v') true true
  let (o,.paste deliver) ← slot m | throw (.invalidArgument "missing paste")
  let pasted ← reply m o (deliver payload)
  check (pasted.state.model.note.body == text && pasted.state.model.status == "Pasted")
    "UTF-8 paste into a new note"
  let changed ← click m "Tide pools" libraryKey
  let stale ← reply changed o (deliver payload)
  check (stale.state.model.selected == 1 && stale.state.model.note.body == changed.state.model.note.body)
    "delayed paste reached a different note"
  return pasted

private def drop (m : M) : Result Unit := do
  let addr : Xdnd.Address := ⟨← owner m .main,⟨0x200000,.window,1⟩⟩
  let p ← find m "Attach files"
  let r : XdndRoute.Receiver Msg .default := XdndRoute.start addr
  let prior := (← window m .main).host.route.activation.issued
  let (r,m,.none) ← r.step m addr 1 (.enter 90 5 .files)
    | throw (.invalidArgument "XDND enter")
  let (r,m,.status _ true) ← r.step m addr 2 (.position 90 20 p true)
    | throw (.invalidArgument "XDND position")
  let (r,m,.convert req) ← r.step m addr 3 (.drop 90 21)
    | throw (.invalidArgument "XDND drop")
  check m.state.model.note.attachments.isEmpty "attachment before selection completion"
  let bytes := "file:///tmp/sea%20glass.txt\r\nfile:///tmp/cove.txt\r\n".toUTF8
  let (_,m,.finished _ true) ← r.step m addr 4 (.selection req 90 bytes)
    | throw (.invalidArgument "XDND selection")
  let (n,out) := Windows.resume program m
  let n ← settled n out
  check (n.state.model.note.attachments.map (·.path) == #["/tmp/sea glass.txt","/tmp/cove.txt"] &&
    (← window n .main).host.route.activation.issued == prior &&
    (← window n .main).title == "Field Notes - 5 - Attached") "validated grants and privacy"

/-- Send native pointer, keyboard, text, clipboard and XDND input through the
shared model and inspect its real published windows at each checkpoint. -/
def script (f : LayoutFonts .default) : Result Unit := do
  drop (← clipboard (← dialogs (← boot f)))

/-- Phase 10 headless interaction suite. -/
def suite : Suite where
  name := "apps.notes"
  run := do
    let .ok f := Tests.Apps.fonts | return ← expect "Notes fonts" false
    match script f with
    | .ok () => expect "Notes interactions" true
    | .error e => expect s!"Notes interactions ({e})" false

end Tests.Apps.Notes

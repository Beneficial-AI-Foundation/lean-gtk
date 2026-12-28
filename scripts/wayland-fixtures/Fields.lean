import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor

/-! # Fields and clipboard commands under a real compositor (docs/wayland-clipboard-plan.md §5.9)

Run only by `scripts/wayland-clipboard.sh`. Every row of the window is 60 or 75 pixels high: a field of one
line, a field for a password, an editor, and the buttons Copy, Twice, Paste and Long. The effect prints a
line for every change, so the script reads the state from the output. The password in the output is for
this test alone. Escape ends the program, which then prints what the driver counted. -/
open LeanGtk

/-- Lean's runtime ignores `SIGPIPE`. A program that hosts the toolkit may not, so here the signal ends
the process. The script has the C function. -/
@[extern "fields_mortal"] private opaque mortal : IO Unit

private structure Model where
  line : String := ""
  secret : String := ""
  area : String := ""
  token : Option UserActivation := none
  /-- The keys that went down since the window has the keyboard. -/
  down : List UInt32 := []
  /-- How many of them, and how many buttons, were released. The script waits for this after it has pressed
  some. The release of a key that another window heard go down does not count. -/
  keys : Nat := 0
  /-- Presses of a key by the compositor, and the repeats that the driver makes of them. -/
  presses : Nat := 0
  repeats : Nat := 0
  clicks : Nat := 0

private inductive Msg where
  | line (text : String)
  | secret (text : String)
  | area (text : String)
  | act (e : Event) (token : UserActivation)
  | over (inside : Bool)
  | key (e : KeyEvent)
  | window (e : WindowEvent)
  | copy (texts : List String)
  | paste
  | heard (text : String)

/-- The script knows this text too: 3 MiB in lines of 16 bytes. -/
private def long : String := String.join (List.replicate 196608 "0123456789abcd\u00e9")

private def shown (text : String) : String :=
  if text.utf8ByteSize < 200 then text.replace "\n" "⏎"
  else s!"#{text.utf8ByteSize} {if text == long then "long" else "other"}"

private def update : Msg → Model → Model × List (Cmd Msg String)
  | .line text,m => ({m with line := text},[.app s!"line={shown text}"])
  | .secret text,m => ({m with secret := text},[.app s!"secret={shown text}"])
  | .area text,m => ({m with area := text},[.app s!"area={shown text}"])
  | .act e token,m =>
    let m := {m with token := some token}
    match e.raw with
    | .pointer {action := .up _,..} => ({m with clicks := m.clicks+1},[.app s!"clicks={m.clicks+1}"])
    | _ => (m,[])
  | .over inside,m => (m,[.app s!"over={inside}"])
  | .key e,m =>
    if e.repeat then ({m with repeats := m.repeats+1},[.app s!"repeats={m.repeats+1}"])
    else if e.down then ({m with presses := m.presses+1,down := e.physical :: m.down},
      .app s!"presses={m.presses+1}" :: if e.logical == .escape then [.quit] else [])
    else if m.down.contains e.physical then
      ({m with keys := m.keys+1,down := m.down.erase e.physical},[.app s!"keys={m.keys+1}"])
    else (m,[])
  | .window (.focus on),m => ({m with down := []},[.app s!"focus={on}"])
  | .window _,m => (m,[])
  -- All of them with the token of one press.
  | .copy texts,m => (m,m.token.toList.flatMap fun t => texts.map (.clipboardWrite t))
  | .paste,m => (m,[.clipboardRead .heard])
  | .heard text,m => (m,[.app s!"heard={shown text}"])

private def editor {lim : Limits} (face : Face lim) (text : String) : View Msg := Id.run do
  let .ok b := TextBuffer.ofString lim text | return Text "too long"
  let .ok e := EditorLayout.make {primary := face} b ⟨600,60⟩ 16 20 | return Text "no layout"
  return TextEditor.editable "Area" e .area

private def row (v : View Msg) (height : Len) : View Msg :=
  v |>.frame (width := some 600) (height := some height)

private def app {lim : Limits} (face : Face lim) : Program Model Msg String Unit where
  init := ({},[])
  update := update
  subscriptions _ := [.activated .act,.rawKeys .key,.windowEvents .window]
  scene m := Window "Fields" ((VStack (spacing := 0) do
    row (TextField "Line" ⟨m.line,.line⟩) 60
    row (SecureField "Secret" ⟨m.secret,.secret⟩) 60
    row (editor face m.area) 60
    row (Button "Copy" (.copy ["by a click"])) 75
    row (Button "Twice" (.copy ["the first","the second"])) 75
    row (Button "Paste" .paste) 75
    row (Button "Long" (.copy [long])) 75).onHover .over)

/-- The socket of the private compositor, the time for a transfer in milliseconds, and the most bytes
that a clipboard text may have. -/
def main (args : List String) : IO UInt32 := do
  mortal
  let [path,window,most] := args | throw (.userError "usage: SOCKET MILLISECONDS BYTES")
  let some window := window.toNat? | throw (.userError "not a time")
  let some most := most.toNat? | throw (.userError "not a size")
  let lim := {Limits.default with activationWindow := window*1000000,clipboard := most}
  let face ← Driver.checked (Face.parse lim Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config Msg lim := {
    backend := {fonts := .single face,width := 640,height := 480,controlMotion := false}
    path,poolBudget := 8*640*480,stopAfter := some 150000000000}
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let stats ← Driver.Wayland.run (app face) cfg fun text => do
    print text
    return none
  print s!"stats refused={stats.refused} code={stats.code} disconnected={stats.disconnected} frames={
    stats.frames} first={repr stats.refusal}"
  return 0

import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField

/-! # Copy, cut and paste in a text field of an AppKit window (Plan.md §4.6 H-10, §4.9 X-6, §4.11 C-1; docs/requests-plan-2.md §4.3)

Run by `scripts/test-macos-driver.sh`. A second thread makes key events and looks at the clipboard from outside, with
`pbcopy` and `pbpaste`. On macOS the events go through `NSApplication` (`FieldKeys.m`), so a menu could take them
before the window does, and the clipboard is the real one. On other systems `FieldFake.c` stands in for AppKit and two
small scripts for the two commands. That checks this program and the Lean side, and nothing of AppKit.

A made event needs no permission. It also proves nothing about `NSApp.currentEvent`, but a key does not use that: the
router gives the token to the record of the key.
-/
open LeanGtk LeanGtk.Driver

/-- Make a press and a release of this key. The answer is 0, or 1 if the window did not have the keyboard, so that the
event was given to the menu bar and the window without `NSApplication`. -/
@[extern "lgtk_field_lean_key"] private opaque makeKey (code flags : UInt32) (text : @& String) : IO UInt32
/-- What AppKit says about the application, its window and the keys that it saw. -/
@[extern "lgtk_field_lean_state"] private opaque appState : IO String
/-- Bring the window to the front. Whether it has the keyboard. -/
@[extern "lgtk_field_lean_front"] private opaque front : IO Bool

private inductive Msg where
  | changed (text : String)
  | fin
  | menu

private inductive Ask where
  | run
  | value (text : String)

private def program (secure : Bool) : Program String Msg Ask Unit where
  init := ("",[.app .run])
  update msg s := match msg with
    | .changed s => (s,[.app (.value s)])
    | .fin => (s,[.quit])
    | .menu => (s,[])
  onEffect _ _ := some .fin
  scene s := Window "LeanGtk field" (if secure then SecureField "Field" ⟨s,.changed⟩ else TextField "Field" ⟨s,.changed⟩)

/-- The commands read and write UTF-8 only in such a locale. -/
private def locale : Array (String × Option String) := #[("LC_ALL",some "en_US.UTF-8")]

private def setBoard (text : String) : IO Unit := do
  let child ← IO.Process.spawn {cmd := "pbcopy",env := locale,stdin := .piped}
  let (stdin,child) ← child.takeStdin
  stdin.putStr text
  stdin.flush
  drop stdin
  let code ← child.wait
  unless code == 0 do throw (.userError s!"pbcopy ended with {code}")
where drop (_ : IO.FS.Handle) : IO Unit := pure ()

private def getBoard : IO String := do
  let out ← IO.Process.output {cmd := "pbpaste",env := locale}
  unless out.exitCode == 0 do throw (.userError s!"pbpaste ended with {out.exitCode}: {out.stderr}")
  return out.stdout

/-- What a failed step says. -/
private def report (what : String) (values : Array String) : IO String := do
  return s!"FAIL {what}\n  values of the field: {repr values.toList}\n  clipboard: {
    repr (← try getBoard catch e => pure s!"({e})")}\n  {← appState}"

/-- Wait up to 10 seconds. -/
private def wait (what : String) (values : IO.Ref (Array String)) (ok : IO Bool) : IO Unit := do
  let start ← IO.monoMsNow
  repeat
    if ← ok then
      IO.println s!"  ok {what}"
      return
    if (← IO.monoMsNow) > start + 10000 then throw (.userError (← report what (← values.get)))
    IO.sleep 20

private def command : UInt32 := 0x100000

/-- Command with C, X or V. -/
private def chord (c : Char) : IO Unit := do
  let code := match c with | 'c' => 8 | 'x' => 7 | _ => 9
  discard (makeKey code command c.toString)

/-- Select this many letters before the caret. -/
private def selectBack (n : Nat) : IO Unit := do
  for _ in [:n] do discard (makeKey 123 0xa20000 "\uf702")

private def steps (secure : Bool) (values : IO.Ref (Array String)) : IO Unit := do
  let start ← IO.monoMsNow
  let mut key ← front
  while !key && (← IO.monoMsNow) < start + 5000 do
    IO.sleep 50
    key ← front
  IO.println s!"  {← appState}"
  -- The field gets the values in this order, and no other one.
  let expect := fun (what : String) (all : List String) => wait what values do return (← values.get).toList == all
  let board := fun (what text : String) => wait what values do return (← getBoard) == text
  setBoard (if secure then "secret" else "one twö")
  let direct ← makeKey 48 0 "\t"
  if direct != 0 then
    IO.println "  NOTE: the window did not get the keyboard. The keys do not go through NSApplication."
  chord 'v'
  if secure then
    expect "a secure field takes a paste" ["secret"]
    setBoard "other"
    selectBack 3
    chord 'c'
    chord 'x'
    chord 'v'
    expect "copy and cut change nothing, and the paste after them has the clipboard" ["secret","secother"]
    board "nothing of the secret is on the clipboard" "other"
  else
    expect "Command-V pastes what pbcopy wrote" ["one twö"]
    selectBack 3
    chord 'c'
    board "pbpaste reads what Command-C copied" "twö"
    setBoard "before the cut"
    chord 'x'
    board "pbpaste reads what Command-X cut" "twö"
    expect "Command-X took it out of the field, once" ["one twö","one "]
    chord 'v'
    expect "Command-V puts it back" ["one twö","one ","one twö"]
    setBoard ""
    chord 'v'
    -- Nothing tells that it was read, so give it time.
    IO.sleep 1000
    setBoard "\n!"
    chord 'v'
    expect "an empty clipboard pastes nothing, and a line break becomes a space"
      ["one twö","one ","one twö","one twö !"]
    -- Copy without a selection.
    chord 'c'
    IO.sleep 300
    board "Command-C without a selection leaves the clipboard alone" "\n!"

private def run (fonts : LayoutFonts .default) (secure : Bool) : IO Unit := do
  IO.println s!"macos field: {if secure then "a secure field" else "a text field"}"
  let late : Late Unit ← Late.new
  let values ← IO.mkRef (#[] : Array String)
  let worker ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Unit)))
  let effects : LateEffects Ask Unit := ⟨late,fun id e => do
    match e with
    | .value text => values.modify (·.push text); return .now none
    | .run =>
      worker.set (some (← IO.asTask (prio := .dedicated) do
        try steps secure values finally discard (late.answer id (some ()))))
      return .later⟩
  let stats ← Driver.Mac.run (program secure)
    {backend := {fonts},size := ⟨240,64⟩,layerSurfaces := false,stopAfter := some 80000000000}
    -- The rows of an Edit menu have no keys of their own, so they must not take the keys of the field.
    (services := {pasteboard := true,menu := some fun s => MenuCommands.build s [
      {group := "Edit",key := "cut",title := "Cut",message := .menu},
      {group := "Edit",key := "copy",title := "Copy",message := .menu},
      {group := "Edit",key := "paste",title := "Paste",message := .menu}]})
    (late := some effects)
  let some task ← worker.get | throw (.userError s!"the program never started, {repr stats}")
  IO.ofExcept (← IO.wait task)
  unless stats.code == 0 && stats.refused == 0 do
    throw (.userError s!"{← report "the run" (← values.get)}\n  {repr stats}")
  IO.println s!"  ok nothing was refused, {stats.frames} frames"

/-- A text field, then a secure one, each in a window of its own. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  for secure in [false,true] do run (.single face) secure
  return 0

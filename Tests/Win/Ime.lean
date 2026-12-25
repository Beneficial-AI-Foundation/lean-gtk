import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor
import Tests.Win.Event

/-! # Input methods in the Win32 loop (Plan.md §4.6 H-10; docs/windows.md)

Records, their pieces, and whole runs with a stand-in for the shim. The window side is in
`Tests/Backend/WinIme.c`.
-/

namespace Tests.Win.Ime
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := Limits.default
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000

private def units (s : String) : List UInt16 := Utf16.encode s.toList

private def typed (serial : UInt32) (text : String) (unfinished : Bool := false) (cursor : Nat := 0) :
    ByteArray :=
  Event.record 19 serial (lines := if unfinished then 1 else 0) (x := .ofNat cursor) (text := units text)

private def records : Bool :=
  (Win.Ime.notice? (Event.record 19 7 (rep := 1) (x := 2) (y := 40) (lines := 1) (text := units "ab"))).toOption ==
    some (some ⟨7, .preedit, true, 40, 2, units "ab"⟩) &&
  (Win.Ime.notice? (typed 7 "x")).toOption == some (some ⟨7, .commit, false, 0, 0, units "x"⟩) &&
  (Win.Ime.notice? (Event.record 18 1)).toOption == some none &&
  [Event.record 19, Event.record 19 1 (rep := 2), Event.record 19 1 (lines := 2), Event.record 19 1 (x := -1),
    Event.record 19 1 (y := -1), Event.record 19 1 (flags := 1), Event.record 19 1 (dx := 1),
    Event.record 19 1 (dpi := 96), Event.record 19 1 (virtual := 1), (typed 1 "a").push 0].all
      fun b => !(Win.Ime.notice? b).isOk

private def events : Bool :=
  let of (s : String) := (units s).foldl Clipboard.push .empty
  Win.Ime.event .commit 0 (of "a\r\tb\x00\x7f\x1b") == some (.commit "a\n\tb") &&
  Win.Ime.event .commit 0 .empty == none && Win.Ime.event .commit 0 (of "\x01") == none &&
  Win.Ime.event .preedit 0 .empty == some .cancel &&
  -- The cursor counts characters, and an emoji has two units.
  Win.Ime.event .preedit 3 (of "🌍ab") == some (.preedit "🌍ab" 2) &&
  Win.Ime.event .preedit 1 (of "🌍ab") == some (.preedit "🌍ab" 0) &&
  Win.Ime.event .preedit 99 (of "🌍ab") == some (.preedit "🌍ab" 3) &&
  -- Half a character is left out.
  Win.Ime.event .commit 0 (Clipboard.push (of "a") 0xD83C) == some (.commit "a") &&
  Win.Ime.following 0 == 1 && Win.Ime.following 0xffffffff == 1

private structure Model where
  name : String := ""
  pin : String := ""
  notes : String := ""
  deriving BEq, Repr

private inductive Msg where
  | name (s : String)
  | pin (s : String)
  | notes (s : String)
  | quit

/-- What the shim does next: a record, or one that needs the number it was told last. -/
private inductive Input where
  | raw (b : ByteArray)
  | text (f : UInt32 → ByteArray)

private structure Shim where
  now : Nat := epoch
  input : List Input
  asks : List Win.Ime.Ask := []

private def ops : Ops (StateM Shim) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | i :: rest =>
      set { s with input := rest }
      return some (match i with
        | .raw b => b
        | .text f => f ((s.asks.getLast?.map (·.serial)).getD 0))
    | [] => set { s with now := s.now + min ns.toNat 1000000000 }; return none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  copy _ _ := pure false
  paste _ := pure none
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime a := modify fun s => { s with asks := s.asks ++ [a] }
  publish _ _ := pure ()
  request := pure none
  jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none
            cancel := fun _ => pure () }

/-- The model at the end, what the shim was told, and how many texts were refused. -/
private def run (face : Face lim) (input : List Input) : Option (Model × List Win.Ime.Ask × Nat) := Id.run do
  let fonts : LayoutFonts lim := .single face
  let notes := fun (m : Model) => do
    let e ← EditorLayout.make ⟨face, #[]⟩ (← TextBuffer.ofString lim m.notes) ⟨200, 60⟩
    return TextEditor.editable "Notes" e Msg.notes
  let p : Program Model Msg Nat Nat := {
    init := ({}, [.after 2000000000 .quit])
    scene := fun m => Window "Client" (VStack do
      TextField "Name" ⟨m.name, Msg.name⟩
      SecureField "Pin" ⟨m.pin, Msg.pin⟩
      (notes m).toOption.getD (Text "no editor"))
    update := fun
      | .name s, m => ({ m with name := s }, [])
      | .pin s, m => ({ m with pin := s }, [])
      | .notes s, m => ({ m with notes := s }, [])
      | .quit, m => (m, [.quit]) }
  let cfg : Config Msg lim := { backend := { fonts, controlMotion := false }, size := ⟨240, 200⟩ }
  let .ok first := (start p cfg : Result (State Model Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim : Shim := { input := .raw (Event.record 1 (x := 240) (y := 200) (dpi := 96)) :: input }
  for _ in [:2000] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return ((s.backend?).map (·.runtime.model)).map (·, shim.asks, stats.refused)
    | .ok (.inr t) => s := t
  return none

private def tab : List Input :=
  [.raw (Event.record 14 15 (virtual := 9)), .raw (Event.record 15 15 (virtual := 9))]
private def say (s : String) (unfinished : Bool := false) (cursor : Nat := 0) : Input :=
  .text fun n => typed (if n = 0 then 99 else n) s unfinished cursor

private def runs (face : Face lim) : Bool :=
  let focus := [Input.raw (Event.record 2)] ++ tab
  let one := run face (focus ++ [say "ni" true 2, say "日本", say "", say "語"])
  let three := run face (focus ++ [say "a"] ++ tab ++ [say "secret"] ++ tab ++ [say "x\ry"])
  -- The number of the first field is 1, and it is used again after the focus has moved on.
  let late := run face (focus ++ [say "a", say "b" true 1, say "" true] ++ tab ++ tab ++ [.raw (typed 1 "stale"), say "n"])
  match one, three, late with
  | some (m, asks, 0), some (all, told, 0), some (moved, _, 0) =>
    m == { name := "日本語" } && (asks.map (·.serial)).eraseDups == [1, 0] &&
    -- The caret moves to the right with the text.
    (match asks.head?, asks.dropLast.getLast? with
      | some a, some b => a.caret.x0 < b.caret.x0 && a.caret.y0 == b.caret.y0 && a.caret.y0 < a.caret.y1
      | _, _ => false) &&
    all == { name := "a", notes := "x\ny" } &&
    -- In the field for secrets the input method is off, and also when the program ends.
    (told.map (·.serial)).foldl (fun l n => if l.getLast? == some n then l else l ++ [n]) [] == [1, 0, 2, 0] &&
    moved == { name := "a", notes := "n" }
  | _, _, _ => false

private def pieces (face : Face lim) : Bool :=
  let focus := [Input.raw (Event.record 2)] ++ tab
  let long := String.ofList (List.replicate 100 'é')
  let part (start n : Nat) (more : Bool) : Input := .raw (Event.record 19 1 (rep := if more then 1 else 0)
    (y := .ofNat start) (text := ((units long).drop start).take n))
  (run face (focus ++ [part 0 40 true, part 40 40 true, part 80 20 false])).map (·.1.name) == some long &&
  -- Pieces for an editor that has lost the focus are gone, and the next text starts afresh.
  (run face (focus ++ [part 0 40 true] ++ tab ++ tab ++ [part 40 40 true, say "n"])).map (·.1) ==
    some { notes := "n" } &&
  -- A lost piece and a wrong record end the run.
  (run face (focus ++ [part 0 40 true, part 80 20 false])).isNone &&
  (run face (focus ++ [.raw (Event.record 19 1 (lines := 9))])).isNone

def suite : Suite where
  name := "win.ime"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let a ← expect "records" records
    let b ← expect "what a text becomes" events
    let c ← expect "the editor with the focus, and never a secret one" (runs face)
    let d ← expect "texts in pieces" (pieces face)
    return a + b + c + d

end Tests.Win.Ime

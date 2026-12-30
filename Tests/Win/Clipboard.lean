import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import Tests.Win.Event
import Tests.Win.FieldLive

/-! # Copy and paste of the Win32 loop (Plan.md §4.6 H-10, §4.10 B-7, §4.11 C-1, C-5; docs/windows.md)

The stand-in has a clipboard in memory. The last part copies, cuts and pastes in the fields of
`Tests/Win/FieldLive.lean`: the keys of the live test, and every way in which a read can end. The real one is tested by `Tests/Backend/WinClipboard.c` and
`scripts/win-clipboard.py`, in a window station of its own.
-/

namespace Tests.Win.Clipboard
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop

private def lim := { Limits.default with clipboard := 64 }
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000
@[noinline] private def patience : Nat := 20 * lim.activationWindow
@[noinline] private def tooSlow : Nat := lim.activationWindow + 1

/-- Bytes of units, written without the code under test. -/
private def raw (us : List Nat) : ByteArray :=
  ⟨(us.flatMap fun u => [(u % 256).toUInt8, (u / 256).toUInt8]).toArray⟩

private def texts : Bool :=
  Clipboard.bytes "a\nb" == raw [0x61, 13, 10, 0x62] &&
  Clipboard.bytes "a\r\nb\n\n" == raw [0x61, 13, 10, 0x62, 13, 10, 13, 10] &&
  Clipboard.bytes "🌍é" == raw [0xD83C, 0xDF0D, 0xE9] && Clipboard.bytes "" == .empty &&
  Clipboard.text (raw [0x61, 13, 10, 0x62, 13, 0x63, 13, 13, 10, 10, 13]) == "a\nb\rc\r\n\n\r" &&
  -- Halves alone, in the wrong order and at the end, and an odd last byte.
  Clipboard.text (raw [0xD83C, 0x61, 0xDF0D, 0xD83C, 0xDF0D, 0xD83C]) == "a🌍" &&
  Clipboard.text ((raw [0x61]).push 0x62) == "a" &&
  (Clipboard.paste lim (raw (List.replicate 128 0x61))).isOk == false &&
  (Clipboard.paste lim (raw (List.replicate 64 0x61))).isOk &&
  (Clipboard.paste lim (raw ((List.replicate 64 [13, 10]).flatten))).isOk &&
  (Clipboard.paste lim (raw (List.replicate 22 0x20AC))).isOk == false

private inductive Msg where
  | press (act : UserActivation)
  | got (text : String)

/-- What the loop asked for, with the clipboard that answers it. -/
private structure Shim where
  now : Nat := epoch
  held : Option ByteArray := none
  input : List ByteArray := []
  log : List String := []
  /-- How long showing a frame takes. -/
  slow : Nat := 0
  busy : Bool := false

private def ops : Ops (StateM Shim) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | b :: rest => set { s with input := rest }; return some b
    | [] => set { s with now := s.now + min ns.toNat 1000000000 }; return none
  present _ _ _ _ := modify fun s => { s with now := s.now + s.slow }
  readback _ _ := pure .empty
  copy units deadline := do
    let s ← get
    let fine := !s.busy && s.now ≤ deadline.toNat
    set { s with log := s.log ++ ["copy"], held := if fine then some units else s.held }
    return fine
  paste most := do
    let s ← get
    set { s with log := s.log ++ [s!"paste {most}"] }
    return s.held.map (·.extract 0 (most + 2))
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  jobs := {
    effect := fun n => do
      modify fun s => { s with log := s.log ++ [s!"effect {n}"] }
      return none
    launch := fun _ => pure 0, check := fun _ => pure none, cancel := fun _ => pure () }

/-- The key runs these commands. The second paste ends the program. -/
private def program (commands : UserActivation → List (Cmd Msg Nat)) (pastes : Nat) :
    Program (List String) Msg Nat Nat where
  init := ([], [.after 100000000 (.got "timer")])
  scene m := Window "Client" (Text (toString m.length))
  subscriptions _ := [.activated fun _ act => .press act]
  update
    | .press act, m => (m, commands act)
    | .got "timer", m => (m, [.quit])
    | .got t, m => (m ++ [t], if m.length + 1 == pastes then [.app m.length] else [])

private def run (cfg : Config Msg lim) (p : Program (List String) Msg Nat Nat) (shim : Shim) :
    Option (Stats × Shim × List String) := Id.run do
  let .ok first := (start p cfg : Result (State (List String) Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim := { shim with
    input := [Event.record 1 (x := 32) (y := 32) (dpi := 96),
      Event.record 14 0x1E (virtual := 0x41) (text := [0x61])] }
  for _ in [:300] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return some (stats, shim, ((s.backend?).map (·.runtime.model)).getD [])
    | .ok (.inr t) => s := t
  return none

private def most : String := s!"paste {LeanGtk.Win.Clipboard.most lim}"

/-- Order of commands, exact text, and the message of every paste. -/
private def roundTrip (cfg : Config Msg lim) : Bool :=
  let p := program (fun act => [.clipboardWrite act "é\n🌍", .clipboardRead .got, .app 7,
    .clipboardWrite act "two", .clipboardRead .got]) 2
  match run cfg p {} with
  | some (stats, shim, pasted) => stats.refused == 0 && stats.code == 0 &&
      shim.log == ["copy", most, "effect 7", "copy", most, "effect 1"] &&
      shim.held == some (raw [0x74, 0x77, 0x6F]) && pasted == ["é\n🌍", "two"]
  | none => false

/-- Nothing that goes wrong ends the run, changes the clipboard or reaches the program. -/
private def refused (cfg : Config Msg lim) : Bool :=
  let old := raw [0x6F]
  let one (commands : UserActivation → List (Cmd Msg Nat)) (shim : Shim) (log : List String) :=
    match run cfg (program commands 9) { shim with held := some (shim.held.getD old) } with
    | some (stats, after, pasted) => stats.refused == 1 && stats.refusal.isSome && stats.code == 0 &&
        after.log == log && after.held == some (shim.held.getD old) && pasted == []
    | none => false
  one (fun act => [.clipboardWrite act "x"]) { busy := true } ["copy"] &&
  one (fun act => [.clipboardWrite act "a\x00b"]) {} [] &&
  one (fun act => [.clipboardWrite act (String.ofList (List.replicate 65 'a'))]) {} [] &&
  one (fun _ => [.clipboardRead .got]) { held := some (raw (List.replicate 300 0x61)) } [most]

/-- The program is told how long a text was that it could not read. The field of `ends` is not. -/
private def told (cfg : Config Msg lim) : Bool :=
  let one (unit bytes : Nat) := match run cfg (program (fun _ => [.clipboardRead .got]) 9)
      { held := some (raw (List.replicate 65 unit)) } with
    | some (stats, _, _) => stats.refusal == some (.limitExceeded .clipboard bytes 64)
    | none => false
  one 0x61 65 && one 0xE9 130

/-- A clipboard without text gives no message. -/
private def nothing (cfg : Config Msg lim) : Bool :=
  match run cfg (program (fun _ => [.clipboardRead .got]) 9) {} with
  | some (stats, shim, pasted) => stats.refused == 0 && shim.log == [most] && pasted == []
  | none => false

/-- The key was pressed, and then a frame took longer than a user input counts. The runtime had
accepted the command. The copy is not even tried. -/
private def late (cfg : Config Msg lim) : Bool :=
  let p := { program (fun act => [.clipboardWrite act "x"]) 9 with
    -- The slow frames must not make the timer end the program first.
    init := ([], [.after patience (.got "timer")])
    update := fun
      | .press act, m => (m ++ ["pressed"], [.clipboardWrite act "x"])
      | .got _, m => (m, [.quit]) }
  match run cfg p { slow := tooSlow }, run cfg p {} with
  | some (stats, shim, _), some (_, fast, _) =>
    stats.refused == 1 && shim.log == [] && fast.log == ["copy"]
  | _, _ => false

/-! ## Text fields -/

private abbrev F := State FieldLive.Model FieldLive.Msg Empty Unit Nat lim

/-- The next action that has to do with the clipboard, or the wait or the end. Everything else gets the
answer that a window without faults gives. The state that planned it comes with it. -/
private def settled (state : F) (time : Instant) :
    Option (Action FieldLive.Msg Empty Unit Nat (Result F) × F) := do
  let mut s := state
  for _ in [:60] do
    match ← (s.plan time).toOption with
    | .openWindow _ _ _ next | .configure _ next | .ime _ next | .publish _ next | .advance next =>
      s ← next.toOption
    | .present _ resume => s ← (resume time).toOption
    | .pointer _ resume => s ← (resume true).toOption
    | act => return (act, s)
  none

/-- A window and its clipboard. `reads` counts how often it was read, `writes` how often written. -/
private structure Desk where
  state : F
  board : Option ByteArray := none
  reads : Nat := 0
  writes : Nat := 0

/-- Go on to the next wait. -/
private def Desk.rest (d : Desk) (time : Instant := epoch) : Option Desk := do
  let mut d := d
  for _ in [:8] do
    match ← settled d.state time with
    | (.poll .., state) => return { d with state }
    | (.paste most resume, _) =>
      guard (most == LeanGtk.Win.Clipboard.most lim)
      d := { d with state := ← (resume d.board).toOption, reads := d.reads + 1 }
    | (.copy units _ resume, _) =>
      d := { d with state := ← (resume true).toOption, board := some units, writes := d.writes + 1 }
    | _ => none
  none

/-- One record, up to the wait after it. -/
private def Desk.take (d : Desk) (record : ByteArray) (time : Instant := epoch) : Option Desk := do
  let (.poll _ resume, _) ← settled d.state time | none
  Desk.rest { d with state := ← (resume (some record) time).toOption } time

private def LEFTSHIFT : UInt32 := 1
private def CONTROL : UInt32 := 4
private def RIGHTCONTROL : UInt32 := 8
private def LEFTALT : UInt32 := 16
private def ALTGR : UInt32 := 4 ||| 32

/-- The record of a key that goes down. With Control, Windows gives a control character as its text. -/
private def down (virtual : UInt32) (flags : UInt32 := 0) (text : List UInt16 := []) (again : UInt32 := 0) :
    ByteArray := Event.record 14 0x2E flags again (virtual := virtual) (text := text)

private def COPY := down 0x43 CONTROL [3]
private def PASTE := down 0x56 CONTROL [0x16]
private def CUT := down 0x58 CONTROL [0x18]
private def UNDO := down 0x5A CONTROL [0x1A]
private def LEFT := down 0x25 LEFTSHIFT
private def END := down 0x23

/-- An open window with the keyboard in its first field. -/
private def desk (fonts : LayoutFonts lim) (stopAfter : Option Duration := none) : Option Desk := do
  let state : F ← (start FieldLive.program
    { backend := { fonts, controlMotion := false }, size := ⟨200, 80⟩, stopAfter }).toOption
  let d ← Desk.take { state } (Event.record 1 (x := 200) (y := 80) (dpi := 96))
  d.take (down 0x09 0 [9])

/-- The title is the one for these values, and this many commands were refused. -/
private def Desk.shows (d : Desk) (keys : Nat) (line secret : String) (refused : Nat := 0) : Bool :=
  d.state.settings.title == FieldLive.title { keys, line, secret } && d.state.stats.refused == refused &&
    d.state.texts.isEmpty && d.state.tickets.isEmpty && d.state.answers.isEmpty

private def text (s : String) : Option ByteArray := some (raw ((Utf16.encode s.toList).map (·.toNat)))

/-- The steps of `scripts/win-clipboard.py --fields`, in the same order. -/
private def session (fonts : LayoutFonts lim) : Option Unit := do
  let d ← desk fonts
  let d ← { d with board := text "one twö" }.take PASTE
  guard (d.shows 2 "one twö" "")
  let d ← (← (← (← d.take LEFT).take LEFT).take LEFT).take COPY
  guard (d.shows 6 "one twö" "" && d.board == text "twö" && d.writes == 1)
  let d ← { d with board := text "before the cut" }.take CUT
  guard (d.shows 7 "one " "" && d.board == text "twö" && d.writes == 2)
  let d ← d.take PASTE
  guard (d.shows 8 "one twö" "")
  let d ← d.take UNDO
  guard (d.shows 9 "one " "")
  -- AltGr is Control and Alt for Windows. It pastes nothing, and it does not even read.
  let nothing := fun (d : Desk) (record : ByteArray) => do (← d.take record).take END
  let d ← nothing d (down 0x56 ALTGR)
  guard (d.shows 11 "one " "" && d.reads == 2)
  -- Copy without a selection. The clipboard is empty, has no text, or is held by another program.
  let mut d ← nothing d COPY
  guard (d.shows 13 "one " "" && d.writes == 2)
  for i in [:3] do
    d ← nothing { d with board := none } PASTE
    guard (d.shows (15 + 2 * i) "one " "" && d.reads == 3 + i)
  -- Line ends of Windows and half a character.
  d ← { d with board := some (raw [0x78, 13, 10, 0x79, 0xD800, 0x7A]) }.take PASTE
  guard (d.shows 20 "one x yz" "")
  d ← { (← d.take (down 0x09 0 [9])) with board := text "secret" }.take PASTE
  guard (d.shows 22 "one x yz" "secret")
  d ← (← (← d.take LEFT).take LEFT).take LEFT
  d ← (← { d with board := text "other" }.take COPY).take CUT
  guard (d.shows 27 "one x yz" "secret" && d.writes == 2 && d.board == text "other")
  d ← d.take PASTE
  guard (d.shows 28 "one x yz" "secother")
  let (.poll _ resume, _) ← settled d.state epoch | none
  let (.done stats, _) ← settled (← (resume (some (down 0x1B 0 [27])) epoch).toOption) epoch | none
  guard (stats.code == 0 && stats.refused == 0)

/-- Every way in which a read can end. After it nothing is pending, and the next paste works. -/
private def ends (fonts : LayoutFonts lim) : Option Unit := do
  let start ← desk fonts
  let long := List.replicate (LeanGtk.Win.Clipboard.most lim / 2 + 1) 0x61
  for (board, line, refused) in ([
      -- No text, no format for text and a clipboard that another program holds are one answer of the shim.
      (none, "", 0), (some .empty, "", 0), (some (raw [0xD800]), "", 0), (some (raw [0x61, 0xDC00, 0x62]), "ab", 0),
      (some (raw (long.take 64)), String.ofList (List.replicate 64 'a'), 0),
      (some (raw (long.take 65)), "", 1), (some (raw (List.replicate 65 0xE9)), "", 1), (some (raw long), "", 1),
      -- 22 characters of three bytes: few units, but too many bytes.
      (some (raw (List.replicate 22 0x20AC)), "", 1)] : List (Option ByteArray × String × Nat)) do
    let d ← { start with board }.take PASTE
    guard (d.reads == 1 && d.shows 2 line "" refused)
    -- The same reason for every text, so it does not tell the size.
    guard (d.state.stats.refusal == if refused == 0 then none else some LeanGtk.Clipboard.noText)
    let d ← { d with board := text "!" }.take PASTE
    guard (d.reads == 2 && d.shows 3 (line ++ "!") "" refused)

/-- The window ends before the read, or between the read and the field. The run ends as always. -/
private def closing (fonts : LayoutFonts lim) : Option Unit := do
  let d ← desk fonts (some 100)
  let (.poll _ resume, _) ← settled d.state epoch | none
  let asked ← (resume (some PASTE) epoch).toOption
  let (.paste _ answer, waits) ← settled asked epoch | none
  guard (waits.tickets.length == 1 && waits.pasting?.isSome && waits.texts.isEmpty)
  let s ← (answer (text "late")).toOption
  guard (s.tickets.isEmpty && s.texts.map (·.2) == ["late"] && s.answers.isEmpty)
  let (.done stats, last) ← settled s (epoch + 100) | none
  guard (stats.code == 0 && stats.refused == 0 && (last.backend?.map (·.runtime.model.line)) == some "")
  -- The time of the window is over when the key comes. Nothing is read.
  let (.poll _ resume, _) ← settled d.state epoch | none
  let (.done stats, _) ← settled (← (resume (some PASTE) (epoch + 100)).toOption) (epoch + 100) | none
  guard (stats.code == 0 && stats.refused == 0)

/-- Which keys are clipboard keys. None of them types its control character. -/
private def chords (fonts : LayoutFonts lim) : Option Unit := do
  let start ← desk fonts
  let start := { start with board := text "p" }
  let after := fun (record : ByteArray) (reads : Nat) (line : String) => do
    let d ← start.take record
    guard (d.reads == reads && d.shows 2 line "")
  after PASTE 1 "p"
  after (down 0x56 RIGHTCONTROL [0x16]) 1 "p"
  -- Caps Lock and Num Lock are on.
  after (down 0x56 (CONTROL ||| 0x300) [0x16]) 1 "p"
  -- A layout whose key types another letter: the virtual-key code counts.
  after (down 0x56 CONTROL) 1 "p"
  after (down 0x56 (CONTROL ||| LEFTSHIFT) [0x16]) 0 ""
  after (down 0x56 (CONTROL ||| LEFTALT)) 0 ""
  for virtual in [(0x43 : UInt32), 0x56, 0x58] do
    after (down virtual ALTGR) 0 ""
    after (down virtual ALTGR [0x107]) 0 "ć"
    after (down virtual (ALTGR ||| LEFTSHIFT) [0x106]) 0 "Ć"
  after (down 0x56 0 [0x76]) 0 "v"
  -- A key that is held pastes again. It cuts nothing.
  let d ← (← start.take PASTE).take (down 0x56 CONTROL [0x16] 1)
  guard (d.reads == 2 && d.shows 3 "pp" "")
  let d ← (← d.take LEFT).take (down 0x58 CONTROL [0x18] 1)
  guard (d.writes == 0 && d.state.stats.refused == 0 && (d.state.backend?.map (·.runtime.model.line)) == some "pp")

/-! ### The key behind a field paste (Plan.md §4.11 C-1; `Spec.win_paste_key`) -/

/-- One press of the paste key is one read, and nothing else reads. Each record has the number of reads after it. -/
private def pasteKeys (fonts : LayoutFonts lim) : Option Unit := do
  let start ← desk fonts
  let play := fun (d : Desk) (script : List (ByteArray × Nat)) => do
    let mut d := { d with board := text "p" }
    for (record, reads) in script do
      d ← d.take record
      guard (d.reads == reads)
    return d
  let move := fun (x : Int32) => Event.record 8 (x := x) (y := 9)
  let d ← play start [(move 9, 0), (down 0x56 0 [0x76], 0), (PASTE, 1), (move 10, 1), (COPY, 1), (END, 1),
    (PASTE, 2), (move 11, 2)]
  guard (d.state.backend?.map (·.runtime.model.line) == some "vpp")
  -- The same keys without a field that has the keyboard.
  let state : F ← (LeanGtk.Win.Loop.start FieldLive.program
    { backend := { fonts, controlMotion := false }, size := ⟨200, 80⟩ }).toOption
  let d ← play (← Desk.take { state } (Event.record 1 (x := 200) (y := 80) (dpi := 96))) [(PASTE, 0), (move 9, 0)]
  guard (d.state.backend?.map (·.runtime.model.line) == some "")

def suite : Suite where
  name := "win.clipboard"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let cfg : Config Msg lim :=
      { backend := { fonts := .single face, controlMotion := false }, size := ⟨32, 32⟩ }
    let a ← expect "line ends, halves of characters, bounds" texts
    let b ← expect "copy and paste in the order of the commands" (roundTrip cfg)
    let c ← expect "refusals are counted and harmless" (refused cfg && told cfg)
    let d ← expect "no text, no message" (nothing cfg)
    let e ← expect "a copy long after the key" (late cfg)
    let some wide := (Face.parse lim (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")).toOption
      | return ← expect "font of the fields" false
    let f ← expect "copy, cut and paste in two fields, as in the live test" (session (.single wide)).isSome
    let g ← expect "every end of a read for a text field" (ends (.single wide)).isSome
    let h ← expect "a window that ends while a paste waits" (closing (.single wide)).isSome
    let i ← expect "AltGr is no Control, and no control character is typed" (chords (.single wide)).isSome
    let j ← expect "one read for one press of the paste key" (pasteKeys (.single wide)).isSome
    return a + b + c + d + e + f + g + h + i + j

end Tests.Win.Clipboard

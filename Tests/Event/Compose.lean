import LeanGtk.Event.Compose
import LeanGtk.Backend.X11.Keymap
import Tests.Kit.Suite

/-! # Local text composition against real logical key translation (Plan.md §4.6 H-10) -/

namespace Tests.Event.Compose

open LeanGtk LeanGtk.Compose

private def key (symbol : UInt32) (down : Bool := true) : KeyEvent :=
  {physical := 41,logical := X11.Keysym.logical symbol,down}

private def sequenceEvents (symbols : List UInt32) : List RawEvent :=
  symbols.flatMap fun n => [.key (key n),.key (key n false)]

private def run (events : List RawEvent) (editor : TextInput .default) :
    Result (State × TextInput .default × List RawEvent) := do
  let mut s := State.idle
  let mut ed := editor
  let mut out := []
  for e in events do
    let batch := s.feed X11.Keymap.text? e
    ed ← batch.apply ed
    s := batch.state
    out := batch.events.reverse ++ out
  return (s,ed,out.reverse)

private def casesTable : List (List UInt32 × String) :=
  [([0xfe51,101],"é"),([0xfe51,74],"J\u0301"),([0xfe57,117],"ü"),
   ([0xfe51,32],"'"),([0xfe51,0xfe51],"´"),([0xfe57,32],"\""),
   ([0xff20,111,101],"œ"),([0xff20,115,115],"ß"),([0xff20,60,51],"♥"),
   ([0xff20,45,62],"→"),([0xff20,47,47],"\\")]

private def table : Bool := Id.run do
  let .ok buffer := TextBuffer.ofString .default "aXb" | return false
  let start := TextInput.start (buffer.select 2 1)
  for (sequence,value) in casesTable do
    let events := sequenceEvents sequence
    let .ok (state,ed,out) := run events start | return false
    let keys := out.filter fun e => e matches .key _
    let commits := out.filter fun e => e matches .text (.commit _)
    if state != .idle || ed.composition.isSome || ed.buffer.text != "a" ++ value ++ "b" ||
        ed.history.length != 1 || ed.history.undo.current.text != buffer.text || keys != events ||
        commits != [.text (.commit value)] then return false
  return true

private def cancel : Bool := Id.run do
  let start := TextInput.start (TextBuffer.empty .default)
  let dead := RawEvent.key (key 0xfe51)
  for stop in [RawEvent.key (key 0xff1b), .key (key 0xff08), .key (key 113),
      .pointer {action := .down 1,position := ⟨0,0⟩}, .text .cancel,
      .window (.focus false), .window .unmapped, .window .closed, .window .disconnected] do
    let .ok (state,ed,_) := run [dead,stop] start | return false
    if state != .idle || ed.composition.isSome || ed.history.length != 0 then return false
  let .ok (s,pending,_) := run [dead,.key (key 0xfe51 false)] start | return false
  let .ok reset := s.reset.apply pending | return false
  let .ok (_,external,out) := run [dead,.text (.commit "外")] start | return false
  return pending.composition.isSome && reset.composition.isNone && reset.history.length == 0 &&
    s.reset.state.reset.events.isEmpty && external.buffer.text == "外" &&
    out.getLast? == some (.text (.commit "外"))

private def modifiers : Bool := Id.run do
  let start := TextInput.start (TextBuffer.empty .default)
  let dead := key 0xfe51
  let shift := key 0xffe1
  let repeated := {dead with «repeat» := true}
  let shortcut := {key 97 with modifiers.control := true}
  let .ok (_,ed,_) := run [.key dead,.key repeated,.key shift,.key (key 69)] start | return false
  let .ok (_,plain,_) := run [.key (key 97),.key {key 97 with «repeat» := true}] start | return false
  let .ok (state,_,_) := run [.key dead] start | return false
  let batch := state.feed X11.Keymap.text? (.key shortcut)
  let .ok (_,same,_) := run (sequenceEvents [0xfe51,101,0xfe51,101]) start | return false
  return ed.buffer.text == "É" && ed.history.length == 1 && plain.buffer.text == "aa" &&
    batch.events == [.text .cancel,.key shortcut] && batch.state == .idle &&
    same.buffer.text == "éé" && same.history.length == 2

private def limits : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 1}
  let input := TextInput.start (TextBuffer.empty lim)
  let pending := State.idle.feed X11.Keymap.text? (.key (key 0xfe51))
  let .ok mid := pending.apply input | return false
  let last := pending.state.feed X11.Keymap.text? (.key (key 101))
  let .error (.limitExceeded .paragraphBytes 2 1) := last.apply mid | return false
  return last.state == .idle && last.events == [.key (key 101),.text (.commit "é")]

/-- Verify single undo edits, unpaired physical-key preservation and reset behavior. -/
def suite : Suite where
  name := "event.compose"
  run := do
    let a ← expect "dead keys, Multi_key and multi-scalar commits" table
    let b ← expect "cancellation, overlay and external IME ownership" cancel
    let c ← expect "modifiers, shortcuts and repeat keys" modifiers
    let d ← expect "editor byte budget" limits
    return a+b+c+d

end Tests.Event.Compose

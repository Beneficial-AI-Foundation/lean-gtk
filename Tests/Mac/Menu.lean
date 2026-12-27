import LeanGtk.Backend.Mac.Menu
import Tests.Kit.Suite

/-! # Native menu publication and callback validation (Plan.md §3.4, §4.6 H-7, §4.10 B-9) -/

namespace Tests.Mac.Menu
open LeanGtk LeanGtk.Mac.Menu

private abbrev Command := MenuCommands.Command Bool Nat
private def file : Command :=
  {group := "f",key := "o",title := "Ö",message := 11,enabled := id}
private def quit : Command :=
  {group := "f",key := "q",title := "Quit",message := 12,enabled := fun _ => false
   shortcut := some {key := .character 'q',«meta» := true}}
private def edit : Command :=
  {group := "edit",key := "o",title := "  ",message := 13}
private def initial := Snapshot.empty Nat .default

private def grouping : Bool := Id.run do
  let table := MenuCommands.build true [file,edit,quit]
  let .ok (s,_) := initial.publish table (fun k => if k == "f" then "File" else "") | return false
  let [first,second] := s.groups.toList | return false
  let [a,b] := first.items.toList | return false
  let [c] := second.items.toList | return false
  return first.key == "f" && first.title == "File" && second.title == "Menu" &&
    a.tag == 1 && b.tag == 3 && c.tag == 2 && c.title == "Menu item" &&
    a.key == c.key && a.enabled && !b.enabled && b.hint == "Meta+Q" &&
    s.lookup s.revision a.tag == some 11 && s.lookup s.revision b.tag == none &&
    s.lookup s.revision c.tag == some 13

private def stale : Bool := Id.run do
  let table := MenuCommands.build true [file]
  let .ok (s,_) := initial.publish table | return false
  let .ok (t,_) := s.publish table | return false
  let .ok (off,_) := t.publish (MenuCommands.build false [file]) | return false
  let .ok (gone,bytes) := off.publish (MenuCommands.build true []) | return false
  let .ok (new,_) := gone.publish (MenuCommands.build true [{file with message := 99}]) | return false
  return initial.lookup 0 1 == none && s.lookup 1 1 == some 11 &&
    t.lookup 1 1 == none && t.lookup 2 1 == some 11 &&
    off.lookup 2 1 == none && off.lookup 3 1 == none &&
    bytes.size == 16 && gone.groups.isEmpty && gone.lookup 4 1 == none &&
    new.lookup 1 1 == none && new.lookup 4 1 == none && new.lookup 5 1 == some 99 &&
    new.lookup 5 0 == none && new.lookup 5 2 == none && new.lookup 5 0xffffffff == none

-- The row with `activated` gets a token for the mouse and for a key, once each, and nothing else does.
private def activating : Bool := Id.run do
  let ask : Command := {file with activated := some fun t => 100+t.serial}
  let table := MenuCommands.build true [ask,edit,{quit with activated := some fun t => 200+t.serial}]
  let .ok (s,_) := initial.publish table | return false
  let start := (Activation.State.initial.tick .default 7).reserve 4
  let choose := fun revision tag cause => s.choose start revision tag cause
  for cause in [Activation.Cause.mouse,.key] do
    let some (next,104) := choose 1 1 cause | return false
    let (_,some token) := start.choose cause | return false
    let window := Limits.default.activationWindow
    unless next.issued == 5 && next.accepts .default token && !start.accepts .default token &&
        next.deadline? .default token == some (7+window) &&
        (next.tick .default (7+window)).accepts .default token &&
        !(next.tick .default (8+window)).accepts .default token do return false
    -- A command without `activated`, an old and a coming revision, a disabled row, no row.
    let some (plain,13) := choose 1 2 cause | return false
    unless plain.issued == 4 && (choose 0 1 cause).isNone && (choose 2 1 cause).isNone &&
        (choose 1 3 cause).isNone && (choose 1 4 cause).isNone && (choose 1 0 cause).isNone do return false
  let some (same,11) := choose 1 1 .other | return false
  -- The shortcut still sends the message.
  let keyed := MenuCommands.build true [{ask with shortcut := some {key := .character 'o',«meta» := true}}]
  return same.issued == 4 && keyed.shortcuts.bindings.map (·.message) == [11]

-- Independent byte vector. Header, one localized group and two items.
-- Lengths of 文 and Ö must be UTF-8 byte counts, including at unaligned offsets.
private def wire : Bool := Id.run do
  let table := MenuCommands.build true [file,quit]
  let .ok (_,bytes) := initial.publish table (fun _ => "文") | return false
  let expected : ByteArray := ⟨#[
    76,71,77,49, 1,0,0,0,0,0,0,0, 1,0,0,0,
    2,0,0,0, 1,0,0,0,102, 3,0,0,0,230,150,135,
    1,0,0,0, 1,0,0,0, 1,0,0,0,111, 2,0,0,0,195,150, 0,0,0,0,
    2,0,0,0, 0,0,0,0, 1,0,0,0,113, 4,0,0,0,81,117,105,116,
    6,0,0,0,77,101,116,97,43,81]⟩
  return bytes == expected

private def accepts (lim : Limits) (cmds : List Command) (title : String → String := id) : Bool :=
  ((Snapshot.empty Nat lim).publish (MenuCommands.build true cmds) title).isOk

private def malformed : Bool :=
  !accepts .default [file,{file with message := 22}] &&
  !accepts .default [{file with key := ""}] &&
  !accepts .default [{file with group := ""}] &&
  !accepts .default [{file with key := "a\x00b"}] &&
  !accepts .default [{file with group := "a\x00b"}] &&
  !accepts .default [{file with title := "a\x00b"}] &&
  !accepts .default [file] (fun _ => "\x00") &&
  !accepts .default [{file with shortcut := some {key := .character '\x00'}}]

private def bounds : Bool :=
  accepts {Limits.default with displayReply := 86} [file,quit] (fun _ => "文") &&
  !accepts {Limits.default with displayReply := 85} [file,quit] (fun _ => "文") &&
  !accepts {Limits.default with displayReply := 15} [] &&
  !accepts {Limits.default with paragraphBytes := 1} [file] &&
  !accepts {Limits.default with paragraphBytes := 5} [quit] &&
  !accepts {Limits.default with children := 1} [file,quit] &&
  !accepts {Limits.default with children := 1} [file,edit] &&
  !accepts {Limits.default with nodes := 3} [file,edit]

/-- Portable tests of the native-facing data and Lean-only message lookup. -/
def suite : Suite where
  name := "mac.menu"
  run := do
    let a ← expect "localized groups, declaration tags, disabled rows and shortcuts" grouping
    let b ← expect "stale, cleared, reused and unknown menu actions" stale
    let c ← expect "LGM1 native wire vector" wire
    let d ← expect "duplicate and empty keys, NUL in any native text" malformed
    let e ← expect "exact and exceeded menu resource limits" bounds
    let f ← expect "a token for a mouse or key choice of an enabled row that asks for it" activating
    return a+b+c+d+e+f

end Tests.Mac.Menu

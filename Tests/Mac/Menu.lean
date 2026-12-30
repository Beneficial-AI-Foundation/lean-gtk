import LeanGtk.Backend.Mac.Menu
import LeanGtk.Backend.Mac.History
import LeanGtk.View.Primitives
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

-- One frame after another: each list of commands is one frame, published by `update`.
private def frames (all : List (List Command)) (from' : Snapshot Nat .default := initial) :
    Option (Snapshot Nat .default) :=
  all.foldl (fun s cmds => s.bind fun s =>
    match s.update (MenuCommands.build true cmds) with
    | .ok (next,_) => some next
    | .error _ => none) (some from')

private def sent (s : Snapshot Nat .default) (revision : UInt64) (tag : UInt32) : Option Nat :=
  (s.late .initial revision tag .mouse).map Prod.snd

private def view : Command := {group := "v",key := "out",title := "Zoom out",message := 21}
private def undo : Command := {group := "f",key := "u",title := "Undo",message := 14}

-- The same rows keep the revision, send nothing and take the new messages.
private def unchanged : Bool := Id.run do
  let cmds : List Command := [file,quit,view]
  let .ok (s,some packet) := initial.update (MenuCommands.build true cmds) | return false
  let .ok (_,first) := initial.publish (MenuCommands.build true cmds) | return false
  let .ok (t,none) := s.update (MenuCommands.build true cmds) | return false
  let .ok (u,none) := t.update (MenuCommands.build true [{file with message := 77},quit,view]) | return false
  -- The first publication has a packet, also for an empty table, and only the first.
  let .ok (none',some empty) := initial.update (MenuCommands.build true []) | return false
  let .ok (still,none) := none'.update (MenuCommands.build true []) | return false
  return packet == first && s.revision == 1 && t.revision == 1 && u.revision == 1 &&
    t.groups == s.groups && t.shown 1 == some s.groups && (t.shown 0).isNone && (t.shown 2).isNone &&
    sent t 1 1 == some 11 && sent u 1 1 == some 77 && u.lookup 1 1 == some 77 &&
    (u.choose .initial 1 1 .mouse).map Prod.snd == some 77 && sent u 1 2 == none && sent u 1 3 == some 21 &&
    empty.size == 16 && none'.revision == 1 && still.revision == 1

-- Every change that the shim would show gives the next revision and the packet of `publish`.
private def changed : Bool := Id.run do
  let some s := frames [[file,undo,view]] | return false
  let heading := fun k => if k == "f" then "File" else k
  let others : List (List Command × (String → String)) := [
    ([{file with title := "Open"},undo,view],id),
    ([{file with shortcut := some {key := .character 'o',«meta» := true}},undo,view],id),
    ([{file with enabled := fun _ => false},undo,view],id),
    ([undo,file,view],id), ([view,file,undo],id), ([file,undo],id), ([file,undo,view,edit],id),
    ([{file with key := "p"},undo,view],id), ([file,undo,{view with group := "w"}],id),
    ([file,undo,view],heading), ([],id)]
  for (cmds,title) in others do
    let table := MenuCommands.build true cmds
    let .ok (p,bytes) := s.publish table title | return false
    let .ok (t,some packet) := s.update table title | return false
    unless t.revision == 2 && packet == bytes && t.groups == p.groups && t.groups != s.groups &&
        t.shown 1 == some s.groups && t.shown 2 == some t.groups do return false
  -- The errors are those of `publish`.
  let twice := MenuCommands.build true [file,file]
  let .error e := s.publish twice | return false
  let .error e' := s.update twice | return false
  return e == e'

-- A choice of an older menu finds its row by its keys and its text, never by its old tag.
private def older : Bool := Id.run do
  let some s := frames [[file,view]] | return false
  -- A row before the chosen one: the old tag 1 names another row now.
  let some t := frames [[undo,{file with message := 88},view]] s | return false
  unless t.revision == 2 && t.lookup 2 1 == some 14 && t.lookup 1 1 == none &&
      sent t 1 1 == some 88 && sent t 1 2 == some 21 && sent t 2 1 == some 14 do return false
  -- The heading and the place of the group are not compared.
  let .ok (moved,_) := s.update (MenuCommands.build true [view,file]) (fun _ => "X") | return false
  unless sent moved 1 1 == some 11 && sent moved 1 2 == some 21 do return false
  -- No such row, although something has the tag 1 in each of these menus.
  let gone : List Command := [{file with title := "Open"},{file with key := "p"},{file with group := "g"},
    {file with enabled := fun _ => false},{file with shortcut := some {key := .character 'o',«meta» := true}}]
  for cmd in gone do
    let some u := frames [[cmd,view]] s | return false
    unless u.revision == 2 && sent u 1 1 == none && sent u 1 2 == some 21 do return false
  -- Disabled then, enabled now. The same key in another group is another row.
  let some off := frames [[{file with enabled := fun _ => false},edit]] | return false
  let some on := frames [[file,edit]] off | return false
  unless sent on 1 1 == none && sent on 1 2 == some 13 && sent on 2 1 == some 11 do return false
  -- Unknown tags and revisions.
  return sent t 1 0 == none && sent t 1 3 == none && sent t 1 0xffffffff == none && sent t 2 0 == none &&
    sent t 0 0 == none && sent t 0 1 == none && sent t 3 1 == none &&
    sent t 0xffffffffffffffff 1 == none && sent initial 0 1 == none && sent initial 1 1 == none

-- Four older menus are remembered and not five. Frames with the same rows do not count.
private def forgotten : Bool := Id.run do
  let step := fun (n : Nat) => [file,{view with title := toString n}]
  let some s := frames ((List.range 5).flatMap fun n => [step n,step n,step n]) | return false
  let some t := frames [step 5] s | return false
  let .ok (p,_) := s.publish (MenuCommands.build true (step 5)) | return false
  return remembered == 4 && s.revision == 5 && t.revision == 6 &&
    [1,2,3,4,5].all (sent s · 1 == some 11) && [2,3,4,5,6].all (sent t · 1 == some 11) &&
    sent t 1 1 == none && (t.shown 1).isNone && (t.shown 2).isSome &&
    [2,3,4,5,6].all (sent p · 1 == some 11) && sent p 1 1 == none

-- A late choice gives a token under the conditions of `choose`, with the function of now.
private def lateToken : Bool := Id.run do
  let ask : Command := {file with activated := some fun t => 100+t.serial}
  let some s := frames [[ask],[undo,{ask with activated := some fun t => 300+t.serial}]] | return false
  let start := (Activation.State.initial.tick .default 7).reserve 4
  for cause in [Activation.Cause.mouse,.key] do
    let some (next,304) := s.late start 1 1 cause | return false
    let (_,some token) := start.choose cause | return false
    unless next.issued == 5 && next.accepts .default token do return false
    let some (plain,14) := s.late start 2 1 cause | return false
    unless plain.issued == 4 && (s.late start 1 2 cause).isNone do return false
  let some (same,11) := s.late start 1 1 .other | return false
  return same.issued == 4

-- Each update changes the first row. The second row keeps its key, title
-- and hint while its activated handler captures the current model.
private abbrev Input := Nat × Option UserActivation
private abbrev Session := LeanGtk.Mac.Backend.State Nat Input Empty Unit .default

private def menuApp : Program Nat Input Empty Unit where
  init := (0,[])
  scene n := Window "Menu" (Text (toString n))
  subscriptions _ := [.activated fun _ token => (90,some token)]
  update msg n :=
    (n + 1,match msg.2 with
      | some token => [.clipboardWrite token (toString msg.1)]
      | none => [])

private def services : LeanGtk.Mac.Service.Config Nat Input where
  menu := some fun n => MenuCommands.build n [
    {group := "edit",key := "change",title := toString n,message := (80,none)},
    {group := "edit",key := "copy",title := "Copy",message := (70,none),
     activated := some fun token => (n,some token)}]

private def selected (s : Session) (revision : UInt64) (tag : UInt32) (why : Activation.Cause)
    (expected : Nat) (grant : Bool) : Option Session := do
  let bytes := LeanGtk.Mac.Service.menuRecord revision tag why
  let action := LeanGtk.Mac.Backend.admissionActions s (.display bytes)
  let (next,out) ← (LeanGtk.Mac.Backend.step s (.display bytes)).toOption
  let #[report] := out.outputs | none
  let [(id,token)] := report.processed | none
  let old := s.runtime.host.route.activation
  let live := next.runtime.host.route.activation
  guard (next.refused.isEmpty && next.runtime.model == s.runtime.model + 1 &&
    report.events.isEmpty && report.published && id == expected)
  if grant then
    let [.clock stamp,.choice cause] := action | none
    let t ← token
    let [record] := report.records | none
    let .clipboardWrite t' text := record.command | none
    let .privileged actual (.clipboardWrite payload) := record.request | none
    guard (stamp == s.runtime.host.clock.now && cause == why && why.byUser &&
      t.serial == old.issued && live.issued == old.issued + 1 && t == t' && t == actual &&
      payload == toString expected && text == payload &&
      live.deadline? .default t == some (stamp + Limits.default.activationWindow))
  else
    let [.clock _] := action | none
    guard (token.isNone && live.issued == old.issued && report.records.isEmpty)
  return next

private def initialized (face : Face .default) : Option Unit := do
  let geometry := (((Bytes.Writer.empty 128).u32le 1 |>.zeros 12 |>.i32le 2048 |>.i32le 2048
    |>.zeros 8 |>.u32le 64).zeros 92).bytes
  let (s,_) ← (LeanGtk.Mac.Backend.start menuApp {fonts := .single face,controlMotion := false}
    geometry .ordinary 100 services).toOption
  let (s,_) ← (LeanGtk.Mac.Backend.step s (.clock 130)).toOption
  guard (s.installed.revision == 1 && s.runtime.host.clock.now == 30)
  let s ← selected s 1 2 .mouse 0 true
  let s ← selected s 1 2 .key 1 true
  let s ← selected s 1 2 .other 70 false
  let s ← selected s 4 1 .key 80 false
  guard (s.installed.revision == 5 && (s.installed.shown 1).isSome)
  let s ← selected s 1 2 .mouse 4 true
  guard (s.installed.revision == 6 && (s.installed.shown 1).isNone)
  let old := LeanGtk.Mac.Service.menuRecord 1 2 .key
  let bad := (LeanGtk.Mac.Service.menuRecord 6 2 .key).set! 16 3
  let .error reason := LeanGtk.Mac.Service.decode .default bad | none
  let (s,rejected) ← (LeanGtk.Mac.Backend.step s (.display bad)).toOption
  let #[ignored] := rejected.outputs | none
  guard (reason == .malformed "AppKit" 16 "unknown cause of a menu choice" &&
    s.refused == [reason] && s.runtime.host.route.activation.issued == 3 &&
    ignored.processed.isEmpty && ignored.records.isEmpty &&
    (LeanGtk.Mac.Backend.admissionActions s (.display old)).isEmpty)
  let (s,out) ← (LeanGtk.Mac.Backend.step s (.display old)).toOption
  let #[report] := out.outputs | none
  guard (s.refused == [.notFound "row of a menu choice"] && s.runtime.model == 5 &&
    report.processed.isEmpty && report.records.isEmpty && s.runtime.host.route.activation.issued == 3)
  -- An ordinary key enters through the validator with its own event. The
  -- subscription receives the next serial, not the handler of a stale row.
  let raw := RawEvent.key {physical := 1,logical := .tab,down := true}
  let (s,out) ← (s.give raw).toOption
  let #[report] := out.outputs | none
  let [event] := report.events | none
  let [(90,some t)] := report.processed | none
  let [record] := report.records | none
  let .privileged actual (.clipboardWrite "90") := record.request | none
  guard (s.refused.isEmpty && event.raw == raw && Activation.genuine event &&
    actual == t && t.serial == 3 && s.runtime.host.route.activation.issued == 4)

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
    let g ← expect "the same rows keep the revision, send nothing and take the new messages" unchanged
    let h ← expect "a changed row gives the next revision and the packet of publish" changed
    let i ← expect "a choice of an older menu finds the same row again or nothing" older
    let j ← expect "four older menus are remembered" forgotten
    let k ← expect "a token for a late choice by mouse or key" lateToken
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "menu font" false
    let l ← expect "initialized backend menu causes, late handlers, eviction and ordinary keys"
      (initialized face).isSome
    return a+b+c+d+e+f+g+h+i+j+k+l

end Tests.Mac.Menu

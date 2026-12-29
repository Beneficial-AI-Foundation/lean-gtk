import LeanGtk.App.Windows
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Proofs.Correctness.WindowRuntime
import Tests.Kit.Suite

/-! # Turns of the window runtime (Plan.md §4.7 V-5/V-9/V-10, §4.11 C-1)

The statements in `Spec/Correctness/WindowRuntime.lean` have hypotheses: a window with a turn, an
input that a turn does not settle, positive limits, a free clipboard slot. The first checks are real
programs in which they hold. The last one is the smallest known example in which the two runtimes
differ. -/

namespace Tests.App.WindowRuntime
open LeanGtk LeanGtk.Windows

private def lim : Limits := {Limits.default with eventQueue := 4,msgsPerFrame := 1}
private abbrev App := Program (List Nat) Nat Nat Nat
private abbrev M := Machine (List Nat) Nat Nat Nat lim
private def a : WindowRoster.Owner := ⟨.main,1⟩

private def key : RawEvent := .key {physical := 1,logical := .tab,down := true}

/-- It keeps every message that it gets, in order. One key gives five messages. -/
private def log : App where
  init := ([],[.app 100])
  update i ms := (ms ++ [i],[.app i])
  scene _ := Window "Log" (Text "x")
  subscriptions _ := [1,2,3,4,5].map fun i => .rawKeys fun _ => i

-- One key, with every turn that it takes.
private def turns (p : App) (m : M) (input : Windows.Input Nat Nat) :
    Option (M × List (M × Windows.Output Nat Nat)) := do
  let (first,out) ← (Windows.step p m input).toOption
  let mut m := first
  let mut all := [(first,out)]
  for _ in [:20] do
    if !m.busy then return (m,all)
    let (next,out) := Windows.resume p m
    m := next
    all := all ++ [(next,out)]
  none

private def commands (xs : List (M × Windows.Output Nat Nat)) : List Nat :=
  xs.flatMap fun x => x.2.effects.map (·.2.2)

/-- A burst that needs several turns: the hypotheses of the budget and progress statements hold. -/
private def burst (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let .ok (boot,first) := Windows.start log cfg | return false
  let some (last,all) := turns log boot (.native a key) | return false
  let some (one,_) := all.head? | return false
  let some (o,e,_) := one.turn? | return false
  let loads := all.map fun x => x.1.load log
  return first.effects.map (·.2.2) == [100] && o == a && continues e && one.busy &&
    -- The first four messages fit the queue. One was processed, so three wait there and one behind.
    loads == [4,3,2,1,0] && all.map (·.2.processed.length) == [1,1,1,1,1] &&
    all.dropLast.all (fun x => x.2.records.isEmpty && x.2.frames.isEmpty) &&
    all.map (fun x => x.2.frames.size) == [0,0,0,0,1] &&
    last.state.model == [1,2,3,4,5] && commands all == [1,2,3] &&
    -- Four effects may be open. The other two commands wait, in order.
    last.waiting.map (fun x => match x.2 with | .app i => i | _ => 0) == [4,5]

/-- The turn of a window and the step of the single-window runtime take the same messages. -/
private def same (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let .ok (boot,_) := Windows.start log cfg | return false
  let some w := boot.state.windows[a]? | return false
  let .ok (next,out) := Windows.step log boot (.native a key) | return false
  let one := Runtime.stepWith .ordinary log (boot.single w) (.native key)
  return out.processed.map Prod.snd == one.2.processed && out.processed == [(a,1)] &&
    next.state.model == one.1.model && out.events.map Prod.snd == one.2.events

/-- With the clipboard slot of the X11 driver: a copy with a live activation takes the slot, a
second one waits for it, and a copy with an old activation is denied through its receipt. -/
private def slot (cfg : Runtime.Config UserActivation lim) : Bool := Id.run do
  let copy : Program (Option UserActivation) UserActivation Empty Unit := {
    init := (none,[])
    update := fun t old => match old with
      | none => (some t,[.clipboardWrite t "a",.clipboardWrite t "b"])
      | some first => (old,[.clipboardWrite first "c"])
    scene := fun _ => Window "Copy" (Text "x")
    subscriptions := fun _ => [.activated fun _ t => t] }
  let .ok (boot,_) := Windows.start copy cfg .ordinary true | return false
  let .ok (m,out) := Windows.step copy boot (.native a key) | return false
  let some (_,r) := m.clipboard | return false
  let .privileged _ (.clipboardWrite "a") := r.request | return false
  let .ok free := m.completeClipboard a none | return false
  let .ok (m2,out2) := Windows.step copy free .pump | return false
  let some (_,r2) := m2.clipboard | return false
  let .privileged _ (.clipboardWrite "b") := r2.request | return false
  let .ok free2 := m2.completeClipboard a none | return false
  let .ok (late,_) := Windows.step copy free2 (.clock (2*lim.activationWindow)) | return false
  let .ok (m3,out3) := Windows.step copy late (.native a (.key {physical := 2,logical := .tab,down := true}))
    | return false
  let #[(_,r3)] := out3.records | return false
  let .denied _ := r3.request | return false
  return boot.clipboard.isNone && out.records.isEmpty && m.waiting.length == 1 &&
    out2.records.isEmpty && m2.waiting.isEmpty && m3.clipboard.isNone && out3.failures.isEmpty

/-- The one known difference in the order of messages. A periodic message is due at 5 and a delayed
one at 7. If one clock input at 10 finds both due, the single-window runtime delivers them by time,
and the window runtime delivers the delayed one first, because it belongs to the window and the
period belongs to the application. -/
private def clockOrder (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let p : App := {
    init := ([],[.after 7 2]),update := fun i ms => (ms ++ [i],[])
    scene := fun _ => Window "Clock" (Text "x"),subscriptions := fun _ => [.every 5 1] }
  let .ok (boot,_) := Windows.start p cfg | return false
  let some (last,_) := turns p boot (.clock 10) | return false
  let (s,_) := Runtime.startWith .ordinary p cfg
  let mut (s,out) := Runtime.stepWith .ordinary p s (.clock 10)
  for _ in [:5] do
    let some more := Runtime.continuation (ρ := Nat) s out | break
    (s,out) := Runtime.stepWith .ordinary p s more
  return last.state.model == [2,1] && s.model == [1,2]

/-- Every machine that `start` returns is one of the runs that `window_runtime_run` speaks about. -/
example (cfg : Runtime.Config Nat lim) (m : M) (out : Windows.Output Nat Nat)
    (ok : Windows.start log cfg = .ok (m,out)) :
    m.state.model = (folded .ordinary log log.init.1 out.processed).model :=
  (LeanGtk.Proofs.window_runtime_run _ _ _ _ _ _ log m _ _ _ (.start ok)).1

/-- Real programs for the hypotheses of the window runtime's statements. -/
def suite : Suite where
  name := "app.windowRuntime"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "window font" false
    let context : Snapshot.Context lim := {fonts := .single face,constraints := .tight ⟨80,40⟩}
    let target : Presentation.Target := {w := 80,h := 40}
    let x ← expect "a burst takes one message each turn, in order, and draws once" (burst {context,target})
    let y ← expect "one turn is one step of the single-window runtime" (same {context,target})
    let z ← expect "the clipboard slot takes accepted copies one by one" (slot {context,target})
    let w ← expect "delayed messages come before periodic ones of the same clock input" (clockOrder {context,target})
    return x+y+z+w

/-! ## Clipboard transfers of a scoped launch (review/PLAN.md §2)

Two windows with one slot. The host lets the main window read for the program, and the other window has a
text field. Each refused run stands beside a good one that differs in one thing. -/

namespace Scoped
open Restricted Clipboard.Permissions

private abbrev lim : Limits := .default
private def aux : WindowKey := .named "aux"
private def b : WindowRoster.Owner := ⟨aux,1⟩

private def tab : RawEvent := .key {physical := 1,logical := .tab,down := true}
private def paste (held : Bool := false) : RawEvent :=
  .key {physical := 2,logical := .character 'v',modifiers := {control := true},down := true,«repeat» := held}

/-- It keeps every text, and answers each key with its own read of the clipboard if `asks`. The gesture of
the last key is good for the copy that "copy" makes. -/
private def program (asks : Bool) : Program (List String × Option UserActivation) (String × Option UserActivation) Empty Unit where
  init := (([],none),[])
  update msg m := match msg with
    | ("key",act) => ((m.1,act),if asks then [.clipboardRead fun s => ("command " ++ s,none)] else [])
    | (text,_) => ((m.1 ++ [text],m.2),if text == "copy" then
        (m.2.map fun t => Cmd.clipboardWrite t "one").toList else [])
  subscriptions _ := [.activated fun _ t => ("key",some t)]
  scene _ := (Window "Main" (Text "x")).addWindow aux "Aux" (TextField "Field" ⟨"",fun s => (s,none)⟩)

private abbrev Held (cfg : Profile) :=
  Restricted.Scoped.Session cfg (List String × Option UserActivation) (String × Option UserActivation) Empty Unit lim
private abbrev Config := Restricted.Scoped.Config (String × Option UserActivation)
private abbrev Rt := Runtime.Config (String × Option UserActivation) lim

private def grants (classes : List Capability) : Result Profile :=
  profile ⟨[.display,.scheduling,.shutdown] ++ classes⟩
private def all : List Capability := [.fieldPaste,.clipboardRead,.clipboardWrite]

private def own : Config := {reads := .application,recipient := some ⟨⟨a,.clipboard,0⟩,7,fun s => ("host " ++ s,none)⟩}

private def settle {cfg : Profile} (p : Program (List String × Option UserActivation) (String × Option UserActivation) Empty Unit)
    (s : Held cfg) : Held cfg :=
  (List.range 8).foldl (fun s _ => if s.machine.busy then (Restricted.Scoped.resume p s).1 else s) s

private def give {cfg : Profile} (s : Held cfg) (i : Windows.Input (String × Option UserActivation) Unit)
    (asks := false) : Result (Held cfg) :=
  return settle (program asks) (← Restricted.Scoped.step (program asks) s i).1

private def launch (rt : Rt) (cfg : Profile) (config : Config := own) (asks := false) : Result (Held cfg) :=
  return settle (program asks) (← Restricted.Scoped.start cfg (program asks) rt config).1

private def ask {cfg : Profile} (s : Held cfg) (now : Instant := 0) : Result (Held cfg × Candidate) := do
  let (s,.selected c) := s.prepare now | throw (.notFound "transfer")
  let (s,.submit sent) := s.handoff now c (.start true) | throw (.notFound "submission")
  return (s,sent)

private def reply {cfg : Profile} (s : Held cfg) (c : Candidate) (now : Instant := 0)
    (t : Terminal := .received "v".toUTF8) : Held cfg × Restricted.Scoped.Reply :=
  let (s,r) := s.complete now (Restricted.Scoped.identity c) t
  (settle (program false) s,r)

private def texts {cfg : Profile} (s : Held cfg) : List String := s.machine.state.model.1
private def free {cfg : Profile} (s : Held cfg) : Bool :=
  s.machine.clipboard.isNone && s.reserved.isNone && s.machine.waiting.isEmpty
private def verdict (r : Result Bool) : Bool := r.toOption == some true

/-- The command of the program comes right after a key, also after the paste key, and gets nothing. In the
class-only launch the same command takes the slot. The paste key alone serves the callback of the host. -/
private def unrelated (rt : Rt) : Bool := verdict do
  let cfg ← grants all
  let s ← launch rt cfg (asks := true)
  let s ← give s (.native a tab) true
  let pasted ← give s (.native a (paste)) true
  let (asked,c) ← ask pasted
  let (done,.delivered) := reply asked c | return false
  let (old,_) ← Restricted.start cfg (program true) rt .ordinary true
  let (old,_) ← Restricted.step (program true) old (.native a tab)
  let bare ← launch rt cfg {own with recipient := none} true
  let bare ← give bare (.native a (paste)) true
  return free s && texts done == ["host v"] && free done && old.machine.clipboard.isSome && free bare

/-- Two windows ask. The second one is refused at once, whichever it is, and asks again later. -/
private def competing (rt : Rt) : Bool := verdict do
  let s ← launch rt (← grants all)
  let s ← give s (.native b tab)
  for (x,y,first,second) in [(a,b,"host v","v"),(b,a,"v","host v")] do
    let (asked,c) ← ask (← give s (.native x (paste)))
    let two ← give asked (.native y (paste))
    unless two.current == some c && two.reserved == some c do return false
    let (done,.delivered) := reply two c | return false
    unless texts done == [first] && free done do return false
    let (next,d) ← ask (← give done (.native y (paste)))
    let (next,.stale) := reply next c | return false
    let (next,.stale) := reply next c 0 .failed | return false
    let (last,.delivered) := reply next d | return false
    unless texts last == [first,second] && d.serial > c.serial && free last do return false
  return true

/-- The same transfer, a moment before its end and one tick after it, at the handoff and at the answer. -/
private def deadlines (rt : Rt) (o : WindowRoster.Owner) : Bool := verdict do
  let s ← launch rt (← grants all)
  let s ← give (← give s (.native b tab)) (.native o (paste))
  let last := lim.activationWindow
  let (sent,c) ← ask s last
  let (done,.delivered) := reply sent c last | return false
  let (lost,.refused) := reply sent c (last+1) | return false
  let (gone,.stale) := reply lost c last | return false
  let (s,.selected d) := s.prepare (last+1) | return false
  let (dead,.retired) := s.handoff (last+1) d (.start true) | return false
  return (texts done).length == 1 && texts gone == [] && free gone && free dead

/-- The window that asked closes, and opens again under its name. The old answer is for nobody. -/
private def replaced (rt : Rt) : Bool := verdict do
  let s ← launch rt (← grants all)
  let (s,c) ← ask (← give (← give s (.native b tab)) (.native b (paste)))
  let (control,.delivered) := reply s c | return false
  let closed ← give s (.native b (.window .closeRequested))
  let opened ← give closed (.reopen aux)
  let some o := opened.machine.state.roster.owner? aux | return false
  let (late,r) := reply opened c
  let clean := (Restricted.Scoped.resume (program false) late).1
  let (next,d) ← ask (← give (← give clean (.native o tab)) (.native o (paste)))
  let (next,.stale) := reply next c | return false
  let (last,.delivered) := reply next d | return false
  return texts control == ["v"] && o.birth > b.birth && r != .delivered && texts clean == [] &&
    d.target.window == o && texts last == ["v"]

/-- A permission that goes away while the transfer waits, for the answer or for the host. When it comes back
it does not bring the transfer back. -/
private def revoked (rt : Rt) (less : List Capability) (o : WindowRoster.Owner) (ok : Bool) : Bool := verdict do
  let full ← grants all
  let small ← grants less
  let s ← launch rt full
  let s ← give (← give s (.native b tab)) (.native o (paste))
  let some early := Restricted.Scoped.unpack? small s.pack | return false
  let (early,.selected e) := early.prepare 0 | return false
  let (early,action) := early.handoff 0 e (.start true)
  let (s,c) ← ask s
  let some there := Restricted.Scoped.unpack? small s.pack | return false
  let (there,r) := reply there c
  let some back := Restricted.Scoped.unpack? full there.pack | return false
  let (back,again) := reply back c
  return again == .stale && free back && (early.current.isSome == ok) &&
    if ok then r == .delivered && (texts back).length == 1 && action == .submit e
    else r == .refused && texts back == [] && action == .retired

/-- The approved copy, then another text, another window or another gesture in its place. -/
private def payload (rt : Rt) : Bool := verdict do
  let cfg ← grants all
  let s ← launch rt cfg
  let s ← give (← give s (.native a tab)) (.service a ("copy",none))
  let some (o,r) := s.machine.clipboard | return false
  let .privileged token (.clipboardWrite "one") := r.request | return false
  let (s,.selected c) := s.prepare 0 | return false
  let (s,.stalled) := s.handoff 0 c (.start false) | return false
  let run (o : WindowRoster.Owner) (x : Commands.Receipt (String × Option UserActivation) Empty) := do
    let some t := Restricted.Scoped.unpack? cfg {s.pack with clipboard := some (o,x)} | throw (.notFound "scope")
    return (t.handoff 0 c (.start true)).2
  let copy (t : UserActivation) (first second : String) : Commands.Receipt (String × Option UserActivation) Empty :=
    ⟨.clipboardWrite t first,.privileged t (.clipboardWrite second)⟩
  -- A read for the callback of the main window, with the other window in the slot.
  let (reading,.selected d) := (← give (← launch rt cfg) (.native a (paste))).prepare 0 | return false
  let moved (o : WindowRoster.Owner) := do
    let some t := Restricted.Scoped.unpack? cfg {reading.pack with
      clipboard := reading.machine.clipboard.map fun (_,r) => (o,r)} | throw (.notFound "scope")
    return (t.handoff 0 d (.start true)).2
  unless (← moved a) == .submit d && (← moved b) == .retired do return false
  let some w := s.machine.state.windows[a]? | return false
  let (_,some other) := w.host.route.activation.choose .key | return false
  return (← run o (copy token "one" "one")) == .submit c && (← run o (copy token "two" "two")) == .retired &&
    (← run o (copy token "one" "two")) == .retired && (← run o (copy token "two" "one")) == .retired &&
    (← run b (copy token "one" "one")) == .retired && (← run o (copy other "one" "one")) == .retired

/-- A held key serves the callback of the host once. -/
private def once (rt : Rt) : Bool := verdict do
  let s ← launch rt (← grants all)
  let (s,c) ← ask (← give s (.native a (paste)))
  let (s,.delivered) := reply s c | return false
  let held ← give s (.native a (paste true))
  let up ← give held (.native a (.key {physical := 2,logical := .character 'v',modifiers := {control := true},down := false}))
  let next ← give up (.native a (paste))
  return free held && texts held == ["host v"] && next.machine.clipboard.isSome

/-- The acceptance cases that need the window runtime. -/
def suite : Suite where
  name := "app.windowRuntime.scoped"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "scoped window font" false
    let rt : Rt := {context := {fonts := .single face,constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}
    let x1 ← expect "a command after an unrelated key and after the paste key" (unrelated rt)
    let x2 ← expect "two windows ask for the one slot" (competing rt)
    let x3 ← expect "the last good moment, for the callback and for a field" (deadlines rt a && deadlines rt b)
    let x4 ← expect "a window with the old name does not get the old text" (replaced rt)
    let x5 ← expect "a class goes away and comes back"
      (revoked rt all a true && revoked rt all b true && revoked rt [.fieldPaste,.clipboardWrite] a false &&
        revoked rt [.fieldPaste,.clipboardWrite] b true && revoked rt [.clipboardRead,.clipboardWrite] b false &&
        revoked rt [.clipboardRead,.clipboardWrite] a true)
    let x6 ← expect "only the approved text, window and gesture" (payload rt)
    let x7 ← expect "a held key asks the host once" (once rt)
    return x1+x2+x3+x4+x5+x6+x7

end Scoped
end Tests.App.WindowRuntime

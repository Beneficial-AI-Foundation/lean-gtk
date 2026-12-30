import LeanGtk.Backend.Wayland.Backend
import LeanGtk.View.Primitives
import LeanGtk.Widgets.TextField
import Tests.Kit.Suite

/-! # Copy and paste through the Wayland backend, as frames (Plan.md §4.10 B-7, §4.11 C-1;
docs/wayland-clipboard-plan.md §5.7)

A program with one text field runs on `Backend.step`. The test is the compositor and the loop: it writes
the frames by hand, reads the requests of the clipboard, takes the place of the pipes, and counts
refusals. The key F1 runs the next entry of a script of commands, with every token so far. Control+V
pastes into the field. The orders of the frames are those measured in §3 of the plan.
-/

namespace Tests.Wayland.Clipboard
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire

private def lim :=
  {Limits.default with eventQueue := 128,displayReply := 4096,clipboard := 64,paragraphBytes := 64}
private abbrev Check := Except String

private def lift {α : Type} (x : LeanGtk.Result α) : Check α := x.mapError toString
private def need (what : String) (ok : Bool) : Check Unit := if ok then .ok () else .error what

private inductive Msg where
  | gesture (token : UserActivation)
  | heard (text : String)
  | typed (text : String)
  | control

private abbrev C := Cmd Msg Nat
/-- Commands of one press of F1. The tokens are newest first. -/
private abbrev Script := List (List UserActivation → List C)

private structure Model where
  script : Script
  tokens : List UserActivation := []
  heard : List String := []
  value : String := ""

private def program (script : Script) (onPaste : List C) : Program Model Msg Nat Nat where
  init := ({script},[])
  update msg m := match msg with
    | .gesture token =>
      let tokens := token :: m.tokens
      match m.script with
      | [] => ({m with tokens},[])
      | f :: script => ({m with tokens,script},f tokens)
    | .heard text => ({m with heard := m.heard ++ [text]},[])
    | .typed value => ({m with value},[])
    | .control => (m,onPaste)
  scene m := Window "Test" (TextField "Field" ⟨m.value,.typed⟩)
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => if k.physical == 59 then .gesture token else if k.physical == 47 then .control else .heard "?"
    | _ => .heard "?"]

private abbrev S := LeanGtk.Wayland.Backend.State Model Msg Nat Nat lim
private abbrev O := LeanGtk.Backend.Output Msg Nat

private def utf8 := "text/plain;charset=utf-8"
private def offer (n : UInt32) : UInt32 := 0xff000000 + n

private structure Peer where
  s : S
  /-- The requests about the clipboard since the last look. -/
  log : List String := []
  /-- What the backend refused since the last look. -/
  refused : List Error := []
  exit : Option UInt32 := none

/-- Read the requests of one output, and check that the pipe of a read goes with its request. -/
private def requests (s : S) (o : O) : Check (List String) := do
  let mut log := []
  let mut start := 0
  let mut pipes := []
  for _ in [:200] do
    if start == o.display.size then
      let wanted := s.session.operations.toList.filterMap fun
        | .receive n => some n
        | _ => none
      need s!"pipes at {wanted}, requests at {pipes}" (wanted == pipes)
      return log
    let .ok (.done f stop) := Frame.scan lim .little o.display start | throw "broken request"
    let iface := if f.objectId ≥ 0xff000000 then "wl_data_offer"
      else (s.session.client.registry.lookup f.objectId).elim "?" (·.iface)
    let args := fun types => lift (Arguments.unpack lim .little ⟨f.objectId,f.opcode,types⟩ f)
    match iface,f.opcode with
    | "wl_data_device_manager",0 => log := log ++ ["source"]
    | "wl_data_device",1 =>
      let [.object id,.uint serial] ← args [.object true,.uint] | throw "selection"
      need "the selection is the new source" (s.session.clipboard.source.any (·.handle.id == id))
      log := log ++ [s!"selection {serial}"]
    | "wl_data_source",1 => log := log ++ ["destroy source"]
    | "wl_data_offer",1 =>
      let [.string (some type),.fd _] ← args [.string false,.fd] | throw "receive"
      pipes := pipes ++ [start]
      log := log ++ [s!"receive {type}"]
    | "wl_data_offer",2 => log := log ++ ["destroy offer"]
    | _,_ => pure ()
    start := stop
  throw "too many requests"

/-- One turn and all the work it leaves. It stops at a descriptor. -/
private def Peer.take (p : Peer) (first : LeanGtk.Result (S × O)) : Check Peer := do
  let mut p := p
  let mut turn := first
  for _ in [:200] do
    let (s,o) ← lift turn
    for out in o.outputs do need s!"failure {repr out.failures}" out.failures.isEmpty
    p := {s,log := p.log ++ (← requests s o),refused := p.refused ++ s.refused,exit := o.exit}
    if !o.more then return p
    need "settled" !s.settled
    turn := Backend.step s .pump
  throw "endless work"

private def packet (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) : Check ByteArray :=
  lift (Arguments.encode lim .little ⟨id,op,types⟩ args)

private def Peer.id (p : Peer) (iface : String) : Check UInt32 := do
  for i in [2:200] do
    if (p.s.session.client.registry.lookup i.toUInt32).any (fun x => x.iface == iface && !x.retired) then
      return i.toUInt32
  throw s!"no {iface}"

private def Peer.show (p : Peer) (bytes : ByteArray) : Check Peer := p.take (Backend.step p.s (.display bytes))
private def Peer.event (p : Peer) (iface : String) (op : UInt16) (types : List ArgType) (args : List Arg) :
    Check Peer := do p.show (← packet (← p.id iface) op types args)

/-- The log and the refusals are as expected. Then both start again. -/
private def Peer.expects (p : Peer) (what : String) (log : List String) (refused : Nat := 0) : Check Peer := do
  need s!"{what}: {repr p.log}, {repr p.refused}" (p.log == log && p.refused.length == refused)
  return {p with log := [],refused := []}

private def Peer.model (p : Peer) : Check Model := match p.s.runtime with
  | some rt => .ok rt.model
  | none => .error "no program"

private def Peer.says (p : Peer) (what : String) (heard : List String) (value : String := "") : Check Unit := do
  let m ← p.model
  need s!"{what}: heard {repr m.heard}, field {repr m.value}" (m.heard == heard && m.value == value)

private def keymap := ("xkb_keymap { xkb_keycodes { <AB04>=55; <TAB>=23; <FK01>=67; };" ++
  " xkb_symbols { key <AB04> {[v,V]}; key <TAB> {[Tab]}; key <FK01> {[F1]}; }; };").toUTF8.push 0

private def Peer.key (p : Peer) (serial code : UInt32) : Check Peer := do
  let p ← p.event "wl_keyboard" 3 [.uint,.uint,.uint,.uint] [.uint serial,.uint 9,.uint code,.uint 1]
  p.event "wl_keyboard" 3 [.uint,.uint,.uint,.uint] [.uint (serial+1),.uint 9,.uint code,.uint 0]
private def Peer.run (p : Peer) (serial : UInt32) : Check Peer := p.key serial 59
private def Peer.held (p : Peer) (mask : UInt32) : Check Peer :=
  p.event "wl_keyboard" 4 [.uint,.uint,.uint,.uint,.uint] [.uint 1,.uint mask,.uint 0,.uint 0,.uint 0]
/-- Control+V. -/
private def Peer.paste (p : Peer) (serial : UInt32) : Check Peer := do
  (← (← p.held 4).key serial 47).held 0

private def Peer.enter (p : Peer) (serial : UInt32) : Check Peer := do
  p.event "wl_keyboard" 1 [.uint,.object false,.array]
    [.uint serial,.object (← p.id "wl_surface"),.array {}]
private def Peer.leave (p : Peer) (serial : UInt32) : Check Peer := do
  p.event "wl_keyboard" 2 [.uint,.object false] [.uint serial,.object (← p.id "wl_surface")]

/-- The compositor offers a text, in one read of the socket. -/
private def Peer.select (p : Peer) (id : UInt32) (types : List String := [utf8]) : Check Peer := do
  let device ← p.id "wl_data_device"
  let mut bytes ← packet device 0 [.newId] [.newId id]
  for type in types do bytes := bytes ++ (← packet id 0 [.string false] [.string (some type)])
  p.show (bytes ++ (← packet device 5 [.object true] [.object id]))
private def Peer.unselect (p : Peer) : Check Peer := p.event "wl_data_device" 5 [.object true] [.object 0]

/-- A read has ended. -/
private def Peer.ends (p : Peer) (bytes : ByteArray) : Check Peer := do
  need "settled" p.s.settled
  p.take (Backend.pasted p.s (.ok bytes))
private def Peer.breaks (p : Peer) : Check Peer :=
  p.take (Backend.pasted p.s (.error (.protocol "Wayland" "clipboard transfer timed out")))

private def sending (source : UInt32) (type : String) : Check ByteArray :=
  packet source 1 [.string false,.fd] [.string (some type),.fd 0]

/-- Serve the descriptor of a `send`. Nothing else goes on before. -/
private def Peer.serves (p : Peer) (what : String) (text : Option String) : Check Peer := do
  match p.s.descriptor,text with
  | some (.sink payload),some text => need s!"{what}: {payload.text}" (payload.text == text)
  | some .discard,none => pure ()
  | _,_ => throw s!"{what}: another order"
  need s!"{what}: not a keymap" (p.s.keymapBytes.isNone && !(Backend.keymap p.s {}).isOk)
  need s!"{what}: it waits" (!p.s.settled && !(Backend.step p.s .pump).isOk &&
    !(Backend.step p.s (.display {})).isOk)
  p.take (Backend.served p.s)

private def Peer.send (p : Peer) (source : UInt32) (what : String) (text : Option String)
    (type : String := utf8) : Check Peer := do
  (← p.show (← sending source type)).serves what text

private structure Setup where
  fonts : LayoutFonts lim
  clipboard : Bool := true
  device : Bool := true

/-- The field has the keyboard, since the serial 4 and a Tab with 5. -/
private def Setup.start (c : Setup) (script : Script := []) (onPaste : List C := []) : Check Peer := do
  let started := Backend.start (program script onPaste)
    {fonts := c.fonts,width := 64,height := 32,controlMotion := false,clipboard := c.clipboard}
  let mut p ← Peer.take {s := (← lift started).1} started
  let globals := [("wl_compositor",6),("xdg_wm_base",6),("wl_shm",1),("wl_seat",9)] ++
    if c.device then [("wl_data_device_manager",3)] else []
  for ((iface,version),i) in globals.zipIdx do
    p ← p.show (← packet 2 0 [.uint,.string false,.uint]
      [.uint (i+1).toUInt32,.string (some iface),.uint version])
  p ← p.show (← packet 3 0 [.uint] [.uint 0])
  p ← p.event "xdg_surface" 0 [.uint] [.uint 50]
  p ← p.event "wl_seat" 0 [.uint] [.uint 2]
  p ← p.event "wl_keyboard" 0 [.uint,.fd,.uint] [.uint 1,.fd 0,.uint keymap.size.toUInt32]
  need "a keymap" (p.s.keymapBytes == some keymap.size && !(Backend.served p.s).isOk)
  p ← p.take (Backend.keymap p.s keymap)
  p ← (← p.enter 4).key 5 15
  -- The answer to the Tab, which is no command here.
  let m ← p.model
  need "ready" (m.heard == ["?"])
  p ← p.expects "ready" []
  return p

private def copy (text : String) : List UserActivation → List C
  | token :: _ => [.clipboardWrite token text]
  | [] => []
private def read (tag : String := "") : C := .clipboardRead fun text => .heard (tag ++ text)
private def copied (serial : Nat) := ["source",s!"selection {serial}"]
private def received := ["receive " ++ utf8]
private def text (s : String) : ByteArray := s.toUTF8

private def Peer.source (p : Peer) : Check UInt32 := match p.s.session.clipboard.source with
  | some x => .ok x.handle.id
  | none => .error "no source"

/-- §3 `own`: the program copies, is offered its own text, and is asked for it twice at once, by itself and
by the compositor. The paste reads the offer. -/
private def own (c : Setup) : Check Unit := do
  let p ← c.start [copy "word",fun _ => [read]]
  let p ← (← p.unselect).run 7
  let p ← p.expects "copy" (copied 7)
  let source ← p.source
  let p ← p.select (offer 0)
  let p ← (← p.run 9).expects "read" received
  -- Both `send` events and a key come in one read of the socket.
  let key ← packet (← p.id "wl_keyboard") 3 [.uint,.uint,.uint,.uint] [.uint 11,.uint 9,.uint 47,.uint 1]
  let p ← p.show ((← sending source utf8) ++ (← sending source "STRING") ++ key)
  let p ← p.serves "itself" (some "word")
  p.says "the key waits" ["?"]
  let p ← p.serves "the compositor" (some "word")
  p.says "then the key" ["?"] "v"
  let p ← p.send source "a type that was not offered" none "image/png"
  let p ← p.ends (text "word")
  p.says "the text" ["?","word"] "v"
  let _ ← p.expects "nothing else" []

/-- §3 `two`: the other window takes the keyboard and copies. A `send` comes after `cancelled`, and the
keyboard comes back with other offers. -/
private def two (c : Setup) : Check Unit := do
  let p ← c.start [copy "mine",fun _ => [read]]
  let p ← (← p.run 7).select (offer 0)
  let source ← p.source
  let p ← (← p.leave 9).expects "leave" (copied 7 ++ ["destroy offer"])
  let p ← p.event "wl_data_source" 2 [] []
  let p ← p.expects "cancelled" ["destroy source"]
  let p ← p.send source "after cancelled" none
  let p ← (← p.enter 10).select (offer 1)
  let p ← p.select (offer 2) ["text/plain"]
  let p ← p.expects "a new offer" ["destroy offer"]
  let p ← (← p.run 11).expects "read" ["receive text/plain"]
  -- The owner has ended, which looks like an empty text.
  let p ← p.ends {}
  p.says "no byte" ["?",""]

/-- §3 `zero`: a copy with the same serial. Two copies of one step need one source, with the newer text. -/
private def twice (c : Setup) : Check Unit := do
  let both := fun tokens => copy "first" tokens ++ copy "second" tokens
  let p ← c.start [both,copy "third"]
  let p ← (← p.run 7).expects "two copies" (copied 7)
  let source ← p.source
  let p ← p.send source "the newer one" (some "second")
  let p ← (← p.run 9).expects "a third" (copied 9 ++ ["destroy source"])
  let p ← p.send source "the old source" none
  let _ ← p.send (← p.source) "the new one" (some "third")

/-- Copies that must not happen: a foreign token, an old one, a text over the limit, no device. -/
private def denied (c : Setup) : Check Unit := do
  let foreign := (List.range 60).foldl (fun (s,_) _ => s.observe
    ⟨.key {physical := 1,logical := .space,down := true},false⟩) (Activation.State.initial,none)
  let some token := foreign.2 | throw "no token"
  let long := String.ofList (List.replicate (lim.clipboard+1) 'a')
  let p ← c.start [fun _ => [.clipboardWrite token "x"],fun _ => [],
    fun tokens => copy "x" tokens.getLast?.toList,copy long,copy (long.drop 1).toString]
  let p ← (← p.run 7).expects "a foreign token" []
  let p ← p.run 9
  let p ← p.take (Backend.step p.s (.clock (lim.activationWindow+1)))
  let p ← (← p.run 11).expects "an old token" []
  let p ← (← p.run 13).expects "too long" [] 1
  need "no source" p.s.session.clipboard.source.isNone
  let _ ← (← p.run 15).expects "just short enough" (copied 15)
  let p ← ({c with device := false} : Setup).start [copy "x",fun _ => [read]]
  let p ← (← p.run 7).expects "no device" [] 1
  let p ← (← p.run 9).expects "nor a read" [] 1
  let p ← (← p.paste 11).expects "nor for the field" [] 1
  p.says "nothing" ["?"]

/-- Pastes that find no text, and texts that are none. The next paste works each time. -/
private def pastes (c : Setup) : Check Unit := do
  let p ← c.start (List.replicate 9 fun _ => [read])
  let p ← (← p.run 7).expects "no selection" [] 1
  let p ← (← (← p.select (offer 0) ["image/png"]).run 9).expects "no text" [] 1
  let p ← (← (← p.select (offer 1)).leave 11).expects "leave" ["destroy offer","destroy offer"]
  let p ← (← p.paste 12).expects "without the keyboard" []
  let p ← p.enter 14
  let p ← (← p.run 15).expects "the selection comes later" [] 1
  let p ← (← (← p.select (offer 2)).run 17).expects "read" received
  let p ← (← p.ends ⟨#[0x61,0xff]⟩).expects "not UTF-8" [] 1
  let p ← (← p.run 19).expects "read" received
  let p ← (← p.ends ⟨Array.replicate (lim.clipboard+1) 0x61⟩).expects "too long" [] 1
  let p ← (← p.run 21).expects "read" received
  let p ← (← p.breaks).expects "too late" [] 1
  p.says "nothing so far" ["?"]
  let p ← (← p.run 23).expects "read" received
  let p ← (← p.ends (text "é")).expects "good" []
  p.says "good" ["?","é"]
  need "no read is open" p.s.reader.isNone
  let q ← (← p.ends (text "late")).expects "nobody asked" []
  q.says "nobody asked" ["?","é"]
  need "a driver cannot forge a paste" !(Backend.step p.s (.pasted 0 "x")).isOk

/-- One read is open and sixteen wait. One more is refused, and each text goes to its own request. -/
private def many (c : Setup) : Check Unit := do
  let ask := fun n => fun _ => (List.range n).map fun i => read s!"{i}:"
  for (n,over) in [(17,0),(18,1),(20,3)] do
    let p ← (← c.start [ask n]).select (offer 0)
    let mut p ← (← p.run 7).expects s!"{n} at once" received over
    need "sixteen wait" (p.s.waiting.readers.length == 16)
    for i in [:17] do
      -- One of them fails. The next one begins all the same.
      p ← if i == 3 then p.breaks else p.ends (text s!"t{i}")
      p ← p.expects s!"read {i}" (if i < 16 then received else []) (if i == 3 then 1 else 0)
    p.says "in order" ("?" :: (((List.range 17).filter (· != 3)).map fun i => s!"{i}:t{i}"))
  -- Without a selection each is refused, one by one, so none has to wait.
  let _ ← (← (← c.start [ask 20]).run 7).expects "nothing to read" [] 20
  -- The selection goes while they wait.
  let p ← (← (← (← c.start [ask 5]).select (offer 0)).run 7).expects "five" received
  let p ← (← p.unselect).expects "no selection any more" ["destroy offer"]
  let p ← (← p.ends (text "a")).expects "the open one had its pipe" [] 4
  p.says "one text" ["?","0:a"]

/-- A paste of the program and one of the field in one step. -/
private def together (c : Setup) : Check Unit := do
  let p ← (← c.start [] [read]).select (offer 0)
  let p ← (← p.paste 7).expects "both" received
  need "the field waits" (p.s.waiting.readers matches [.field _])
  let p ← (← p.ends (text "one")).expects "the first" received
  p.says "for the program" ["?","one"]
  let p ← (← p.ends (text "two")).expects "the second" []
  p.says "for the field" ["?","one"] "two"
  -- The other order: the field has asked before.
  let p ← (← c.start [fun _ => [read]]).select (offer 0)
  let p ← (← (← p.paste 7).run 9).expects "both" received
  let p ← (← p.ends (text "two")).expects "the first" received
  p.says "for the field" ["?"] "two"
  let p ← p.ends (text "one")
  p.says "for the program" ["?","one"] "two"

/-- Refused pastes of the field do not stand in the way of later ones. -/
private def again (c : Setup) : Check Unit := do
  let p ← c.start
  let p ← (← p.paste 7).expects "no selection" [] 1
  let p ← p.select (offer 0)
  let p ← (← p.paste 9).expects "read" received
  let p ← (← p.ends ⟨#[0xff]⟩).expects "not UTF-8" [] 1
  p.says "nothing" ["?"]
  let p ← (← p.paste 11).expects "read" received
  let p ← (← p.ends (text "word")).expects "good" []
  p.says "good" ["?"] "word"

/-- Why the paste of a field was refused does not tell how long the text was. The same reads by the program
do, so these texts are different for the wire. -/
private def silent (c : Setup) : Check Unit := do
  let p ← (← c.start [fun _ => [read],fun _ => [read]]).select (offer 0)
  let long (x : Char) := text (String.ofList (List.replicate 65 x))
  let ends (p : Peer) : List (Check Peer) := [p.ends (long 'x'),p.ends (long 'é'),p.ends ⟨#[0x61,0xff]⟩,p.breaks]
  let mut told : List (List Error) := []
  for r in ends (← (← p.run 7).expects "read" received) do told := told ++ [(← r).refused]
  need s!"the program is told {repr told}" (told == [[.limitExceeded .clipboard 65 64],[.limitExceeded .clipboard 130 64],
    [.malformed "clipboard" 0 "invalid UTF-8"],[.protocol "Wayland" "clipboard transfer timed out"]])
  for r in ends (← (← p.paste 9).expects "read" received) do
    let r ← r
    need s!"the field is told {repr r.refused}" (r.refused == [LeanGtk.Clipboard.noText] && r.log.isEmpty)
    r.says "nothing" ["?"]

/-- The window closes, or the connection ends, with one read open and two waiting. -/
private def closed (c : Setup) : Check Unit := do
  for last in [.closed,.disconnected] do
    let p ← (← c.start [fun _ => [read,read,read]]).select (offer 0)
    let p ← (← p.run 7).expects "three" received
    let (s,o) ← lift (Backend.step p.s (.native (.window last)))
    need "all are refused at once" (s.refused.length == 3 && s.reader.isNone && s.waiting.readers.isEmpty)
    let mut (s,o) := (s,o)
    for _ in [:20] do
      -- The read ends now. Nothing comes of it.
      if o.exit.isNone then
        let (t,late) ← lift (Backend.pasted s (.ok (text "late")))
        need "a late text" (late.outputs.isEmpty && t.refused.isEmpty && late.more == o.more)
      if o.more then (s,o) ← lift (Backend.step s .pump)
      need "counted once" (o.exit.isSome || s.refused.isEmpty)
    need "exit" (o.exit == some 0 && !(Backend.pasted s (.ok (text "late"))).isOk)
    need "nothing was delivered" ((s.runtime.map (·.model.heard)) == some ["?"])
  -- Requests of the step that ends the program are refused as well.
  let p ← (← c.start [fun tokens => copy "x" tokens ++ [read,.quit]]).select (offer 0)
  let p ← p.show (← packet (← p.id "wl_keyboard") 3 [.uint,.uint,.uint,.uint] [.uint 7,.uint 9,.uint 59,.uint 1])
  need "quit" (p.exit == some 0)
  let _ ← p.expects "quit" ["destroy offer"] 2

/-- A driver without pipes: nothing happens, and the requests are in the receipts for it to refuse. -/
private def without (c : Setup) : Check Unit := do
  let p ← ({c with clipboard := false} : Setup).start [fun tokens => copy "x" tokens ++ [read]]
  let p ← p.select (offer 0)
  let press ← packet (← p.id "wl_keyboard") 3 [.uint,.uint,.uint,.uint] [.uint 7,.uint 9,.uint 59,.uint 1]
  let mut (s,o) ← lift (Backend.step p.s (.display press))
  let mut records := 0
  for _ in [:20] do
    for out in o.outputs do
      records := records + (out.records.filter (LeanGtk.Clipboard.accepted ·.request)).length
    need "no refusal of its own, no request" (s.refused.isEmpty && s.reader.isNone &&
      s.waiting.readers.isEmpty && s.session.operations.all (fun | .receive _ => false | _ => true))
    if o.more then (s,o) ← lift (Backend.step s .pump) else break
  need "two receipts" (records == 2 && s.session.clipboard.source.isNone)

/-- The backend with frames written by hand. -/
def suite : Suite where
  name := "wayland.clipboard"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim font | return ← expect "Wayland clipboard font" false
    let c : Setup := {fonts := .single face}
    let mut failed := 0
    for (what,result) in [("a copy that the program pastes itself",own),
        ("another window copies, cancelled and a late send",two),("two copies in one step",twice),
        ("copies that are refused",denied),("pastes without a text, and an empty one",pastes),
        ("17 pastes at once",many),("the program and the field in one step",together),
        ("a refused paste of the field, and then another",again),
        ("a refused paste of the field does not tell the length of the text",silent),
        ("a read that ends after the window",closed),("a driver without pipes",without)] do
      let result := result c
      let why := match result with | .ok () => "" | .error e => s!" ({e})"
      failed := failed + (← expect (what ++ why) result.isOk)
    return failed

end Tests.Wayland.Clipboard

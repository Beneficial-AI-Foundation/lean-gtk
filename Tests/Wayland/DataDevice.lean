import LeanGtk.Backend.Wayland.DataDevice
import Tests.Kit.Suite

/-! # The clipboard objects on Wayland, as frames (Plan.md §4.10 B-4, B-7;
docs/wayland-clipboard-plan.md §3, §5.3)

The orders of events are those that `scripts/wl-clip-probe.py` saw on Weston 14.0.2. The table of
objects is the real one. What is compared are requests, orders and packets.
-/

namespace Tests.Wayland.DataDevice
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire LeanGtk.Wayland.DataDevice

private abbrev lim := Limits.default

/-- A connection with its clipboard and what the last step gave. -/
private structure Peer where
  state : DataDevice.State lim := {}
  table : Registry.State lim
  requests : List Request := []
  packets : List ByteArray := []
  order : Option (Order lim) := none

private abbrev Check := Except String

private def lift {α : Type} (x : LeanGtk.Result α) : Check α := x.mapError toString

private def Peer.done (p : Peer) (x : LeanGtk.Result (DataDevice.Output lim)) : Check Peer := do
  let o ← lift x
  return {p with state := o.state,table := o.registry,requests := o.requests,
                 packets := o.packets.toList,order := o.order}

private def need (what : String) (ok : Bool) : Check Unit := if ok then .ok () else .error what

private def frame (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) :
    Check Wire.Frame := do
  let b ← lift (Arguments.encode lim .little ⟨id,op,types⟩ args)
  lift (Frame.decode lim .little b)

/-- One event. `descriptor` must tell the same order in advance. -/
private def Peer.event (p : Peer) (id : UInt32) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Check Peer := do
  let f ← frame id op types args
  need "handles" (handles p.table f)
  let before ← lift (p.state.descriptor p.table f)
  let q ← p.done (p.state.receive p.table f)
  let same := match before,q.order with
    | none,none | some .discard,some .discard => true
    | some (.sink a),some (.sink b) => a.bytes == b.bytes
    | _,_ => false
  need "descriptor" same
  return q

private def Peer.fails (p : Peer) (id : UInt32) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Check Unit := do
  let f ← frame id op types args
  need s!"event {op} of {id} must be an error" !(p.state.receive p.table f).isOk

private def offer (n : UInt32) : UInt32 := 0xff000000 + n

/-- A connection with a seat and a data device of this version. -/
private def connect (version : UInt32) : Check Peer := do
  let (r,_) ← lift (Registry.start lim .little)
  let (r,g) ← lift (r.announce 1 "wl_seat" 7)
  let (r,seat,_) ← lift (r.bindGlobal g "wl_seat" 5 5)
  let (r,_) ← lift (r.announce 2 "wl_data_device_manager" version)
  let p : Peer := {table := r}
  let p ← p.done (p.state.bind p.table)
  need "one bind" (p.requests.length == 1 && p.packets.length == 1)
  p.done (p.state.attach p.table seat)

private def Peer.device (p : Peer) : UInt32 := (p.state.device.map (·.handle.id)).getD 0
private def Peer.source (p : Peer) : UInt32 := (p.state.source.map (·.handle.id)).getD 0

private def Peer.introduce (p : Peer) (id : UInt32) (types : List String) : Check Peer := do
  let mut p ← p.event p.device 0 [.newId] [.newId id]
  for t in types do
    p ← p.event id 0 [.string false] [.string (some t)]
    need "a type asks for nothing" p.requests.isEmpty
  return p

private def Peer.select (p : Peer) (id : UInt32) : Check Peer :=
  p.event p.device 5 [.object true] [.object id]

private def Peer.copy (p : Peer) (text : String) (serial : UInt32) : Check Peer := do
  p.done (p.state.copy p.table (← lift (Clipboard.decode lim text.toUTF8)) serial)

private def Peer.read (p : Peer) (start : Nat := 0) : Check Peer := p.done (p.state.read p.table start)

private def Peer.send (p : Peer) (source : UInt32) (type : String) : Check Peer := do
  let q ← p.event source 1 [.string false,.fd] [.string (some type),.fd 0]
  need "a send asks for nothing" q.requests.isEmpty
  return q

private def Peer.sinks (p : Peer) (text : String) : Bool :=
  match p.order with | some (.sink x) => x.bytes == text.toUTF8 | _ => false
private def Peer.discards (p : Peer) : Bool := match p.order with | some .discard => true | _ => false

/-- The step asked for this type of this offer and for nothing else. -/
private def Peer.asks (p : Peer) (id : UInt32) (type : Readable) (start : Nat := 0) : Bool :=
  (match p.requests with | [.receive h t] => h.id == id && t == type | _ => false) &&
  (match p.order with | some (.fetch n) => n == start | _ => false)

private def Peer.silent (p : Peer) : Bool :=
  p.requests.isEmpty && p.packets.isEmpty && p.order.isNone

/-- The step destroyed exactly these offers. -/
private def Peer.ends (p : Peer) (ids : List UInt32) : Bool :=
  p.requests.map (fun | .destroyOffer h => some h.id | _ => none) == ids.map some

private def utf8 := "text/plain;charset=utf-8"

private def passed (name : String) (x : Check Unit) : IO Nat := do
  match x with
  | .ok () => return 0
  | .error why => expect s!"{name}: {why}" false

/-- `own`: the program copies and is offered its own text; two sends are open at once. -/
private def own : Check Unit := do
  let p ← connect 3
  let p ← p.select 0
  need "no selection" (← p.read).silent
  let p ← p.copy "héllo" 2
  let s := p.source
  let words := [some utf8,some "text/plain",some "UTF8_STRING",some "TEXT",some "STRING"]
  need "seven requests" (p.requests.length == 7 && p.packets.length == 7)
  need "types" ((p.requests.filterMap fun | .offer h t => some (h.id == s,t) | _ => none) ==
    words.filterMap (·.map (true,·)))
  -- wl_data_device.set_selection(source, 2), as bytes.
  let some last := p.packets.getLast? | throw "no packet"
  need "set_selection" (last ==
    ⟨#[p.device.toUInt8,0,0,0,1,0,16,0,s.toUInt8,0,0,0,2,0,0,0]⟩)
  let p ← p.introduce (offer 0) offeredTypes
  let p ← p.select (offer 0)
  let r ← p.read 40
  need "reads its own offer" (r.asks (offer 0) .utf8 40)
  let a ← r.send s utf8
  let b ← a.send s "text/plain"
  need "both sends" (a.sinks "héllo" && b.sinks "héllo")
  need "a type that was not offered" (← b.send s "image/png").discards

/-- The bytes of requests against the numbers of `wayland.xml`. -/
private def bytes : Check Unit := do
  let p ← connect 3
  let packet := fun (id : UInt32) (op : UInt16) types args =>
    lift (Arguments.encode lim .little ⟨id,op,types⟩ args)
  let some m := p.state.manager | throw "no manager"
  let some d := p.state.device | throw "no device"
  let manager := m.handle.id
  need "get_data_device" (p.packets ==
    [← packet manager 1 [.newId,.object false] [.newId d.handle.id,.object d.seat.id]])
  let q ← p.copy "a" 5
  let s := q.source
  let types ← offeredTypes.mapM fun t => packet s 0 [.string false] [.string (some t)]
  need "copy" (q.packets == (← packet manager 0 [.newId] [.newId s]) :: types ++
    [← packet d.handle.id 1 [.object true,.uint] [.object s,.uint 5]])
  let q ← (← q.introduce (offer 0) [utf8]).select (offer 0)
  need "receive" ((← q.read).packets ==
    [← packet (offer 0) 1 [.string false,.fd] [.string (some utf8),.fd 0]])
  need "release" ((← q.done (q.state.release q.table)).packets ==
    [← packet (offer 0) 2 [] [],← packet s 1 [] [],← packet d.handle.id 2 [] []])

/-- `two`: another program copies; `send` comes after `cancelled`; it ends and Weston's copy follows. -/
private def two : Check Unit := do
  let p ← (← connect 3).copy "mine" 2
  let s := p.source
  let p ← p.done (p.state.unfocus p.table)
  need "no offer to leave" p.silent
  let p ← p.event s 2 [] []
  need "destroys the source" (match p.requests with | [.destroySource h] => h.id == s | _ => false)
  need "forgets the text" p.state.source.isNone
  let p ← p.send s utf8
  need "send after cancelled" p.discards
  let p ← p.event s 2 [] []
  need "cancelled twice" p.silent
  -- The keyboard comes back with the offer of the other program, then none, then the kept copy.
  let p ← p.select 0
  let p ← p.introduce (offer 0) [utf8,"text/plain"]
  let p ← p.select (offer 0)
  need "nothing is replaced" p.silent
  let p ← p.select 0
  need "the dead offer goes" (p.ends [offer 0])
  need "nothing to read" (← p.read).silent
  -- The compositor may use the number again.
  let p ← p.introduce (offer 0) [utf8]
  let p ← p.select (offer 0)
  need "reads the copy" ((← p.read).asks (offer 0) .utf8)

/-- `zero`: a serial that is too old is ignored in silence. The offer stays the other program's. -/
private def zero : Check Unit := do
  let p ← (← connect 3).introduce (offer 0) ["text/plain"]
  let p ← p.select (offer 0)
  let p ← p.copy "first" 7
  let old := p.source
  let p ← p.copy "second" 1
  need "the older source goes last" (match p.requests.getLast? with
    | some (.destroySource h) => h.id == old | _ => false)
  need "a new source" (p.source != old && p.source != 0)
  need "still the other text" ((← p.read).asks (offer 0) .plain)
  need "old source" (← p.send old utf8).discards
  need "new source" ((← p.send p.source utf8).sinks "second")

/-- Two copies from one key press have one serial. The living source gets the second text. -/
private def twice : Check Unit := do
  let p ← (← connect 3).copy "first" 7
  let s := p.source
  let early ← p.send s utf8
  let q ← p.copy "second" 7
  need "nothing is sent" q.silent
  need "the same source" (q.source == s && s != 0)
  need "the second text" ((← q.send s utf8).sinks "second" && (← q.send s "STRING").sinks "second")
  need "an order that was given keeps its text" (early.sinks "first")
  -- After `cancelled` there is no source to give the text to.
  let c ← (← q.event s 2 [] []).copy "third" 7
  need "a new source after cancelled" (c.requests.length == 7 && c.source != s)
  need "old and new" ((← c.send s utf8).discards && (← c.send c.source utf8).sinks "third")
  -- Another serial, newer or older, makes a new source and ends the old one.
  for serial in [8,6] do
    let n ← q.copy "fourth" serial
    need "a new source" (n.requests.length == 8 && n.source != s)
    need "the old one ends" (match n.requests.getLast? with
      | some (.destroySource h) => h.id == s | _ => false)
    need "new text" ((← n.send n.source utf8).sinks "fourth" && (← n.send s utf8).discards)
    let m ← n.copy "fifth" serial
    need "the new serial counts" (m.silent && (← m.send n.source utf8).sinks "fifth")

/-- `gone`: the owner has ended and one type is left. Other types are of no use. -/
private def gone : Check Unit := do
  let p ← (← connect 3).introduce (offer 0) [utf8]
  need "one type" ((← (← p.select (offer 0)).read).asks (offer 0) .utf8)
  for (types,want) in [(["STRING","text/plain","UTF8_STRING"],some Readable.utf8String),
      (["TEXT","text/plain"],some .plain),(["text/plain",utf8],some .utf8),
      (["image/png","STRING","TEXT","text/html",""],none),([],none)] do
    let p ← (← connect 3).introduce (offer 0) types
    let p ← (← p.select (offer 0)).read
    need s!"{types}" (match want with | some t => p.asks (offer 0) t | none => p.silent)

/-- The keyboard's enter is not an event of this module, so `selection` may come before it or after it.
Leaving destroys the selection once, and an offer that has no name yet stays. -/
private def focus : Check Unit := do
  let p ← (← connect 3).introduce (offer 0) [utf8]
  let before ← p.select (offer 0)
  need "before the enter" ((← before.read).asks (offer 0) .utf8)
  let left ← before.done (before.state.unfocus before.table)
  need "destroyed" (left.ends [offer 0])
  need "nothing to read" (← left.read).silent
  need "only once" (← left.done (left.state.unfocus left.table)).silent
  let p ← left.introduce (offer 1) ["text/plain"]
  let p ← p.done (p.state.unfocus p.table)
  need "keeps the introduced offer" p.silent
  let after ← p.select (offer 1)
  need "after the enter" ((← after.read).asks (offer 1) .plain)

/-- Ten thousand types cost three bits. -/
private def many : Check Unit := do
  let mut p ← (← connect 3).introduce (offer 0) []
  for i in [:10000] do
    p ← p.event (offer 0) 0 [.string false] [.string (some s!"application/x-{i}")]
  need "no type" (p.state.introduced.any fun o => o.best.isNone)
  p ← p.event (offer 0) 0 [.string false] [.string (some "UTF8_STRING")]
  need "one offer" (p.state.offers.length == 1)
  need "the last one counts" ((← (← p.select (offer 0)).read).asks (offer 0) .utf8String)

private def Peer.enter (p : Peer) (id : UInt32) : Check Peer :=
  p.event p.device 1 [.uint,.object false,.fixed,.fixed,.object true]
    [.uint 9,.object 5,.fixed 256,.fixed 512,.object id]

/-- A drag enters, moves and leaves. Nothing is accepted and the selection stays. -/
private def drag : Check Unit := do
  let p ← (← connect 3).introduce (offer 0) [utf8]
  let p ← p.select (offer 0)
  let p ← p.introduce (offer 1) ["text/uri-list",utf8]
  let p ← p.event (offer 1) 1 [.uint] [.uint 1]
  let p ← p.enter (offer 1)
  need "enter is silent" (p.silent && p.state.drag.isSome && p.state.introduced.isNone)
  let p ← p.event p.device 3 [.uint,.fixed,.fixed] [.uint 1,.fixed 1,.fixed (-1)]
  need "motion is silent" p.silent
  let p ← p.event (offer 1) 2 [.uint] [.uint 0]
  need "action is silent" p.silent
  let left ← p.event p.device 2 [] []
  need "leave" (left.ends [offer 1])
  need "late event" (← left.event (offer 1) 2 [.uint] [.uint 0]).silent
  need "leave twice" (← left.event left.device 2 [] []).silent
  need "drop" ((← p.event p.device 4 [] []).ends [offer 1])
  need "enter without an offer" ((← p.enter 0).ends [offer 1])
  need "selection" ((← left.read).asks (offer 0) .utf8)

/-- Offers that take each other's place, and names that were not introduced. -/
private def places : Check Unit := do
  let p ← (← connect 3).introduce (offer 0) [utf8]
  let q ← p.introduce (offer 1) []
  need "one is waiting" (q.state.offers.map (·.handle.id) == [offer 1])
  let again ← p.event p.device 0 [.newId] [.newId (offer 1)]
  need "the unnamed one goes" (again.ends [offer 0])
  q.fails q.device 5 [.object true] [.object (offer 0)]
  let s ← q.select (offer 1)
  s.fails s.device 5 [.object true] [.object (offer 1)]
  s.fails s.device 5 [.object true] [.object 3]
  s.fails s.device 1 [.uint,.object false,.fixed,.fixed,.object true]
    [.uint 1,.object 5,.fixed 0,.fixed 0,.object (offer 1)]
  -- A number in use, one out of turn, and one of the client's range.
  for id in [offer 1,offer 7,9] do s.fails s.device 0 [.newId] [.newId id]
  -- Senders that are not ours.
  s.fails 2 0 [] []
  s.fails 77 0 [] []
  for id in [s.device,offer 1] do need "unknown opcode" (← s.event id 99 [] []).silent

/-- Versions 1 to 3: the device is released from version 2 on. A newer global is bound as version 3. -/
private def versions : Check Unit := do
  for v in [1,2,3,9] do
    let p ← connect v
    let some d := p.state.device | throw "no device"
    let agreed : UInt32 := min v 3
    need "device version" (d.version == agreed &&
      (p.table.resolve d.handle).any (·.version == agreed))
    let p ← p.copy "text" 4
    let s := p.source
    need "source version" (p.state.source.any fun s =>
      (p.table.resolve s.handle).any (·.version == agreed))
    let p ← (← p.introduce (offer 0) [utf8]).select (offer 0)
    let p ← (← p.introduce (offer 1) [utf8]).enter (offer 1)
    let p ← p.introduce (offer 2) [utf8]
    need "offer version" (p.state.offers.all fun o =>
      (p.table.resolve o.handle).any (·.version == agreed))
    let seat := d.seat
    let q ← p.done (p.state.release p.table)
    let tail := q.requests.drop 3
    need "offers go first"
      (({q with requests := q.requests.take 3} : Peer).ends [offer 2,offer 0,offer 1])
    need "source, then device" (match tail with
      | [.destroySource a] => a.id == s && v == 1
      | [.destroySource a,.releaseDevice b] => a.id == s && b == d.handle && v != 1
      | _ => false)
    need "nothing is left" (q.state.offers.isEmpty && q.state.source.isNone && q.state.device.isNone)
    need "released twice" (← q.done (q.state.release q.table)).silent
    -- What was on its way to the old device.
    let late ← q.event d.handle.id 0 [.newId] [.newId (offer 3)]
    need "a late offer goes at once" (late.ends [offer 3] && late.state.offers.isEmpty)
    let late ← late.event (offer 3) 0 [.string false] [.string (some utf8)]
    let late ← late.event d.handle.id 5 [.object true] [.object (offer 3)]
    need "late selection" late.silent
    need "late send" (← late.send s utf8).discards
    need "no copy without a device" !(late.copy "x" 1).isOk
    -- A new seat gets a new device from the same manager.
    let p ← late.done (late.state.attach late.table seat)
    need "a new device" (p.device != 0 && p.device != d.handle.id && p.requests.length == 1)
    let p ← (← p.introduce (offer 4) [utf8]).select (offer 4)
    need "which works" ((← p.read).asks (offer 4) .utf8)
  let (r,_) ← lift (Registry.start lim .little)
  let p : Peer := {table := r}
  need "without the global" (← p.done (p.state.bind p.table)).silent

/-- Every message cut short at every word, and one word too long. -/
private def short : Check Unit := do
  let p ← (← connect 3).copy "text" 2
  let p ← p.introduce (offer 0) []
  let events : List (UInt32 × UInt16 × List ArgType × List Arg) := [
    (p.device,0,[.newId],[.newId (offer 1)]),
    (p.device,1,[.uint,.object false,.fixed,.fixed,.object true],
      [.uint 9,.object 5,.fixed 0,.fixed 0,.object (offer 0)]),
    (p.device,2,[],[]),
    (p.device,3,[.uint,.fixed,.fixed],[.uint 1,.fixed 1,.fixed 1]),
    (p.device,4,[],[]),
    (p.device,5,[.object true],[.object (offer 0)]),
    (offer 0,0,[.string false],[.string (some utf8)]),
    (offer 0,1,[.uint],[.uint 1]),
    (offer 0,2,[.uint],[.uint 1]),
    (p.source,0,[.string true],[.string (some utf8)]),
    (p.source,0,[.string true],[.string none]),
    (p.source,1,[.string false,.fd],[.string (some utf8),.fd 0]),
    (p.source,2,[],[]),
    (p.source,3,[],[]),
    (p.source,4,[],[]),
    (p.source,5,[.uint],[.uint 1])]
  for (id,op,types,args) in events do
    let f ← frame id op types args
    let o := p.state.receive p.table f
    need s!"{op} of {id}" o.isOk
    need s!"order of {op} of {id}" ((o.toOption.any (·.order.isSome)) == (id == p.source && op == 1))
    for n in [:f.body.size] do
      need s!"{op} of {id} with {n} bytes"
        !(p.state.receive p.table {f with body := f.body.extract 0 n}).isOk
    need s!"{op} of {id} too long"
      !(p.state.receive p.table {f with body := f.body ++ ⟨#[0,0,0,0]⟩}).isOk
  -- A null string, a null surface and text that is not UTF-8.
  p.fails (offer 0) 0 [.string true] [.string none]
  p.fails p.source 1 [.string true,.fd] [.string none,.fd 0]
  p.fails p.device 1 [.uint,.object true,.fixed,.fixed,.object true]
    [.uint 9,.object 0,.fixed 0,.fixed 0,.object (offer 0)]
  need "invalid UTF-8" !(p.state.receive p.table ⟨offer 0,0,⟨#[2,0,0,0,255,0,0,0]⟩⟩).isOk

/-- The clipboard objects, driven by frames. -/
def suite : Suite where
  name := "wayland.datadevice"
  run := do
    let mut n := 0
    for (name,check) in [("own",own),("bytes",bytes),("two",two),("zero",zero),("one serial",twice),("gone",gone),("focus",focus),
        ("10,000 types",many),("drag",drag),("places",places),("versions",versions),
        ("cut short",short)] do
      n := n + (← passed name check)
    return n

end Tests.Wayland.DataDevice

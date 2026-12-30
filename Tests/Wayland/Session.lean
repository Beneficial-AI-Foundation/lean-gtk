import LeanGtk.Backend.Wayland.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite
import Tests.Wayland.Seat
import LeanGtk.Backend.Wayland.Loop

/-! # The clipboard in a session, as frames (Plan.md §4.10 B-4, B-6;
docs/wayland-clipboard-plan.md §5.6)

A small compositor reads every request of a `Session`. It knows which objects are alive and writes what
concerns the seat and the clipboard into a log. A request to a dead object, or one that names a dead
object, fails the test.
-/

namespace Tests.Wayland.Session
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire

private def lim := {Limits.default with eventQueue := 128,displayReply := 4096}
private abbrev S := LeanGtk.Wayland.Session lim
private abbrev Check := Except String

private def lift {α : Type} (x : LeanGtk.Result α) : Check α := x.mapError toString
private def need (what : String) (ok : Bool) : Check Unit := if ok then .ok () else .error what

private def manager := "wl_data_device_manager"
private def utf8 := "text/plain;charset=utf-8"

private structure Peer where
  session : S
  things : List (UInt32 × String) := [(1,"wl_display")]
  log : List String := []
  /-- Numbers of destroyed objects that the compositor has not given back yet. -/
  dead : List UInt32 := []

private def Peer.id (p : Peer) (iface : String) : Check UInt32 :=
  match p.things.find? (·.2 == iface) with
  | some x => .ok x.1
  | none => .error s!"no {iface}"

private def Peer.request (p : Peer) (f : Wire.Frame) : Check Peer := do
  let some iface := p.things.lookup f.objectId | throw s!"request to a dead object {f.objectId}"
  let args := fun types => lift (Arguments.unpack lim .little ⟨f.objectId,f.opcode,types⟩ f)
  let create := fun id name => {p with things := (id,name) :: p.things}
  let say := fun (p : Peer) line => {p with log := p.log ++ [line]}
  let alive := fun id name => need s!"{id} is no living {name}" (p.things.lookup id == some name)
  match iface,f.opcode with
  | "wl_display",0 =>
    let [.newId id] ← args [.newId] | throw "sync"
    return create id "sync"
  | "wl_display",1 =>
    let [.newId id] ← args [.newId] | throw "registry"
    return create id "wl_registry"
  | "wl_registry",0 =>
    let [.uint _,.dynamicId name version id] ← args [.uint,.dynamicId] | throw "bind"
    return if name == manager || name == "wl_seat" then say (create id name) s!"bind {name} {version}"
      else create id name
  | "wl_compositor",0 =>
    let [.newId id] ← args [.newId] | throw "surface"
    return create id "wl_surface"
  | "xdg_wm_base",2 =>
    let [.newId id,.object _] ← args [.newId,.object false] | throw "shell"
    return create id "xdg_surface"
  | "xdg_surface",1 =>
    let [.newId id] ← args [.newId] | throw "role"
    return create id "xdg_toplevel"
  | "wl_seat",0 =>
    let [.newId id] ← args [.newId] | throw "pointer"
    return create id "wl_pointer"
  | "wl_seat",1 =>
    let [.newId id] ← args [.newId] | throw "keyboard"
    return create id "wl_keyboard"
  | "wl_data_device_manager",0 =>
    let [.newId id] ← args [.newId] | throw "source"
    return say (create id "wl_data_source") "source"
  | "wl_data_device_manager",1 =>
    let [.newId id,.object seat] ← args [.newId,.object false] | throw "device"
    alive seat "wl_seat"
    return say (create id "wl_data_device") "device"
  | "wl_data_source",0 =>
    let [.string (some type)] ← args [.string false] | throw "type"
    return if type == utf8 then say p "type" else p
  | "wl_data_device",1 =>
    let [.object source,.uint serial] ← args [.object true,.uint] | throw "selection"
    alive source "wl_data_source"
    return say p s!"selection {serial}"
  | "wl_data_offer",1 =>
    let [.string (some type),.fd 0] ← args [.string false,.fd] | throw "receive"
    return say p s!"receive {type}"
  | "wl_seat",3 | "wl_pointer",1 | "wl_keyboard",0 | "wl_data_source",1 | "wl_data_offer",2
  | "wl_data_device",2 | "xdg_toplevel",0 | "xdg_surface",0 | "wl_surface",0 | "xdg_wm_base",0 =>
    let [] ← args [] | throw "destroy"
    let p := {p with things := p.things.filter (·.1 != f.objectId)}
    let p := if f.objectId < 0xff000000 then {p with dead := f.objectId :: p.dead} else p
    return say p s!"destroy {iface}"
  | "wl_surface",6 | "xdg_surface",4 | "xdg_toplevel",2 | "xdg_toplevel",3 => return p
  | _,_ => throw s!"unexpected request {f.opcode} to {iface}"

/-- Take a new state of the session with its output. The log starts again. -/
private def Peer.take (p : Peer) (session : S) : Check Peer := do
  let mut p := {p with session := session.clear,log := []}
  let mut start := 0
  for _ in [:100] do
    if start == session.display.size then return p
    let .ok (.done f next) := Frame.scan lim .little session.display start | throw "broken request"
    p ← p.request f
    start := next
  throw "too many requests"

private def frame (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) :
    Check Wire.Frame := do
  lift (Frame.decode lim .little (← lift (Arguments.encode lim .little ⟨id,op,types⟩ args)))

private def Peer.give (p : Peer) (id : UInt32) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Check Peer := do
  p.take (← lift (p.session.receive "Test" "test" (← frame id op types args)))

private def Peer.fails (p : Peer) (id : UInt32) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Check Unit := do
  let f ← frame id op types args
  need s!"event {op} of {id} must be an error" !(p.session.receive "Test" "test" f).isOk

private def Peer.event (p : Peer) (iface : String) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Check Peer := do p.give (← p.id iface) op types args

/-- The compositor gives the numbers of destroyed objects back. -/
private def Peer.free (p : Peer) : Check Peer := do
  let mut q := {p with dead := []}
  for id in p.dead do q ← q.give 1 1 [.uint] [.uint id]
  return q

private def Peer.announce (p : Peer) (name : UInt32) (iface : String) (version : UInt32) :=
  p.give 2 0 [.uint,.string false,.uint] [.uint name,.string (some iface),.uint version]
private def Peer.withdraw (p : Peer) (name : UInt32) := p.give 2 1 [.uint] [.uint name]

private def Peer.expects (p : Peer) (what : String) (want : List String) : Check Unit :=
  need s!"{what}: {repr p.log}" (p.log == want)

/-- A window on a compositor with these globals as well. Their names count from 10. -/
private def connect (extra : List (String × UInt32)) : Check Peer := do
  let s ← lift (LeanGtk.Wayland.Session.start lim .little 32 32)
  let mut p ← Peer.take {session := s} s
  let globals := [("wl_compositor",6),("xdg_wm_base",6),("wl_shm",1)] ++ extra
  for ((iface,version),i) in globals.zipIdx do p ← p.announce (i+7).toUInt32 iface version
  p ← p.event "sync" 0 [.uint] [.uint 0]
  let log := p.log
  p ← p.event "xdg_surface" 0 [.uint] [.uint 50]
  return {p with log}

private def Peer.capabilities (p : Peer) (mask : UInt32) := p.event "wl_seat" 0 [.uint] [.uint mask]
private def Peer.focus (p : Peer) (serial : UInt32) : Check Peer := do
  p.event "wl_keyboard" 1 [.uint,.object false,.array]
    [.uint serial,.object (← p.id "wl_surface"),.array {}]
private def Peer.leave (p : Peer) (serial : UInt32) : Check Peer := do
  p.event "wl_keyboard" 2 [.uint,.object false] [.uint serial,.object (← p.id "wl_surface")]
private def Peer.key (p : Peer) (serial : UInt32) (value : UInt32 := 1) :=
  p.event "wl_keyboard" 3 [.uint,.uint,.uint,.uint] [.uint serial,.uint 9,.uint 30,.uint value]
private def Peer.button (p : Peer) (serial code : UInt32) :=
  p.event "wl_pointer" 3 [.uint,.uint,.uint,.uint] [.uint serial,.uint 9,.uint code,.uint 1]

private def offer (n : UInt32) : UInt32 := 0xff000000 + n

/-- The compositor offers a text of another program. -/
private def Peer.select (p : Peer) (id : UInt32) : Check Peer := do
  let p ← p.event "wl_data_device" 0 [.newId] [.newId id]
  let p := {p with things := (id,"wl_data_offer") :: p.things}
  let p ← p.give id 0 [.string false] [.string (some utf8)]
  p.event "wl_data_device" 5 [.object true] [.object id]

private def Peer.copy (p : Peer) (text : String) : Check Peer := do
  match ← lift (p.session.copy (← lift (Clipboard.decode lim text.toUTF8))) with
  | .done s => p.take s
  | .refused why => throw s!"refused: {why}"

/-- The copy is refused, which is a value. -/
private def Peer.cannotCopy (p : Peer) (what : String) : Check Unit := do
  match ← lift (p.session.copy (← lift (Clipboard.decode lim "x".toUTF8))) with
  | .done _ => throw s!"{what}: a copy"
  | .refused _ => return

/-- Read, and check the place of the pipe. -/
private def Peer.read (p : Peer) : Check Peer := do
  match ← lift p.session.read with
  | .refused why => throw s!"refused: {why}"
  | .done s =>
    let [.receive n] := s.operations.toList.drop p.session.operations.size | throw "no operation"
    let .ok (.done f stop) := Frame.scan lim .little s.display n | throw "no request at the offset"
    need "the pipe goes with its request"
      (p.things.lookup f.objectId == some "wl_data_offer" && f.opcode == 1 && stop == s.display.size)
    p.take s

private def Peer.cannotRead (p : Peer) (what : String) : Check Unit := do
  match ← lift p.session.read with
  | .done _ => throw s!"{what}: a read"
  | .refused _ => return

private inductive Need where
  | keymap (size : Nat) | sink (text : ByteArray) | discard | nothing
  deriving BEq

private def Peer.asks (p : Peer) (f : Wire.Frame) : Check Need := do
  match ← lift (p.session.ancillary f) with
  | some (.keymap n) =>
    need "keymapSize" ((← lift (p.session.keymapSize f)) == some n)
    return .keymap n
  | other =>
    need "no keymap" (← lift (p.session.keymapSize f)).isNone
    return match other with | some (.sink x) => .sink x.bytes | some .discard => .discard | _ => .nothing

/-- A `send`: what its descriptor is for, and then the frame. -/
private def Peer.send (p : Peer) (source : UInt32) : Check (Peer × Need) := do
  let f ← frame source 1 [.string false,.fd] [.string (some utf8),.fd 0]
  let what ← p.asks f
  let q ← p.take (← lift (p.session.receive "Test" "test" f))
  q.expects "a send" []
  return (q,what)

private def ready (version : UInt32 := 3) : Check Peer := do
  (← connect [("wl_seat",9),(manager,version)]).capabilities 3

private def made (version : UInt32) := ["bind wl_seat 5",s!"bind {manager} {min version 3}","device"]
private def copied (serial : UInt32) := ["source","type",s!"selection {serial}"]
private def shell :=
  ["destroy xdg_toplevel","destroy xdg_surface","destroy wl_surface","destroy xdg_wm_base"]

private def Peer.finish (p : Peer) : Check Peer := do p.take (← lift p.session.finish)

/-- With versions 1 to 9 of the global, and the orderly close with everything that can live. -/
private def versions : Check Unit := do
  for v in [1,2,3,4,5,6,7,8,9] do
    let p ← connect [("wl_seat",9),(manager,v)]
    p.expects s!"version {v}" (made v)
    let device := if v == 1 then [] else ["destroy wl_data_device"]
    (← p.finish).expects s!"close {v}" (device ++ ["destroy wl_seat"] ++ shell)
    let p ← (← (← p.capabilities 3).focus 4).select (offer 0)
    let p ← p.copy "text"
    p.expects "copy" (copied 4)
    let q ← p.finish
    q.expects s!"close {v} with a text" (["destroy wl_data_offer","destroy wl_data_source"] ++ device ++
      ["destroy wl_pointer","destroy wl_keyboard","destroy wl_seat"] ++ shell)
    need "only the manager is left" (q.session.clipboard.device.isNone &&
      q.session.clipboard.source.isNone && q.session.clipboard.offers.isEmpty)
    let left := if v == 1 then ["wl_data_device",manager] else [manager]
    need "nothing else lives"
      ((q.things.map (·.2)).filter (·.startsWith "wl_data") == left)

/-- Without the global nothing changes. A late one is bound, and a second one is not. -/
private def without : Check Unit := do
  let p ← connect [("wl_seat",9)]
  p.expects "no global" ["bind wl_seat 5"]
  let p ← (← p.capabilities 3).focus 4
  p.cannotCopy "no global"
  p.cannotRead "no global"
  -- A number of the compositor that nobody can have made.
  p.fails (offer 0) 0 [.string false] [.string (some utf8)]
  let p ← p.announce 30 manager 2
  p.expects "a late global" ((made 2).drop 1)
  (← p.announce 31 manager 3).expects "a second one" []
  (← p.copy "text").expects "the serial from before" (copied 4)
  let p ← p.withdraw 30
  p.expects "the global goes, its objects stay" []
  (← p.copy "text").expects "and work" (copied 4)
  (← (← connect [("wl_seat",9)]).finish).expects "close" ("destroy wl_seat" :: shell)

/-- Without a seat there is no device. The compositor gets one later. -/
private def seatless : Check Unit := do
  let p ← connect [(manager,3)]
  p.expects "no seat" []
  p.cannotCopy "no seat"
  p.cannotRead "no seat"
  (← p.finish).expects "close" shell
  let p ← p.announce 40 "wl_seat" 4
  p.expects "a seat that is too old" []
  let p ← p.announce 41 "wl_seat" 5
  p.expects "a seat" (made 3)
  let p ← p.capabilities 3
  p.cannotCopy "no input yet"
  (← (← p.key 6).copy "text").expects "copy" (copied 6)

/-- The seat is withdrawn with everything that can live, and there is a new one, at once or later. -/
private def replaced : Check Unit := do
  for early in [true,false] do
    for freed in [true,false] do
      let p ← (← (← ready).focus 4).select (offer 0)
      let p ← p.copy "first"
      let device ← p.id "wl_data_device"
      let source ← p.id "wl_data_source"
      let p ← if early then p.announce 40 "wl_seat" 9 else pure p
      p.expects "one seat only" (if early then [] else copied 4)
      let p ← p.withdraw 10
      let gone := ["destroy wl_data_offer","destroy wl_data_source","destroy wl_data_device",
        "destroy wl_pointer","destroy wl_keyboard","destroy wl_seat"]
      let new := ["bind wl_seat 5","device"]
      p.expects "the seat goes last" (gone ++ if early then new else [])
      p.cannotCopy "the serial went with the seat"
      p.cannotRead "no text"
      -- What was on its way. The number of the late offer is used up.
      let p := {p with things := (offer 1,"wl_data_offer") :: p.things}
      let p ← p.give device 0 [.newId] [.newId (offer 1)]
      p.expects "a late offer" ["destroy wl_data_offer"]
      let p ← p.give (offer 1) 0 [.string false] [.string (some utf8)]
      let (p,what) ← p.send source
      need "a late send" (what == .discard)
      let p ← if freed then p.free else pure p
      let p ← if early then pure p else p.announce 40 "wl_seat" 9
      if !early then p.expects "a new seat" new
      let p ← p.capabilities 3
      p.cannotCopy "no input yet"
      let p ← (← p.focus 2).select (offer 2)
      (← p.read).expects "read" [s!"receive {utf8}"]
      (← p.copy "second").expects "copy" (copied 2)

/-- The selection comes before or after the keyboard and goes with it. -/
private def focus : Check Unit := do
  let before ← (← (← ready).select (offer 0)).focus 4
  let after ← (← (← ready).focus 4).select (offer 0)
  for p in [before,after] do
    p.expects "nothing to ask" []
    (← p.read).expects "read" [s!"receive {utf8}"]
    let left ← p.leave 5
    left.expects "leave" ["destroy wl_data_offer"]
    left.cannotRead "after leave"
    -- An event that was on its way to the offer.
    let left ← left.give (offer 0) 0 [.string false] [.string (some "text/plain")]
    left.expects "a late event" []
    (← left.leave 5).expects "leave twice" []
    let back ← (← left.focus 8).select (offer 0)
    (← back.read).expects "the keyboard comes back" [s!"receive {utf8}"]
    -- The keyboard is unplugged.
    (← p.capabilities 1).expects "no keyboard" ["destroy wl_keyboard","destroy wl_data_offer"]
    (← p.capabilities 2).expects "no pointer" ["destroy wl_pointer"]
  -- A window that is not shown yet has no focus here, but the compositor says `leave` all the same.
  let p ← (← ready).select (offer 0)
  (← p.leave 5).expects "leave without focus" ["destroy wl_data_offer"]

/-- The last key, button or keyboard-enter counts, also when serials wrap. -/
private def serials : Check Unit := do
  let p ← ready
  p.cannotCopy "no input"
  let p ← p.event "wl_pointer" 0 [.uint,.object false,.fixed,.fixed]
    [.uint 1,.object (← p.id "wl_surface"),.fixed 0,.fixed 0]
  p.cannotCopy "the pointer's enter does not count"
  let copies := fun (p : Peer) what serial => do
    need s!"{what}: serial" ((p.session.seat.bind (·.serial)) == some serial)
    (← p.copy "text").expects what (copied serial)
  let p ← p.focus 0xfffffffe
  copies p "enter" 0xfffffffe
  let p ← p.key 0xffffffff
  copies p "key" 0xffffffff
  let p ← p.button 0 0x110
  copies p "a button after the wrap" 0
  let p ← p.key 3 0
  copies p "a key that goes up" 3
  copies (← p.button 7 0xffff) "a button that means nothing here" 7
  let p ← p.event "wl_keyboard" 4 [.uint,.uint,.uint,.uint,.uint]
    [.uint 11,.uint 0,.uint 0,.uint 0,.uint 0]
  let p ← p.event "wl_pointer" 1 [.uint,.object false] [.uint 12,.object (← p.id "wl_surface")]
  let p ← p.leave 13
  copies p "modifiers and leaves do not count" 3
  let p ← p.focus 2
  copies p "a smaller number that came later" 2
  copies (← p.capabilities 0) "the devices are gone" 2
  p.fails (← p.id "wl_keyboard") 3 [.uint] [.uint 9]

/-- Two copies with one serial, and what the compositor asks the source. -/
private def sends : Check Unit := do
  let p ← (← ready).focus 4
  let p ← p.copy "first"
  let old ← p.id "wl_data_source"
  let p ← p.copy "second"
  p.expects "the same serial" []
  let (p,what) ← p.send old
  need "the newer text" (what == .sink "second".toUTF8)
  let (p,what) ← p.send old
  need "twice" (what == .sink "second".toUTF8)
  let p ← (← p.key 5).copy "third"
  p.expects "another serial" (copied 5 ++ ["destroy wl_data_source"])
  let source ← p.id "wl_data_source"
  let (p,what) ← p.send old
  need "the older source" (what == .discard)
  let p ← p.event "wl_data_source" 2 [] []
  p.expects "cancelled" ["destroy wl_data_source"]
  let (p,what) ← p.send source
  need "after cancelled" (what == .discard)
  let p ← p.free
  need "after delete_id nobody may speak for it" !(p.session.ancillary
    (← frame source 1 [.string false,.fd] [.string (some utf8),.fd 0])).isOk
  p.fails source 1 [.string false,.fd] [.string (some utf8),.fd 0]
  -- A keymap still is one, also for a keyboard that is gone.
  let map ← frame (← p.id "wl_keyboard") 0 [.uint,.fd,.uint] [.uint 0,.fd 0,.uint 3]
  need "keymap" ((← p.asks map) == .keymap 3)
  need "with its bytes" (p.session.receive "Test" "test" map (some ⟨#[1,2,3]⟩)).isOk
  need "not without" !(p.session.receive "Test" "test" map).isOk
  let q ← p.capabilities 0
  need "a late keymap" ((← q.asks map) == .keymap 3)
  let key ← frame (← p.id "wl_keyboard") 3 [.uint,.uint,.uint,.uint] [.uint 9,.uint 9,.uint 30,.uint 1]
  need "a key needs none" ((← p.asks key) == .nothing)

/-- A read and a copy in one turn: the pipe goes with the right byte. `Peer.read` checks it. -/
private def together : Check Unit := do
  let p ← (← (← ready).focus 4).select (offer 0)
  let .done s ← lift (p.session.copy (← lift (Clipboard.decode lim "x".toUTF8))) | throw "copy"
  need "bytes before the read" (s.display.size > 0)
  let q ← ({p with session := s} : Peer).read
  q.expects "both" (copied 4 ++ [s!"receive {utf8}"])
  let p ← p.event "wl_data_device" 5 [.object true] [.object 0]
  p.expects "no selection" ["destroy wl_data_offer"]
  p.cannotRead "no selection"

private def program : Program Nat Nat Nat Nat where
  init := (0,[])
  update m n := (n+m,[])
  scene n := Window "Test" (Text (toString n))

/-- The backend never takes the descriptor of a `send` for a keymap. Without `Config.clipboard` it makes no
source, so such a frame has no sender, and the connection ends. -/
private def backend (fonts : LayoutFonts lim) : Check Unit := do
  let packet := fun (id : UInt32) (op : UInt16) types args =>
    lift (Arguments.encode lim .little ⟨id,op,types⟩ args)
  let mut bytes := ByteArray.empty
  for ((iface,version),i) in
      [("wl_compositor",6),("xdg_wm_base",6),("wl_shm",1),("wl_seat",9),(manager,3)].zipIdx do
    bytes := bytes ++ (← packet 2 0 [.uint,.string false,.uint]
      [.uint (i+1).toUInt32,.string (some iface),.uint version])
  bytes := bytes ++ (← packet 3 0 [.uint] [.uint 0])
  let (s,_) ← lift (Backend.start program {fonts,width := 32,height := 32})
  let mut (s,out) ← lift (Backend.step s (.display bytes))
  for _ in [:20] do if out.more then (s,out) ← lift (Backend.step s .pump)
  let some d := s.session.clipboard.device | throw "no device"
  for id in [d.handle.id + 1,99] do
    let send ← packet id 1 [.string false,.fd] [.string (some utf8),.fd 0]
    match Backend.step s (.display send) with
    | .ok (t,_) => throw s!"accepted, keymap {t.keymapBytes}"
    | .error e => need s!"{e}" ((toString e).endsWith "unknown sender")

/-! ## Bytes for the seat, through the backend and the loop (docs/readers-wayland.md)

The stream is written by hand, without the library's encoder. The compositor gives no numbers back, so the seat
is 7, the window is 8 to 10, the pointer 11 and the keyboard 12. -/

namespace Raw
open Tests.Wayland.Seat (word wire)

/-- A program that says each key and each change of the focus. -/
private def program : Program Nat String String Nat where
  init := (0,[])
  update what n := (n,[.app what])
  scene _ := Window "Test" (Text "x")
  subscriptions _ := [
    .rawKeys fun k => s!"{if k.down then "down" else "up"} {k.physical}{if k.modifiers.shift then " shifted" else ""}",
    .windowEvents fun e => match e with
      | .focus on => if on then "focus" else "blur"
      | _ => "other"]

/-- The compositor has this global. A string has its length with the zero, and is filled up to whole words. -/
private def global (name : Nat) (iface : String) (version : Nat) : ByteArray :=
  let text := iface.toUTF8.data.toList ++ [0]
  let text := text ++ List.replicate ((4 - text.length % 4) % 4) 0
  let size := 8 + 4 + 4 + text.length + 4
  (([2,size*65536,name,iface.utf8ByteSize+1].flatMap (word false)) ++ text ++ word false version).toByteArray

/-- Four globals, the end of the list, the devices of the seat and the size of the window. -/
private def opening : ByteArray :=
  global 41 "wl_compositor" 6 ++ global 42 "xdg_wm_base" 6 ++ global 43 "wl_shm" 1 ++ global 44 "wl_seat" 9 ++
    wire false 3 0 [100]

private def devices : ByteArray := wire false 6 0 [0] ++ wire false 7 0 [3] ++ wire false 9 0 [27]

/-- One key, 30, and shift. -/
private def file (key : String := "a,A") : ByteArray :=
  s!"xkb_keymap\{xkb_keycodes\{<A>=38;};xkb_symbols\{key <A>\{[{key}]};};};\x00".toUTF8

private def header (size : Nat) (format : Nat := 1) : ByteArray := wire false 12 0 [format,size]

private abbrev B := LeanGtk.Wayland.Backend.State Nat String String Nat lim

/-- One input and all that follows from it. -/
private def drain (input : LeanGtk.Result (B × LeanGtk.Backend.Output String String)) :
    LeanGtk.Result (B × List Event) := do
  let mut events := []
  let mut (s,out) ← (input : LeanGtk.Result (B × LeanGtk.Backend.Output String String))
  for _ in [:200] do
    for o in out.outputs do events := events ++ o.events
    if !out.more then return (s,events)
    (s,out) ← Backend.step s .pump
  let _ := s
  throw (.protocol "test" "never idle")

private def feed (s : B) (bytes : ByteArray) : LeanGtk.Result (B × List Event) := drain (Backend.step s (.display bytes))
private def give (s : B) (bytes : ByteArray) : LeanGtk.Result (B × List Event) := drain (Backend.keymap s bytes)

/-- A window with both devices that waits for the descriptor of a keymap. -/
private def waiting (fonts : LayoutFonts lim) (size : Nat := file.size) (format : Nat := 1)
    (asks : String → Bool := fun _ => false) : LeanGtk.Result B := do
  let (s,_) ← Backend.start program {fonts,width := 32,height := 32} (asks := asks)
  let (s,_) ← feed s opening
  let (s,_) ← feed s devices
  return (← feed s (header size format)).1

/-- One message for each kind of event of the two devices and the seat, and what the program gets of it. A pointer
event waits for the end of its group. -/
private def story : List (ByteArray × List RawEvent) :=
  let at_ : Point := ⟨⟨128⟩,⟨192⟩⟩
  let to : Point := ⟨⟨256⟩,⟨192⟩⟩
  let shift : Modifiers := {shift := true}
  [(wire false 12 1 [5,8,0],[.window (.focus true)]),
   (wire false 11 0 [6,8,512,768],[]), (wire false 11 5 [],[.pointer ⟨.enter,at_,{},none⟩]),
   (wire false 11 2 [1000,1024,768],[]), (wire false 11 5 [],[.pointer ⟨.move,to,{},some 1000⟩]),
   (wire false 12 4 [7,1,0,0,0],[]),
   (wire false 11 3 [8,1001,0x110,1],[]), (wire false 11 5 [],[.pointer ⟨.down 1,to,shift,some 1001⟩]),
   (wire false 11 3 [9,1002,0x110,0],[]), (wire false 11 5 [],[.pointer ⟨.up 1,to,shift,some 1002⟩]),
   (wire false 11 6 [0],[]), (wire false 11 8 [0,1],[]), (wire false 11 4 [1003,0,2560],[]), (wire false 11 7 [1003,0],[]),
   (wire false 11 5 [],[.scroll ⟨to,⟨⟨0⟩,⟨640⟩⟩,shift,true⟩]),
   (wire false 12 3 [10,1004,30,1],[.key ⟨30,.character 'A',true,shift,false,.plain⟩,.text (.commit "A")]),
   (wire false 12 3 [11,1005,30,0],[.key ⟨30,.character 'A',false,shift,false,.plain⟩]),
   (wire false 12 5 [25,600],[]), (wire false 7 1 [6,0x74616573,0x30],[]),
   (wire false 11 1 [12,8],[]), (wire false 11 5 [],[.pointer ⟨.leave,to,{},none⟩]),
   (wire false 12 2 [13,8],[.window (.focus false)])]

/-- The story in one piece, and then in two, cut at every byte. After the first piece the program has got what the
whole messages in it say, and the backend waits with the rest. -/
private def pieces (fonts : LayoutFonts lim) : Check Unit := do
  let s ← lift (waiting fonts)
  need "the descriptor" (s.keymapBytes == some file.size)
  let (s,_) ← lift (give s file)
  let whole := story.foldl (fun b x => b ++ x.1) .empty
  let told := fun n => Id.run do
    let mut (size,events) := (0,([] : List RawEvent))
    for (b,e) in story do
      if size + b.size ≤ n then (size,events) := (size+b.size,events ++ e) else return (size,events)
    return (size,events)
  let plain := fun (es : List Event) => es.filterMap fun e => match e.raw with
    | .window (.resized _) | .window .expose => none
    | raw => some raw
  let (_,events) ← lift (feed s whole)
  need s!"the whole story: {repr (plain events)}" (plain events == (told whole.size).2 && events.all (!·.synthetic))
  for n in [:whole.size+1] do
    let (size,want) := told n
    let (t,first) ← lift (feed s (whole.extract 0 n))
    let (rest,place) := t.unread
    need s!"cut at {n}: {repr (plain first)}" (plain first == want)
    need s!"cut at {n}: what waits" (t.settled && t.halted.isNone && rest.extract place rest.size == whole.extract size n)
    let (t,second) ← lift (feed t (whole.extract n whole.size))
    need s!"cut at {n}: the rest" (plain (first ++ second) == (told whole.size).2 && t.unread.2 == t.unread.1.size)

/-- What the program gets while Shift is down for a password prompt, from the pointer and from the release of the key that asked.
With `asks` the press of the key 30 is a question to the authentication service. Without it this is the control. -/
private def shifted (fonts : LayoutFonts lim) (asks : Bool) : LeanGtk.Result (List (List RawEvent)) := do
  let s ← waiting fonts (asks := fun e => asks && e == "down 30")
  let (s,_) ← give s file
  let shift (on : Nat) := wire false 12 4 [20,on,0,0,0]
  let ended := wire false 11 5 []
  let mut (s,_) ← feed s (wire false 12 1 [5,8,0] ++ wire false 11 0 [6,8,512,768] ++ ended ++ wire false 12 3 [7,1000,30,1])
  let mut heard := []
  for part in [some (shift 1 ++ wire false 12 3 [8,1001,30,0]),
      some (wire false 11 2 [1002,1024,768] ++ ended),
      some (wire false 11 4 [1003,0,2560] ++ ended),
      none,
      -- Two presses in one group. The first one ends the time in which keys are kept away.
      some (wire false 11 3 [9,1004,0x110,1] ++ wire false 11 3 [10,1005,0x110,0] ++ ended),
      some (wire false 11 2 [1006,512,768] ++ ended),
      some (wire false 12 3 [11,1007,30,1])] do
    match part with
    | some bytes =>
      let (t,events) ← feed s bytes
      (s,heard) := (t,heard ++ [events.map (·.raw)])
    | none =>
      if let some id := s.keys.questions[0]? then s := (← drain (Backend.step s (.acknowledge id))).1
  return heard

private def modifiers (fonts : LayoutFonts lim) : Check Unit := do
  let at_ : Point := ⟨⟨128⟩,⟨192⟩⟩
  let to : Point := ⟨⟨256⟩,⟨192⟩⟩
  let shift : Modifiers := {shift := true}
  let story := fun (c : Char) (m : Modifiers) => [[RawEvent.key ⟨30,.character c,false,m,false,.plain⟩],
    [.pointer ⟨.move,to,m,some 1002⟩],[.scroll ⟨to,⟨⟨0⟩,⟨640⟩⟩,m,true⟩],
    [.pointer ⟨.down 1,to,m,some 1004⟩,.pointer ⟨.up 1,to,shift,some 1005⟩],[.pointer ⟨.move,at_,shift,some 1006⟩],
    [.key ⟨30,.character 'A',true,shift,false,.plain⟩,.text (.commit "A")]]
  let free ← lift (shifted fonts false)
  need s!"without a question: {repr free}" (free == story 'A' shift)
  let kept ← lift (shifted fonts true)
  need s!"while keys are kept away: {repr kept}" (kept == story 'a' {})

/-- A program that says each key and each frame. -/
private def framed : Program Nat String String Nat where
  init := (0,[])
  update what n := (n,[.app what])
  scene _ := Window "Test" (Text "x")
  subscriptions _ := [
    .rawKeys fun k => s!"{if k.down then "down" else "up"} {k.physical}{if k.repeat then " again" else ""}",
    .frames fun f => s!"frame {f.time}"]

/-- Two letters, 30 and 48, and Shift, 42. -/
private def letters : ByteArray :=
  "xkb_keymap{xkb_keycodes{<A>=38;<S>=50;<B>=56;};xkb_symbols{key <A>{[a,A]};key <S>{[Shift_L]};key <B>{[b,B]};};};\x00".toUTF8

/-- One call and all that follows from it: what the program says in each turn, and when it wants the clock. -/
private def turns (input : LeanGtk.Result (B × LeanGtk.Backend.Output String String)) :
    LeanGtk.Result (B × List (List String) × Option Instant) := do
  let mut said := []
  let mut (s,out) ← (input : LeanGtk.Result (B × LeanGtk.Backend.Output String String))
  for _ in [:200] do
    said := said ++ out.outputs.toList.map fun o =>
      o.records.filterMap fun r => match r.request with | .app _ e => some e | _ => none
    if !out.more then return (s,said,out.wakeAt)
    (s,out) ← Backend.step s .pump
  throw (.protocol "test" "never idle")

/-- The window has the keyboard, and these keys go down and up. With `asks` the press of 30 is a question to the
authentication service. -/
private def typing (fonts : LayoutFonts lim) (asks : Bool) (keys : List (Nat × Nat)) :
    LeanGtk.Result (B × List (List String) × Option Instant) := do
  let (s,_) ← Backend.start framed {fonts,width := 32,height := 32} (asks := fun e => asks && e == "down 30")
  let (s,_) ← turns (Backend.step s (.clock 1000000000))
  let (s,_) ← turns (Backend.step s (.display opening))
  let (s,_) ← turns (Backend.step s (.display devices))
  let (s,_) ← turns (Backend.step s (.display (header letters.size)))
  let (s,_) ← turns (Backend.keymap s letters)
  turns (Backend.step s (.display ((keys.map fun (code,on) => wire false 12 3 [7,1000,code,on]).foldl (· ++ ·)
    (wire false 12 1 [5,8,0]))))

/-- A key goes down after the key 30 and stays down. Then the same calls come: twice at the time of a repeat, and the clock
a second later. The turns of the program in each. -/
private def heldKey (fonts : LayoutFonts lim) (asks : Bool) (code : Nat) : LeanGtk.Result (List (List (List String))) := do
  let (s,_) ← typing fonts asks [(30,1),(30,0),(code,1)]
  let (s,one,_) ← turns (Backend.repeated s 1660000000)
  let (s,two,_) ← turns (Backend.repeated s 1700000000)
  let (_,three,_) ← turns (Backend.step s (.clock 2700000000))
  return [one,two,three]

/-- While keys are kept away, a letter that is held gives the program no more turns than Shift or a key that the keymap does not
have. Without the question it does. -/
private def silent (fonts : LayoutFonts lim) : Check Unit := do
  let still := [[],[],[["frame 0"]]]
  let kept ← lift ([48,42,99].mapM (heldKey fonts true))
  need s!"kept away: {repr kept}" (kept == [still,still,still])
  let free ← lift ([48,42,99].mapM (heldKey fonts false))
  need s!"without a question: {repr free}" (free.drop 1 == [still,still] &&
    (free.headD []).all (·.length > 0) && (free.headD []).flatten.flatten.contains "down 48 again")

/-- The key that asks stays down. The program had got it, but its repeats are kept away too, and the frames keep their
time. After the answer a press of the pointer lets keys pass, and the next repeat comes. After each one the next is
later. -/
private def resumed (fonts : LayoutFonts lim) : Check Unit := do
  let (s,said,wake) ← lift (typing fonts true [(30,1)])
  need s!"the question: {repr said}" (said.flatten == ["down 30"] && s.keys.holding && wake.isSome)
  let mut s := s
  for at_ in [1660000000,1700000000] do
    need "a repeat is due" (s.repeatAt.any (· ≤ at_))
    let (t,said,next) ← lift (turns (Backend.repeated s at_))
    need s!"kept away: {repr said}" (said == [] && t.keys.holding)
    need "the frames keep their time" (next == wake)
    need "the next is later" (t.repeatAt.any (at_ < ·))
    s := t
  let some id := s.keys.questions[0]? | throw "no question"
  let (t,_) ← lift (turns (Backend.step s (.acknowledge id)))
  let (t,_) ← lift (turns (Backend.step t (.display (wire false 11 0 [6,8,512,768] ++ wire false 11 5 [] ++
    wire false 11 3 [9,1004,0x110,1] ++ wire false 11 5 []))))
  need "keys pass" !t.keys.holding
  let (t,said,_) ← lift (turns (Backend.repeated t 1740000000))
  need s!"it goes on: {repr said}" (said.flatten.contains "down 30 again" && t.repeatAt.any (1740000000 < ·))

/-- Two lists of events that may wait in the same state: two letters, one of them with Shift, and the pointer with and without
Shift. While keys are kept away the program gets the same of both (`Spec.auth_delivery_only`), and otherwise not. -/
private def exchanged (fonts : LayoutFonts lim) : Check Unit := do
  let list := fun (code : UInt32) (c : Char) (m : Modifiers) => ([.key ⟨code,.character c,true,m,false,.plain⟩,
    .text (.commit c.toString),.key ⟨code,.character c,false,m,false,.plain⟩,
    .pointer ⟨.enter,⟨⟨128⟩,⟨192⟩⟩,m,none⟩] : List RawEvent).map fun raw => (⟨raw,false⟩ : Event)
  let played := fun (asks : Bool) (es : List Event) => do
    let (s,_) ← lift (typing fonts asks [(30,1),(30,0)])
    let mut said := []
    let mut s := s.withQueue es
    for _ in [:20] do
      if s.settled then return said
      let (t,out) ← lift (Backend.step s .pump)
      said := said ++ [(out.display.data,out.outputs.map fun o => repr (o.events,o.records.length))].map fun x => s!"{repr x.1} {x.2}"
      s := t
    throw "never idle"
  let (one,two) := (list 48 'b' {},list 30 'A' {shift := true})
  let (a,b) := (← played true one,← played true two)
  need s!"kept away: {a} and {b}" (a == b && a.length == 4)
  need "not without a question" ((← played false one) != (← played false two))

private def exactly {α : Type} (what : String) (want : Error) : LeanGtk.Result α → Check Unit
  | .ok _ => throw s!"{what}: accepted"
  | .error e => need s!"{what}: {e}" (e == want)

/-- The backend stands at a keymap until its bytes come, and takes only as many as were announced. -/
private def descriptor (fonts : LayoutFonts lim) : Check Unit := do
  let own := Error.protocol "Wayland backend"
  let s ← lift (waiting fonts)
  need "it stands" (!s.settled && s.keymapBytes == some file.size && s.halted.map (·.objectId) == some 12)
  let key := wire false 12 1 [5,8,0] ++ wire false 12 3 [11,1005,30,1]
  exactly "an event before the bytes" (own "descriptor required") (feed s key)
  exactly "one byte less" (own "wrong descriptor size") (give s (file.extract 0 (file.size-1)))
  exactly "one byte more" (own "wrong descriptor size") (give s (file.push 0))
  let (t,_) ← lift (give s file)
  exactly "a second time" (own "unexpected descriptor") (give t file)
  let (_,events) ← lift (feed t key)
  need "the key" (events.any fun e => e.raw matches .key ⟨30,.character 'a',true,_,false,_⟩)
  -- With one byte of the text changed, and as a format that nobody knows.
  let bad := (file.extract 0 (file.size-2)).push 0x23 |>.push 0
  exactly "a malformed text" (.protocol "Wayland XKB" "unexpected character") (give s bad)
  for format in [0,2] do
    let s ← lift (waiting fonts bad.size format)
    let (t,_) ← lift (give s bad)
    let (_,events) ← lift (feed t key)
    need s!"format {format} has no keys" (events.all fun e => !(e.raw matches .key _ | .text _))
  -- Too much, before any byte of it is asked for.
  exactly "4097 bytes" (.limitExceeded .displayReply 4097 4096) (waiting fonts 4097)
  need "4096 bytes" ((← lift (waiting fonts 4096)).keymapBytes == some 4096)
  -- Events that are cut short or go on end the connection.
  let end_ := fun what => Error.malformed "Wayland arguments" what
  exactly "a short key" (end_ 12 "need 4 byte(s), 0 left") (feed t (wire false 12 3 [11,1005,30]))
  exactly "a long key" (end_ 16 "trailing bytes or invalid arguments") (feed t (wire false 12 3 [11,1005,30,1,0]))
  exactly "nobody" (.malformed "Wayland" 0 "null sender") (feed t (wire false 0 3 [11,1005,30,1]))

/-! ### The loop with a small host -/

private abbrev L := LeanGtk.Wayland.Loop.State Nat String String Nat Nat Nat lim

private structure Host where
  packets : List (ByteArray × UInt32)
  /-- What is in each descriptor, the oldest first. The native code reads as much as it is asked for. -/
  files : List ByteArray
  asked : List UInt32 := []
  sent : ByteArray := .empty
  said : List String := []
  now : Instant

private abbrev H := StateM Host

private def host : LeanGtk.Wayland.Loop.Ops H String String Nat Nat Nat where
  now := return (← get).now
  connect _ _ := return 1
  close _ := pure ()
  poll _ writing _ := do
    let h ← get
    return if writing then 2 else if h.packets.isEmpty then 0 else 1
  recv _ _ := do
    let p :: packets := (← get).packets | return none
    modify fun h => {h with packets}
    return some p
  take _ n := do
    let file := (← get).files.headD .empty
    modify fun h => {h with files := h.files.drop 1,asked := h.asked ++ [n]}
    return file.extract 0 n.toNat
  alloc _ _ _ := pure ()
  write _ _ _ _ := pure ()
  dispose _ _ := pure ()
  send _ bytes start length _ := do
    modify fun h => {h with sent := h.sent ++ bytes.extract start.toNat (start+length).toNat}
    return length
  jobs := {
    effect := fun text => do modify (fun h => {h with said := h.said ++ [text]}); return none
    launch := fun _ => return 0
    check := fun _ => return none
    cancel := fun _ => pure () }
  pipe _ _ := pure ()
  pipeRead _ _ _ := return .ok none
  pipeDrop _ _ := pure ()
  sink _ _ := return .error 9
  sinkWrite _ _ _ _ _ := return .error 9
  sinkClose _ _ := pure ()

/-- The numbers of all keyboards that the program has asked the seat 7 for. -/
private def Host.keyboards (h : Host) : List Nat := Id.run do
  let word := fun n => (List.range 4).foldl (fun x k => x + (h.sent[n+k]?.getD 0).toNat * 256^k) 0
  let mut (place,found) := (0,[])
  for _ in [:200] do
    if h.sent.size < place+8 then break
    if word place == 7 && word (place+4) % 65536 == 1 then found := found ++ [word (place+8)]
    place := place + word (place+4) / 65536
  return found

/-- Run until the loop would sleep with nothing more to come. -/
private def run (s : L) : H (LeanGtk.Result (L × UInt32)) := do
  let mut s := s
  for _ in [:2000] do
    if (← get).packets.isEmpty then
      if let .ok (.poll _ false ms _) := s.plan (← get).now then
        if ms > 0 then return .ok (s,ms)
    match ← LeanGtk.Wayland.Loop.perform host s with
    | .ok (.inr next) => s := next
    | .ok (.inl _) => return .error (.protocol "test" "the end")
    | .error e => return .error e
  return .error (.protocol "test" "too long")

/-- The wait for a descriptor in nanoseconds. A constant, so that it is made once and not at each call. -/
@[noinline] private def tenSeconds : Nat := 10000000000

/-- The clock at the start of a run. A constant, so that it is made once and not at each call. -/
@[noinline] private def firstClock : Nat := 71000000000

/-- The loop after a start, and what comes then. -/
private def play (fonts : LayoutFonts lim) (epoch : Nat) (packets : List (ByteArray × UInt32)) (files : List ByteArray) :
    LeanGtk.Result (L × UInt32) × Host :=
  let first : List (ByteArray × UInt32) := [(opening,0),(devices,0)]
  match LeanGtk.Wayland.Loop.start program {backend := {fonts,width := 32,height := 32,controlMotion := false}
                                            path := "/tmp/none",poolBudget := 65536} with
  | .error e => (.error e,{packets,files,now := epoch})
  | .ok s => run s {packets := first ++ packets,files,now := epoch}

private def loop (fonts : LayoutFonts lim) (epoch : Nat) : Check Unit := do
  let play := play fonts epoch
  let size := file.size
  let ask := size.toUInt32
  let enter := wire false 12 1 [5,8,0]
  let key := wire false 12 3 [11,1005,30,1]
  -- The descriptor comes with the first bytes of its event, with the last, and after it.
  for packets in [[((header size).extract 0 1,(1 : UInt32)),((header size).extract 1 16 ++ enter ++ key,1)],
      [((header size).extract 0 15,0),((header size).extract 15 16 ++ enter ++ key,1)],
      [(header size,0),(enter ++ key,1)]] do
    let (result,h) := play packets [file]
    discard (lift result)
    need s!"a key: {h.said}" (h.said == ["focus","down 30"] && h.asked == [ask])
  -- A longer file. Only the announced bytes are asked for, and count.
  let (result,h) := play [(header size ++ enter ++ key,1)] [file ++ "xkb".toUTF8]
  discard (lift result)
  need "a longer file" (h.said == ["focus","down 30"] && h.asked == [ask])
  -- A keymap that is no good ends the run, before the events behind it.
  for (what,file,why) in [("no zero",file.extract 0 (size-1),"missing terminator"),
      ("UTF-8",⟨#[0xff]⟩ ++ file.extract 1 size,"invalid UTF-8"),
      ("a zero",file.extract 0 5 ++ ⟨#[0]⟩ ++ file.extract 6 size,"NUL"),
      ("no codes","xkb_keymap{xkb_symbols{};};\x00".toUTF8,"missing keycodes")] do
    let (result,h) := play [(header file.size ++ enter ++ key,1)] [file]
    exactly what (.protocol "Wayland XKB" why) result
    need s!"{what}: nothing said" (h.said.isEmpty && h.asked == [file.size.toUInt32])
    -- The keyboard was destroyed meanwhile. The bytes are taken and mean nothing, and a new keyboard works.
    let late := wire false 7 0 [1] ++ header file.size
    let again := wire false 7 0 [3]
    let (result,h) := play [(late,1),(again,0)] [file]
    let (s,_) ← lift result
    need s!"{what}, for a keyboard that is gone" (h.said.isEmpty && h.asked == [file.size.toUInt32])
    let [12,number] := h.keyboards | throw s!"keyboards {h.keyboards}"
    let next := wire false number 0 [1,size] ++ wire false number 1 [5,8,0] ++ wire false number 3 [11,1005,30,1]
    let (result,h) := (run s) {h with packets := [(next,1)],files := [Raw.file]}
    discard (lift result)
    need s!"{what}, then a new keyboard: {h.said}" (h.said == ["focus","down 30"] && h.asked.length == 2)
  -- The file has fewer bytes than were announced: the native code refuses it, and the loop as well.
  let (result,_) := play [(header (size+1) ++ enter,1)] [file]
  exactly "a shorter file" (.protocol "Wayland backend" "wrong descriptor size") result
  let (result,h) := play [(header 4097,1)] [file]
  exactly "too long" (.limitExceeded .displayReply 4097 4096) result
  need "nothing was read" h.asked.isEmpty
  -- Without the descriptor the loop waits for ten seconds and then ends.
  let (result,h) := play [(header size,0)] [file]
  let (s,ms) ← lift result
  need s!"ten seconds: {ms}" (ms == 10000 && h.asked.isEmpty)
  let late := tenSeconds
  need "one nanosecond before" ((s.plan (epoch+late-1)).toOption.any fun a => a matches .poll _ false 1 _)
  match s.plan (epoch+late) with
  | .ok _ => throw "still waiting"
  | .error e => need s!"too late: {e}" (e == .protocol "Wayland transport" "startup, write or descriptor timeout")
  let (result,h) := (run s) {h with packets := [(enter ++ key,1)],now := epoch+late-1}
  discard (lift result)
  need "in time" (h.said == ["focus","down 30"] && h.asked == [ask])

end Raw

/-- The clipboard and the seat of a session, driven by frames. -/
def suite : Suite where
  name := "wayland.session"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim font | return ← expect "Wayland session font" false
    let start := Raw.firstClock
    let mut failed := 0
    for (what,result) in [("the global in versions 1 to 9, and the close",versions),
        ("no global, a late one",without),("no seat",seatless),
        ("the seat is withdrawn and there is a new one",replaced),
        ("selection, enter and leave",focus),("the last serial",serials),
        ("send, cancelled and keymap",sends),("copy and read in one turn",together),
        ("a send without a source ends the backend",backend (LayoutFonts.single face)),
        ("the events of the seat cut at every byte",Raw.pieces (LayoutFonts.single face)),
        ("no modifier from a password prompt",Raw.modifiers (LayoutFonts.single face)),
        ("no turn from the repeat of a key for a password prompt",Raw.silent (LayoutFonts.single face)),
        ("a repeat goes on after a password prompt",Raw.resumed (LayoutFonts.single face)),
        ("another key waits during a password prompt",Raw.exchanged (LayoutFonts.single face)),
        ("the bytes of a keymap in the backend",Raw.descriptor (LayoutFonts.single face)),
        ("a keymap in the loop",Raw.loop (LayoutFonts.single face) start)] do
      let why := match result with | .ok () => "" | .error e => s!" ({e})"
      failed := failed + (← expect (what ++ why) result.isOk)
    return failed

end Tests.Wayland.Session

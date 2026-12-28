import LeanGtk.Backend.Wayland.Backend
import LeanGtk.View.Primitives
import Tests.Kit.Suite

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

/-- The clipboard and the seat of a session, driven by frames. -/
def suite : Suite where
  name := "wayland.session"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim font | return ← expect "Wayland session font" false
    let mut failed := 0
    for (what,result) in [("the global in versions 1 to 9, and the close",versions),
        ("no global, a late one",without),("no seat",seatless),
        ("the seat is withdrawn and there is a new one",replaced),
        ("selection, enter and leave",focus),("the last serial",serials),
        ("send, cancelled and keymap",sends),("copy and read in one turn",together),
        ("a send without a source ends the backend",backend (LayoutFonts.single face))] do
      let why := match result with | .ok () => "" | .error e => s!" ({e})"
      failed := failed + (← expect (what ++ why) result.isOk)
    return failed

end Tests.Wayland.Session

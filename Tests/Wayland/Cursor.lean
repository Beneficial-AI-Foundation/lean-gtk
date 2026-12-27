import LeanGtk.Backend.Wayland.Backend
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # The mouse pointer on Wayland, as bytes (Plan.md §4.10 B-4 to B-6; docs/requests-plan.md §5.4)

A small compositor reads every request of a program that names shapes. It knows which objects are
alive, gives their numbers free again, and writes what concerns the pointer into a log. A shape is
logged only for a living device and a value of version 1 of `cursor-shape-v1.xml`.
-/

namespace Tests.Wayland.Cursor
open LeanGtk LeanGtk.Wayland LeanGtk.Wayland.Wire

private def lim := {Limits.default with eventQueue := 128,displayReply := 4096}
private abbrev S := Backend.State Nat Nat Nat Nat lim

/-- The arrow on the left, then a text cursor, then a hand. After the timer it is a cross. -/
private def program : Program Nat Nat Nat Nat where
  init := (0,[.after 1000 1])
  update m n := (n+m,[])
  scene n := Window "Test" <| View.Spacer.pointerAt fun p =>
    if p.x < .ofPx 10 then none else if n > 0 then some .crosshair
    else if p.x < .ofPx 20 then some .text else some .pointer

/-- The compositor: what lives, what the program asked for, and the messages of the next answer. -/
private structure Peer where
  client : S
  things : List (UInt32 × String) := [(1,"wl_display")]
  log : List String := []
  bytes : ByteArray := .empty
  reply : ByteArray := .empty
  more : Bool := false

private def packet (id : UInt32) (op : UInt16) (types : List ArgType) (args : List Arg) :
    Except String ByteArray :=
  (Arguments.encode lim .little ⟨id,op,types⟩ args).mapError toString

private def Peer.id (p : Peer) (iface : String) : Except String UInt32 :=
  match p.things.find? (·.2 == iface) with
  | some x => .ok x.1
  | none => .error s!"no {iface}"

/-- Read one request. Only what the pointer needs is checked. -/
private def Peer.request (p : Peer) (f : Wire.Frame) : Except String Peer := do
  let some iface := p.things.lookup f.objectId | throw s!"request to a dead object {f.objectId}"
  let args := fun types =>
    ((Arguments.unpack lim .little ⟨f.objectId,f.opcode,types⟩ f).mapError toString : Except String _)
  let create := fun id name => {p with things := (id,name) :: p.things}
  let destroy := do
    let done ← packet 1 1 [.uint] [.uint f.objectId]
    return {p with things := p.things.filter (·.1 != f.objectId),reply := p.reply ++ done}
  let say := fun (p : Peer) line => {p with log := p.log ++ [line]}
  match iface,f.opcode with
  | "wl_display",0 =>
    let [.newId id] ← args [.newId] | throw "sync"
    return create id "sync"
  | "wl_display",1 =>
    let [.newId id] ← args [.newId] | throw "registry"
    return create id "wl_registry"
  | "wl_registry",0 =>
    let [.uint _,.dynamicId name version id] ← args [.uint,.dynamicId] | throw "bind"
    let p := create id name
    return if name == "wp_cursor_shape_manager_v1" || name == "wl_seat" then
      say p s!"bind {name} {version}" else p
  | "wl_compositor",0 =>
    let [.newId id] ← args [.newId] | throw "surface"
    return create id "wl_surface"
  | "wl_surface",3 =>
    let [.newId id] ← args [.newId] | throw "frame"
    return create id "frame"
  | "xdg_wm_base",2 =>
    let [.newId id,.object _] ← args [.newId,.object false] | throw "shell"
    return create id "xdg_surface"
  | "xdg_surface",1 =>
    let [.newId id] ← args [.newId] | throw "role"
    return create id "xdg_toplevel"
  | "wl_shm",0 =>
    let [.newId id,.fd 0,.int _] ← args [.newId,.fd,.int] | throw "pool"
    return create id "wl_shm_pool"
  | "wl_shm_pool",0 =>
    let .newId id :: _ ← args [.newId,.int,.int,.int,.int,.uint] | throw "buffer"
    return create id "wl_buffer"
  | "wl_seat",0 =>
    let [.newId id] ← args [.newId] | throw "pointer"
    return say (create id "wl_pointer") "pointer"
  | "wl_seat",1 =>
    let [.newId id] ← args [.newId] | throw "keyboard"
    return create id "wl_keyboard"
  | "wp_cursor_shape_manager_v1",1 =>
    let [.newId id,.object h] ← args [.newId,.object false] | throw "device"
    if p.things.lookup h != some "wl_pointer" then throw "device for a dead pointer"
    return say (create id "wp_cursor_shape_device_v1") "device"
  | "wp_cursor_shape_device_v1",1 =>
    let [.uint serial,.uint shape] ← args [.uint,.uint] | throw "shape"
    if shape < 1 || shape > 34 then throw "invalid_shape"
    return say p s!"shape {serial} {shape}"
  | "wp_cursor_shape_manager_v1",0 | "wp_cursor_shape_device_v1",0 | "wl_seat",3 | "wl_pointer",1 =>
    let [] ← args [] | throw "destroy"
    return say (← destroy) s!"destroy {iface}"
  | "xdg_toplevel",0 | "xdg_surface",0 | "wl_surface",0 | "xdg_wm_base",0 | "wl_buffer",0
  | "wl_shm_pool",1 | "wl_keyboard",0 => destroy
  | "xdg_wm_base",1 | "wp_cursor_shape_manager_v1",_ | "wp_cursor_shape_device_v1",_ | "wl_seat",_
  | "wl_pointer",_ => throw s!"unexpected request {f.opcode} to {iface}"
  | _,_ => return p

/-- Read the output of one step. -/
private def Peer.read (p : Peer) (client : S) (out : LeanGtk.Backend.Output Nat Nat) :
    Except String Peer := do
  let mut p := {p with client,bytes := p.bytes ++ out.display,more := out.more}
  let mut start := 0
  for _ in [:200] do
    if start == out.display.size then return p
    let .ok (.done f next) := Frame.scan lim .little out.display start | throw "broken request"
    p ← p.request f
    start := next
  throw "too many requests"

/-- One input and everything that follows from it, with the freed numbers. The new lines of the
log. -/
private def Peer.give (p : Peer) (input : HostInput Nat Nat) : Except String (Peer × List String) := do
  let mut p := {p with log := []}
  let mut next := input
  for _ in [:64] do
    let (client,out) ← (Backend.step p.client next).mapError toString
    p ← p.read client out
    if p.more then next := .pump
    else if p.reply.isEmpty || out.exit.isSome then return (p,p.log)
    else
      next := .display p.reply
      p := {p with reply := .empty}
  throw "no rest"

private def Peer.say (p : Peer) (parts : List (Except String ByteArray)) :
    Except String (Peer × List String) := do
  p.give (.display (← parts.foldlM (fun b x => return b ++ (← x)) .empty))

private def Peer.event (p : Peer) (iface : String) (op : UInt16) (types : List ArgType)
    (args : List Arg) : Except String ByteArray := do packet (← p.id iface) op types args

private def Peer.capabilities (p : Peer) (mask : UInt32) := p.event "wl_seat" 0 [.uint] [.uint mask]
private def Peer.done (p : Peer) := p.event "wl_pointer" 5 [] []
private def px (n : Nat) : Arg := .fixed (n*256).toUInt32.toInt32
private def Peer.enter (p : Peer) (serial : UInt32) (x : Nat) := do
  p.event "wl_pointer" 0 [.uint,.object false,.fixed,.fixed]
    [.uint serial,.object (← p.id "wl_surface"),px x,px 5]
private def Peer.move (p : Peer) (x : Nat) :=
  p.event "wl_pointer" 2 [.uint,.fixed,.fixed] [.uint 9,px x,px 5]
private def Peer.leave (p : Peer) (serial : UInt32) := do
  p.event "wl_pointer" 1 [.uint,.object false] [.uint serial,.object (← p.id "wl_surface")]
private def Peer.button (p : Peer) (value : UInt32) :=
  p.event "wl_pointer" 3 [.uint,.uint,.uint,.uint] [.uint 70,.uint 9,.uint 0x110,.uint value]
private def announce (name : UInt32) (iface : String) (version : UInt32) :=
  packet 2 0 [.uint,.string false,.uint] [.uint name,.string (some iface),.uint version]
private def withdraw (name : UInt32) := packet 2 1 [.uint] [.uint name]

private def expectLog (what : String) (got want : List String) : Except String Unit :=
  if got == want then .ok () else .error s!"{what}: {repr got}"

private def shapes := "wp_cursor_shape_manager_v1"

/-- A window that shows its first image, on a compositor that offers these globals as well. -/
private def connect (fonts : LayoutFonts lim) (extra : List (String × UInt32)) :
    Except String (Peer × List String) := do
  let (client,out) ← (Backend.start program {fonts,width := 32,height := 32}).mapError toString
  let p ← Peer.read {client} client out
  let globals := [("wl_compositor",6),("xdg_wm_base",6),("wl_shm",1),("wl_seat",9)] ++ extra
  let list := globals.zipIdx.map fun ((name,version),i) => announce (i+1).toUInt32 name version
  let (p,log) ← p.say (list ++ [p.event "sync" 0 [.uint] [.uint 0]])
  let (p,early) ← p.say [p.event "wl_shm" 0 [.uint] [.uint 0],
    p.event "xdg_surface" 0 [.uint] [.uint 50]]
  expectLog "a window without a pointer" early []
  return (p,log)

/-- A script that uses everything but the global of the shapes. The bytes of the whole run. -/
private def plain (fonts : LayoutFonts lim) (extra : List (String × UInt32)) :
    Except String (ByteArray × List String) := do
  let mut (p,log) ← connect fonts extra
  let mut l := []
  (p,l) ← p.say [p.capabilities 3]; log := log ++ l
  (p,l) ← p.say [p.enter 60 15,p.done]; log := log ++ l
  (p,l) ← p.say [p.move 25,p.done]; log := log ++ l
  (p,l) ← p.say [p.button 1,p.done,p.move 5,p.done,p.button 0,p.done]; log := log ++ l
  (p,l) ← p.give (.clock 2000); log := log ++ l
  (p,l) ← p.say [p.leave 61,p.done,p.enter 62 15,p.done]; log := log ++ l
  (p,l) ← p.say [p.capabilities 2]; log := log ++ l
  (p,l) ← p.say [p.capabilities 3]; log := log ++ l
  (p,l) ← p.say [p.enter 63 25,p.done]; log := log ++ l
  (p,l) ← p.say [withdraw 4]; log := log ++ l
  (p,l) ← p.say [announce 40 "wl_seat" 7]; log := log ++ l
  (p,l) ← p.say [p.capabilities 1]; log := log ++ l
  (p,l) ← p.say [p.event "xdg_toplevel" 1 [] []]; log := log ++ l
  return (p.bytes,log)

/-- FNV-1a with 32 bits. -/
private def digest (b : ByteArray) : UInt32 :=
  b.foldl (fun h x => (h ^^^ x.toUInt32) * 16777619) 2166136261

/-- The program, the seat and the requests are those of commit 709a5ad, before there was any code for
shapes: 576 bytes. Another global of the same family changes nothing. -/
private def absent (fonts : LayoutFonts lim) : Except String Unit := do
  for extra in [[],[("wp_cursor_shape_manager_v2",3)]] do
    let (bytes,log) ← plain fonts extra
    if bytes.size != 576 || digest bytes != 1766480420 then
      throw s!"other bytes than before: {bytes.size}, {digest bytes}"
    expectLog "no request about shapes" (log.filter (·.startsWith "shape")) []

/-- Enter and leave, changes inside and outside, with versions 1 and 2 of the global. -/
private def crossing (fonts : LayoutFonts lim) (version : UInt32) : Except String Unit := do
  let (p,log) ← connect fonts [(shapes,version)]
  expectLog "bound in the known version" log ["bind wl_seat 5",s!"bind {shapes} 1"]
  let (p,log) ← p.say [p.capabilities 3]
  expectLog "device" log ["pointer","device"]
  let (p,log) ← p.say [p.capabilities 3]
  expectLog "device only once" log []
  let (p,log) ← p.say [p.enter 60 15,p.done]
  expectLog "one request for enter" log ["shape 60 9"]
  let (p,log) ← p.say [p.move 16,p.done]
  expectLog "same shape" log []
  let (p,log) ← p.say [p.move 25,p.done]
  expectLog "change inside" log ["shape 60 4"]
  let (p,log) ← p.say [p.move 5,p.done,p.move 15,p.done,p.move 25,p.done]
  expectLog "back to the same shape in one read" log []
  let (p,log) ← p.say [p.move 5,p.done,p.move 15,p.done]
  expectLog "only the newest shape" log ["shape 60 9"]
  let (p,log) ← p.give (.clock 500)
  expectLog "idle" log []
  let (p,log) ← p.give (.clock 2000)
  expectLog "change without a move" log ["shape 60 8"]
  let (p,log) ← p.say [p.leave 61,p.done]
  expectLog "leave" log []
  -- The runtime reported the arrow for the pointer that left. That was not sent.
  let (p,log) ← p.say [p.enter 0xffffffff 5,p.done]
  expectLog "the arrow is set too" log ["shape 4294967295 1"]
  let (p,log) ← p.say [p.leave 0,p.done,p.enter 1 5,p.done]
  expectLog "leave and enter in one read" log ["shape 1 1"]
  let (p,log) ← p.say [p.leave 3,p.done,p.enter 1 15,p.done]
  expectLog "the same serial again" log ["shape 1 8"]
  let (p,log) ← p.say [p.move 40,p.done]
  expectLog "beside the window, not left yet" log ["shape 1 1"]
  let (_,log) ← p.say [p.event "xdg_toplevel" 1 [] []]
  expectLog "the end" log ["destroy wp_cursor_shape_device_v1",s!"destroy {shapes}",
    "destroy wl_pointer","destroy wl_seat"]

/-- An enter event whose group is not complete yet. -/
private def pieces (fonts : LayoutFonts lim) : Except String Unit := do
  let (p,_) ← connect fonts [(shapes,1)]
  let (p,_) ← p.say [p.capabilities 1]
  let (p,log) ← p.say [p.enter 60 15]
  expectLog "the present shape" log ["shape 60 1"]
  let (_,log) ← p.say [p.done]
  expectLog "then the new one" log ["shape 60 9"]

/-- The pointer, the seat and the global come and go. -/
private def hotplug (fonts : LayoutFonts lim) : Except String Unit := do
  let (p,_) ← connect fonts []
  let (p,_) ← p.say [p.capabilities 1]
  let (p,log) ← p.say [p.enter 60 15,p.done]
  expectLog "no global" log []
  let (p,log) ← p.say [announce 30 shapes 1]
  expectLog "a late global, the pointer is inside" log [s!"bind {shapes} 1","device","shape 60 9"]
  let (p,log) ← p.say [announce 31 shapes 2]
  expectLog "a second one is not bound" log []
  let (p,log) ← p.say [p.capabilities 0]
  expectLog "no pointer" log ["destroy wp_cursor_shape_device_v1","destroy wl_pointer"]
  let (p,log) ← p.give (.clock 2000)
  expectLog "a change without a pointer" log []
  let (p,log) ← p.say [p.capabilities 1]
  expectLog "a new pointer" log ["pointer","device"]
  let (p,log) ← p.say [p.enter 70 15,p.done]
  expectLog "its first serial" log ["shape 70 8"]
  let (p,log) ← p.say [withdraw 30]
  expectLog "the other global takes over, the shape stays" log
    ["destroy wp_cursor_shape_device_v1",s!"destroy {shapes}",s!"bind {shapes} 1","device"]
  let (p,log) ← p.say [p.move 5,p.done]
  expectLog "the new device works" log ["shape 70 1"]
  let (p,log) ← p.say [withdraw 31]
  expectLog "no global is left" log ["destroy wp_cursor_shape_device_v1",s!"destroy {shapes}"]
  let (p,log) ← p.say [p.move 15,p.done,p.leave 71,p.done,p.enter 72 15,p.done]
  expectLog "nothing is sent any more" log []
  let (p,log) ← p.say [announce 32 shapes 1]
  expectLog "a new global" log [s!"bind {shapes} 1","device","shape 72 8"]
  let (p,log) ← p.say [withdraw 4]
  expectLog "the seat goes" log
    ["destroy wp_cursor_shape_device_v1","destroy wl_pointer","destroy wl_seat"]
  let (p,log) ← p.say [announce 40 "wl_seat" 7]
  expectLog "a new seat" log ["bind wl_seat 5"]
  let (p,log) ← p.say [p.capabilities 1]
  expectLog "with a pointer" log ["pointer","device"]
  let (p,log) ← p.say [p.enter 80 15,p.done]
  expectLog "and its own serials" log ["shape 80 8"]
  let (_,log) ← p.give (.native (.window .disconnected))
  expectLog "nothing after the connection is gone" log []

private def every : List PointerShape :=
  [.arrow,.pointer,.text,.crosshair,.move,.wait,.help,.horizontal,.vertical,.northWest,.northEast,
   .southWest,.southEast]

/-- The names of `cursor-shape-v1.xml` for the numbers. -/
private def names : Bool := every.map LeanGtk.Wayland.Cursor.code ==
  [1,4,9,8,13,6,3,26,27,21,20,24,23]

/-- Play a compositor with, without and with changing support for shapes. -/
def suite : Suite where
  name := "wayland.cursor"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "Wayland cursor font" false
    let fonts := LayoutFonts.single face
    let mut failed ← expect "numbers of the protocol" names
    for (what,result) in [("without the global the same bytes as before",absent fonts),
        ("enter, leave and changes, version 1",crossing fonts 1),
        ("enter, leave and changes, version 2 is offered",crossing fonts 2),
        ("an enter event without its group",pieces fonts),
        ("pointer, seat and global come and go",hotplug fonts)] do
      let why := match result with | .ok () => "" | .error e => s!" ({e})"
      failed := failed + (← expect (what ++ why) result.isOk)
    return failed

end Tests.Wayland.Cursor

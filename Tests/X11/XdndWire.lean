import LeanGtk.Backend.X11.Windows
import Tests.Kit.Suite

/-! # XDND wire and ordinary clipboard interleaving (Plan.md §4.10 B-7, §4.11 C-4) -/

namespace Tests.X11.XdndWire
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def lim := {Limits.default with eventQueue := 64, clipboard := 48, activationWindow := 100}
private abbrev S := MultiSession.State lim
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def source : UInt32 := 0x400010

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

-- Exactly enough for a window, GC and two simultaneous requestors.
private def info : Setup.Info :=
  ⟨1,256,3,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def packet (p : Array UInt8) : ByteArray :=
  ⟨p ++ Array.replicate (32-p.size) 0⟩

private def reply (op n : UInt8) (request : ByteArray) : Option ByteArray :=
  match op with
  | 16 => some (packet #[1,0,n,0,0,0,0,0,100+n])
  | 98 => some (if request.extract 8 20 == "BIG-REQUESTS".toUTF8 then
      packet #[1,0,n,0,0,0,0,0,1,135] else packet #[1,0,n])
  | 20 => some (packet #[1,8,n,0,3,0,0,0,31,0,0,0,0,0,0,0,12] ++ "Xft.dpi:144\n".toUTF8)
  | 135 => some (packet #[1,0,n,0,0,0,0,0,0,0,1])
  | 101 => some (packet #[1,2,n,0,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 119 | 43 => some (packet #[1,0,n])
  | _ => none


private def receive (s : S) (bytes : ByteArray) : Option S := do
  let .ready t _ [] rest ← (s.receive (Reader.ofBytes bytes)).toOption | none
  guard (rest.atEnd && !t.client.closed)
  return t

private def pump (s : S) : Option S := do
  let mut t := s
  for _ in [:50] do
    let some w ← t.poll.toOption | do
      guard (t.ready && t.pending == 0)
      return t
    t := w.state
    if let some bytes := reply (← w.bytes[0]?) w.serial.toUInt8 w.bytes then
      t ← receive t bytes
  none

private def send (s : S) (clipboard := false) : Option (S × WindowRequest) := do
  let (t,b) ← if clipboard then do
      let some w ← s.pollSelection.toOption | none
      pure (w.state,w.sent.bytes)
    else do
      let some w ← s.pollXdnd.toOption | none
      pure (w.state,w.sent.bytes)
  return (t,← (WindowRequest.decode lim s.client.caps b).toOption)

private def serial (s : S) : UInt16 := (s.client.seq.next-1).toUInt16

private def intern (s : S) := receive s (packet #[1,0,(serial s).toUInt8,0,0,0,0,0,100+(serial s).toUInt8])

private def setup : Option S := do
  let c ← (Client.start lim info).toOption
  let s ← pump (← (MultiSession.start {title := "Test",size := ⟨200,100⟩} c).toOption)
  let s ← pump (← (s.openWindow owner "Drop").toOption)
  guard (s.scale.factor == 3/2 && !s.xdndWritable && s.xdndDeadline.isNone)
  let mut s ← ((s.xdndTick 5).setXdnd owner true).toOption
  for name in XdndWire.names do
    let (t,.internAtom false actual) ← send s | none
    guard (actual == name)
    s ← intern t
  let (result,.changeProperty 0 256 prop 4 32 version) ← send s | none
  guard (result.client.atoms.lookup "XdndAware".toUTF8 == some prop && version == Fields.w32 5)
  return result

private def targets (registered := true) : Option (Route.FileTargets Nat lim) := do
  let node : Node Nat :=
    {kind := .custom "box",handlers.onFileDrop := if registered then some (fun _ => 7) else none}
  let source := build node
  let root : LaidOut Nat lim :=
    { source,env := {},style := {},origin := ⟨0,0⟩,box := {size := ⟨20,20⟩}
      paragraph := none,textOrigin := ⟨0,0⟩,clip := none,children := #[] }
  let r : Route.State Nat lim :=
    {gate := (),root := some root,session := (Lifecycle.step Lifecycle.empty (some source)).1}
  Route.fileTargets {} r

private def message (s : S) (ty a b c d : UInt32) : Option S :=
  receive s ((Writer.empty 32).u8 161 |>.u8 32 |>.u16le (serial s)
    |>.u32le 256 |>.u32le ty |>.u32le source |>.u32le a |>.u32le b |>.u32le c |>.u32le d).bytes

private def drive (s : S) : Option S := do
  let (t,none) ← s.driveXdnd owner (← targets) | none
  return t

private def enter (s : S) : Option S := do
  let a ← XdndPeer.resolve s.client.atoms
  let s ← message s a.enter 0x05000000 a.uri 0 0
  guard (s.xdndOwner? == some owner && s.xdndDeadline == some 105)
  drive s

private def drop (s : S) : Option S := do
  let a ← XdndPeer.resolve s.client.atoms
  let s ← enter s
  let s ← message s a.position 0 0x320028 21 a.copy
  let (s,.translateCoordinates 42 256 50 40) ← send s | none
  let s ← receive s ((Writer.empty 32).u8 1 |>.u8 1 |>.u16le (serial s)
    |>.zeros 8 |>.u16le 18 |>.u16le 9 |>.zeros 16).bytes
  let s ← drive s
  let (s,.sendEvent false _ 0 body) ← send s | none
  guard (body[16]? == some 3)
  let s ← drive (← message (s.xdndTick 20) a.drop 0 25 0 0)
  let r ← s.client.xdnd.request?
  guard (r.position.point == ⟨12,6⟩ && r.expires == 120 && s.xdndDeadline == some 120)
  return s

private def checkOwner (s : S) (id : UInt32 := source) : Option S := do
  let (s,.getSelectionOwner selection) ← send s | none
  guard (s.client.atoms.lookup "XdndSelection".toUTF8 == some selection)
  receive s ((Writer.empty 32).u8 1 |>.u8 0 |>.u16le (serial s) |>.zeros 4
    |>.u32le id |>.zeros 20).bytes

private def convert (s : S) : Option S := do
  let s ← checkOwner (← drop s)
  let (s,.createWindow 0 field 42 0 0 1 1 0 2 0 _) ← send s | none
  let (s,.convertSelection win selection target prop 25) ← send s | none
  let a ← XdndPeer.resolve s.client.atoms
  guard (field == win && selection == a.selection && target == a.uri &&
    s.drops.requestor?.any (·.id == win) && win != 256 &&
    s.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8 == some prop)
  return s

private def notify (s : S) (win time selection ty property : UInt32) (code : UInt8 := 159) :=
  receive s ((Writer.empty 32).u8 code |>.u8 0 |>.u16le (serial s) |>.u32le time |>.u32le win
    |>.u32le selection |>.u32le ty |>.u32le property |>.zeros 8).bytes

private def change (s : S) (win prop : UInt32) (code : UInt8 := 28) :=
  receive s ((Writer.empty 32).u8 code |>.u8 0 |>.u16le (serial s) |>.u32le win
    |>.u32le prop |>.u32le 33 |>.zeros 16).bytes

private def property (s : S) (ty : UInt32) (data : ByteArray) (fmt : UInt8 := 8)
    (after : UInt32 := 0) : Option S := do
  let h ← s.drops.requestor?
  let (s,.getProperty true win prop 0 0 12) ← send s | none
  guard (win == h.id && s.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8 == some prop)
  let padded := (data.size+3)/4
  let count := data.size / (fmt.toNat/8)
  let header := ((Writer.empty 32).u8 1 |>.u8 fmt |>.u16le (serial s) |>.u32le padded.toUInt32
    |>.u32le ty |>.u32le after |>.u32le count.toUInt32 |>.zeros 12).bytes
  receive s (header ++ data ++ ⟨Array.replicate (padded*4-data.size) 0⟩)

private def notified (s : S) : Option S := do
  let a ← XdndPeer.resolve s.client.atoms
  let p ← s.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8
  let h ← s.drops.requestor?
  for wrong in [notify s h.id 26 a.selection a.uri p,notify s 256 25 a.selection a.uri p,
      notify s h.id 25 a.selection 31 p,notify s h.id 25 1 a.uri p,
      notify s h.id 25 a.selection a.uri (p+1),notify s h.id 25 a.selection a.uri p 31] do
    guard (!(← wrong).xdndWritable)
  notify s h.id 25 a.selection a.uri p

private def done (s : S) (success := true) (destroy := true) : Option Bool := do
  let old ← s.client.xdnd.request?
  let f ← targets
  let (t,d) ← s.driveXdnd owner f
  guard (d.isSome == success)
  if let some files := d then
    guard (files.target == old.position.target && files.position == ⟨12,6⟩ &&
      files.payload.files.map (·.path) == #["/a b"] && f.deliver files == some 7)
  guard (t.client.xdnd.request?.isNone && (drive t).isNone)
  let (t,.sendEvent false dst 0 bytes) ← send t | none
  guard (dst == source && bytes[16]? == some (if success then 1 else 0) &&
    t.xdndOwner?.isNone && t.xdndDeadline.isNone)
  if !destroy then return !t.xdndWritable
  let h ← s.drops.requestor?
  let (t,.destroyWindow id) ← send t | none
  guard (h.id == id && !t.client.ids.live h)
  let (t,.getInputFocus) ← send t | none
  let t ← receive t (packet #[1,0,(serial t).toUInt8])
  return !t.xdndWritable && t.drops.requestor?.isNone &&
    !t.client.ids.rows.any (fun entry => entry.handle == h)

private def direct : Option Bool := do
  let s ← setup
  let a ← XdndPeer.resolve s.client.atoms
  let t ← notified (← convert s)
  let t ← property t a.uri "file:///a%20b".toUTF8
  guard ((drive t).isNone && t.xdndDeadline == some 120)
  guard (← done (← checkOwner t))
  guard (← done (← checkOwner t 57) false)
  guard (← done (← checkOwner (← drop s) 57) false false)
  let t ← checkOwner t
  let (t,none) ← t.driveXdnd owner (← targets false) true | none
  let (_, .sendEvent false _ 0 body) ← send t | none
  return body[16]? == some 0

private def chunk (s : S) (data : ByteArray) : Option S := do
  let a ← XdndPeer.resolve s.client.atoms
  let h ← s.drops.requestor?
  let p ← s.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8
  guard (!(← change s h.id (p+1)).xdndWritable && !(← change s h.id p 156).xdndWritable)
  property (← change s h.id p) a.uri data

private def incremental : Option Bool := do
  let t ← notified (← convert (← setup))
  let incr ← t.client.atoms.lookup "INCR".toUTF8
  let t ← property t incr (Fields.w32 7) 32
  guard (!t.xdndWritable && (drive t).isNone)
  guard (← done (← chunk t .empty) false)
  let t ← chunk (t.xdndTick 80) "file:///a%".toUTF8
  guard (t.xdndDeadline == some 120 && (drive t).isNone)
  let late := (t.xdndTick 120).xdndTick 1
  guard (late.drops.now == 120 && late.xdndDeadline.isNone && (← done late false))
  let t ← chunk t "20b\r\n".toUTF8
  guard (!t.xdndWritable && (drive t).isNone)
  let t ← chunk t .empty
  done (← checkOwner t)

private def invalid : Option Bool := do
  let t ← convert (← setup)
  let a ← XdndPeer.resolve t.client.atoms
  let h ← t.drops.requestor?
  let incr ← t.client.atoms.lookup "INCR".toUTF8
  guard (← done (← notify t h.id 25 a.selection a.uri 0) false)
  let n ← notified t
  let bytes := "file:///a%20b".toUTF8
  for bad in [property n a.uri bytes 8 1,property n 31 bytes,property n incr (Fields.w32 49) 32,
      property n a.uri ⟨#[255]⟩,property n a.uri (Fields.w32 1) 32] do
    guard (← done (← bad) false)
  let bad ← checkOwner (← property n a.uri "file://server/remote".toUTF8)
  guard (← done bad false)
  let t ← property n incr (Fields.w32 0) 32
  let t ← chunk t ⟨Array.replicate 48 65⟩
  done (← chunk t "x".toUTF8) false

private def teardown : Option Bool := do
  let s ← setup
  let a ← XdndPeer.resolve s.client.atoms
  let expired := (← enter s).xdndTick 105
  guard (expired.xdndOwner?.isNone && expired.xdndDeadline.isNone)
  let t ← convert s
  let h ← t.drops.requestor?
  let p ← s.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8
  let closing ← t.close.toOption
  let some destroy ← closing.poll.toOption | none
  let .destroyWindow retired ← (WindowRequest.decode lim t.client.caps destroy.bytes).toOption | none
  guard (retired == h.id && !closing.xdndWritable && closing.xdndOwner?.isNone)
  let z ← (t.setXdnd owner false).toOption
  let packet := ((Writer.empty 32).u8 18 |>.u8 0 |>.u16le (serial t)
    |>.u32le 256 |>.u32le 256 |>.zeros 20).bytes
  let .ready unmap _ _ _ ← (t.receive (Reader.ofBytes packet)).toOption | none
  for abandoned in [z,unmap,← t.closeWindow owner |>.toOption,← message t a.leave 0 0 0 0] do
    guard (abandoned.xdndOwner?.isNone && abandoned.drops.requestor?.isNone)
    let late ← notify abandoned h.id 25 a.selection a.uri p
    let (late,.destroyWindow id) ← send late | none
    guard (id == h.id && (drive late).isNone)
    let (_,.getInputFocus) ← send late | none
  let (s,.getSelectionOwner _) ← send (← drop s) | none
  let old := (serial s)
  let released ← message s a.leave 0 0 0 0
  let next ← drive (← message released a.enter 0x05000000 a.uri 0 0)
  let late ← receive next ((Writer.empty 32).u8 1 |>.u8 0 |>.u16le old |>.zeros 4
    |>.u32le source |>.zeros 20).bytes
  return !late.xdndWritable && late.xdndOwner? == some owner && late.drops.requestor?.isNone

private def simultaneous : Option Bool := do
  let s ← setup
  let mut t ← (s.submitSelection owner 9 .clipboard .read).toOption
  for name in SelectionWire.names do
    if (t.client.atoms.lookup name).isNone then
      let (issued,.internAtom false actual) ← send t true | none
      guard (actual == name)
      t ← intern issued
  let (u,.createWindow 0 clipboard ..) ← send t true | none
  let (u,.changeProperty 0 _ stamp 31 8 _) ← send u true | none
  let u ← change u clipboard stamp
  let (u,.convertSelection id selection target prop 33) ← send u true | none
  guard (id == clipboard)
  let u ← convert u
  let h ← u.drops.requestor?
  guard (h.id != clipboard && u.client.ids.rows.length == 4)
  let a ← XdndPeer.resolve u.client.atoms
  let uriProp ← u.client.atoms.lookup "_LEANGTK_XDND_DATA".toUTF8
  guard (selection != a.selection && target != a.uri && prop != uriProp)
  let u ← notify u clipboard 25 a.selection a.uri uriProp
  let u ← notify u h.id 33 selection target prop
  guard (!u.xdndWritable && !u.selectionWritable)
  let u ← notified u
  let u ← notify u clipboard 33 selection target prop
  let (u,.getProperty true id data 0 0 12) ← send u true | none
  guard (id == clipboard && data == prop)
  let u ← receive u (((Writer.empty 32).u8 1 |>.u8 8 |>.u16le (serial u)
    |>.u32le 1 |>.u32le target |>.zeros 4 |>.u32le 4 |>.zeros 12).bytes ++ "text".toUTF8)
  let (reply,u) ← u.takeSelection
  let .ok (.text payload) := reply.result | none
  guard (reply.tag == 9 && payload.text == "text" && u.drops.requestor? == some h)
  let u ← property u a.uri "file:///a%20b".toUTF8
  let (u,.destroyWindow clip) ← send u true | none
  guard (clip == clipboard && u.client.ids.live h)
  let (u,.getInputFocus) ← send u true | none
  let u ← receive u (packet #[1,0,(serial u).toUInt8])
  done (← checkOwner u)

private def capacity : Option Bool := do
  let s ← setup
  let o : WindowRoster.Owner := ⟨.named "busy",2⟩
  let s ← pump (← (s.openWindow o "Other").toOption)
  guard (s.client.ids.rows.length == 4)
  let s ← checkOwner (← drop s)
  guard (!s.xdndWritable)
  done s false false

/-- Real byte-stream client and live presented owner, including INCR,
stream interleaving, failed conversions and requestor teardown. -/
def suite : Suite where
  name := "x11.xdndWire"
  run := do
    let a ← expect "direct, before and after ownership checks, repaired target" (direct == some true)
    let b ← expect "INCR lower bound, chunks, deadline and terminator" (incremental == some true)
    let c ← expect "wrong selection, type, format, partial property and size" (invalid == some true)
    let d ← expect "hover expiry, unmap, leave, close, stale owner reply" (teardown == some true)
    let e ← expect "concurrent clipboard and XDND with distinct windows" (simultaneous == some true)
    let f ← expect "requestor grant exhausted" (capacity == some true)
    return a+b+c+d+e+f

end Tests.X11.XdndWire

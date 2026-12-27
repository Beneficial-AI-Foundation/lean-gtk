import LeanGtk.Backend.X11.Client
import Tests.Kit.Suite

/-! # XDND stream transcripts (Plan.md §4.10 B-3–5, §4.11 C-4) -/

namespace Tests.X11.XdndPeer
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def lim := {Limits.default with eventQueue := 16}
private abbrev ClientState := Client.State lim

-- The same synthetic packed TrueColor handshake as Tests.X11.Setup.
private def packet : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,255, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private abbrev Ctx := Grab.Context Nat lim
private abbrev Tree := LaidOut Nat lim

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def window (prior : Lifecycle.Session Nat := Lifecycle.empty) : Ctx :=
  let src : Node Nat := { kind := .button, handlers.onTap := some 1 }
  let dst : Node Nat := { kind := .custom "drop" }
  let top : Node Nat := { kind := .custom "overlay" }
  let root := build (Node.group #[src,dst,top])
  let children := root.children.mapIdx fun i r =>
    placed r (if i == 0 then 0 else if i == 1 then 10 else 20)
  { session := (Lifecycle.step prior (some root)).1
    root := { placed root 0 with children, box.size := ⟨30,10⟩ } }

@[noinline] private def peerTimeout : Nat := 5000000000

private def ctx (h : Ids.Handle) : Xdnd.Context Nat lim :=
  {address := ⟨⟨.main,1⟩,h⟩,tree := window,accepts := fun _ f => f == .files,now := 10,timeout := peerTimeout}

private def localPoint (x y : Int16) : Option Point :=
  some ⟨Len.ofPx x.toInt,Len.ofPx y.toInt⟩

private def setup : Option (ClientState × Ids.Handle) := do
  let (s,_) ← (Client.connect lim (Reader.ofBytes packet)).toOption
  let entries := Xdnd.names.zipIdx.map fun (name,i) => (name,(100+i).toUInt32)
  if ok : entries.length ≤ lim.eventQueue ∧ Atoms.nameBytes entries [] ≤ lim.displayReply then
    let s := {s with atoms := {entries,entryBound := ok.1,bytesBound := ok.2}}
    let some a ← (s.issue (.window (.createWindow 24 0 42 1 2 80 64 0 1 53
      (.ofList 0x802 [0xffffff,0x28000])))).toOption | none
    let h ← a.created
    let ad ← (XdndPeer.advertise s.atoms h).toOption
    let some b ← (a.state.issue (.window ad) [h]).toOption | none
    return (b.state,h)
  none

private def receive (s : ClientState) (b : ByteArray) : Option ClientState := do
  let .ready t _ next ← (s.receive (Reader.ofBytes b)).toOption | none
  guard next.atEnd
  return t

private def message (s : ClientState) (window atom flags a b c : UInt32)
    (src : UInt32 := 0x400010) (format : UInt8 := 32) (serial := s.seq.next - 1)
    (code : UInt8 := 161) : Option ClientState :=
  receive s ((Writer.empty 32).u8 code |>.u8 format |>.u16le serial.toUInt16 |>.u32le window
    |>.u32le atom |>.u32le src |>.u32le flags |>.u32le a |>.u32le b |>.u32le c).bytes

private def hover (s : ClientState) (h : Ids.Handle) (action : UInt32 := 109) :=
  message s h.id 103 0 0xfffe0032 20 action

private def translated (s : ClientState) (same : UInt8 := 1) :=
  receive s ((Writer.empty 32).u8 1 |>.u8 same |>.u16le (s.seq.next-1).toUInt16
    |>.zeros 8 |>.u16le 12 |>.u16le 5 |>.zeros 16).bytes

private def event (s : ClientState) (h : Ids.Handle) : Option ClientState := do
  let (t,none) ← s.driveXdnd (ctx h) localPoint | none
  return t

private def send (s : ClientState) : Option (ClientState × WindowRequest) := do
  let some w ← (s.issueXdnd 89).toOption | none
  guard (w.sent.entry.tag == 89 && !w.sent.entry.sync)
  return (w.state,← (WindowRequest.decode lim s.caps w.sent.bytes).toOption)

-- Independent 32-byte little-endian SendEvent bodies. Status uses data[4]
-- at byte 28, Finished v5 uses data[2] at byte 20. The setup fixture gives
-- the first allocation XID 0x200000 and uses 0x400010 for the foreign peer.
private def status (ok : Bool) : ByteArray :=
  ⟨#[33,32,0,0, 16,0,64,0, 104,0,0,0, 0,0,32,0,
     (if ok then 3 else 2),0,0,0, 0,0,0,0, 0,0,0,0, (if ok then 109 else 0),0,0,0]⟩

private def finished (successV5 : Bool) : ByteArray :=
  ⟨#[33,32,0,0, 16,0,64,0, 107,0,0,0, 0,0,32,0,
     (if successV5 then 1 else 0),0,0,0, (if successV5 then 109 else 0),0,0,0, 0,0,0,0, 0,0,0,0]⟩

private def roundTrip (version : UInt32) : Option Bool := do
  let (s,h) ← setup
  let s ← message s h.id 101 ((version <<< 24) + 1) 71 72 73
  let s ← hover s h
  let s ← event s h
  let (s,.getProperty false 0x400010 102 4 0 16) ← send s | none
  guard (send s).isNone
  let s ← receive s ((Writer.empty 48).u8 1 |>.u8 32 |>.u16le 3 |>.u32le 4 |>.u32le 4
    |>.u32le 0 |>.u32le 4 |>.zeros 12 |>.u32le 71 |>.u32le 72 |>.u32le 73 |>.u32le 110).bytes
  let s ← event s h
  let (s,.translateCoordinates 42 id x y) ← send s | none
  guard (id == h.id && x == -2 && y == 50)
  let s ← translated s
  let s ← event s h
  let (s,.sendEvent false 0x400010 0 b) ← send s | none
  guard (b == status true && (send s).isNone)
  let s ← message s h.id 106 0 21 0 0
  let s ← event s h
  let r ← s.xdnd.request?
  guard (r.position.point == ⟨12,5⟩ && r.time == 21 && r.peer.address.window == h)
  let (s,some d) ← s.driveXdnd (ctx h) localPoint
    (.selection r 0x400010 "file:///example".toUTF8) | none
  let (s,.sendEvent false 0x400010 0 b) ← send s | none
  let result := finished (version == 5)
  return b == result && d.target == r.position.target && s.xdnd.window?.isNone && (send s).isNone

private def invalid : Option Bool := do
  let (s,h) ← setup
  for bad in [message s h.id 101 0x02000000 110 0 0,
      message s h.id 101 0x06000000 110 0 0,message s h.id 101 0x05000002 110 0 0,
      message s h.id 101 0x05000000 0 0 110,message s h.id 101 0x05000000 110 0 0 h.id,
      message s h.id 101 0x05000000 110 0 0 42,message s h.id 101 0x05000000 110 0 0 1,
      message s h.id 101 0x05000000 110 0 0 0x400010 8,
      message s h.id 101 0x05000000 110 0 0 0x400010 32 1,
      message s h.id 101 0x05000000 110 0 0 0x400010 32 2 33] do
    let t ← bad
    guard t.xdnd.window?.isNone
  let w := Fields.w32 110
  for data in [ReplyData.property 32 4 4 w,.property 32 5 0 w,.property 8 4 0 w,
      .property 32 4 0 (w ++ Fields.w32 0),.property 32 4 0 (w.extract 0 3),
      .property 32 4 0 (w ++ ⟨Array.replicate 64 1⟩)] do
    guard (!XdndPeer.offersFiles lim 110 data)
  return XdndPeer.offersFiles lim 110 (.property 32 4 0 w)

private def lifetime : Option Bool := do
  let (s,h) ← setup
  let s ← message s h.id 101 0x05000000 110 0 0
  let some a ← (s.issue (.window (.createWindow 24 0 42 1 2 80 64 0 1 53
    (.ofList 0x802 [0xffffff,0x28000])))).toOption | none
  let other ← a.created
  let ad ← (XdndPeer.advertise s.atoms other).toOption
  let some b ← (a.state.issue (.window ad) [other]).toOption | none
  let s ← message b.state other.id 101 0x05000000 110 0 0 0x400011
  let s ← message s h.id 105 0 0 0 0 0x400011
  guard (s.xdnd.window? == some h && (event s other).isNone)
  let s ← event s h
  let s ← hover s h
  guard ((← hover s h).xdnd.window?.isNone && (← message s h.id 106 0 21 0 0).xdnd.window?.isNone)
  let (s,.translateCoordinates ..) ← send s | none
  let gone ← message s h.id 105 0 0 0 0
  let late ← translated gone
  guard (late.xdnd.window?.isNone && (event late h).isNone)
  let s ← translated s
  let s ← event s h
  -- The source may leave without waiting for our Status. Its event
  -- already in transit can refer to the preceding translation serial.
  let (sent,.sendEvent ..) ← send s | none
  let oldDrop ← message sent h.id 106 0 21 0 0 0x400010 32 s.seq.acknowledged
  guard (oldDrop.xdnd.window? == some h && (event oldDrop h).isNone)
  let left ← message sent h.id 105 0 0 0 0 0x400010 32 s.seq.acknowledged
  guard left.xdnd.window?.isNone
  let some dead ← (s.issue (.window (.destroyWindow h.id)) [h]).toOption | none
  let remove ← (XdndPeer.advertise s.atoms h false).toOption
  let some disabled ← (s.issue (.window remove) [h]).toOption | none
  return [dead.state,disabled.state,s.cancelXdnd,s.close].all fun t =>
    t.xdnd.window?.isNone && (send t).isNone

private def refusal : Option Bool := do
  let (s,h) ← setup
  let s ← message s h.id 101 0x05000000 110 0 0
  let s ← event s h
  for (same,action) in [(0,109),(1,108),(1,109)] do
    let t ← hover s h action
    let (t,.translateCoordinates ..) ← send t | none
    let t ← translated t same
    let t ← event t h
    let deny := {ctx h with accepts := fun _ _ => false}
    let (t,_) ← t.driveXdnd (if same == 1 && action == 109 then deny else ctx h) localPoint .repair
    let (t,.sendEvent false 0x400010 0 b) ← send t | none
    guard (b == status false)
    let t ← message t h.id 106 0 21 0 0
    let t ← event t h
    guard t.xdnd.request?.isNone
    let (_,.sendEvent false 0x400010 0 b) ← send t | none
    guard (b == finished false)
  return true

private def barrier : Option Bool := do
  let (s,h) ← setup
  let s ← message s h.id 101 0x05000001 71 72 73
  let mut t ← event s h
  for _ in [:13] do
    let some w ← (t.issue (.graphics .noOperation)).toOption | none
    t := w.state
  let some forced ← t.issueXdnd.toOption | none
  guard (forced.sent.entry.sync && forced.sent.serial == 16 && (send forced.state).isNone)
  let resumed ← receive forced.state ((Writer.empty 32).u8 1 |>.u8 0 |>.u16le 16 |>.zeros 28).bytes
  let (_,.getProperty false 0x400010 102 4 0 16) ← send resumed | none
  return true

-- Issue #47. The source closed while we asked for its types, or before Finished.
private def vanished : Option Bool := do
  let (s,h) ← setup
  let survive := fun (s : ClientState) (serial : Nat) (major : UInt8) (peer : UInt32) => do
    let .ready t .ignored next ← (s.receivePeers (Reader.ofBytes ((Writer.empty 32).u8 0 |>.u8 3
      |>.u16le serial.toUInt16 |>.u32le peer |>.u16le 0 |>.u8 major |>.zeros 21).bytes)).toOption | none
    guard (next.atEnd && !t.closed && t.ids.live h)
    return t
  let first ← event (← message s h.id 101 0x05000001 71 72 73) h
  let (asked,.getProperty ..) ← send first | none
  let t ← survive asked (asked.seq.next-1) 20 0x400010
  guard (t.xdnd.window?.isNone && (send t).isNone)
  -- The window still takes drops, and an error about the old source leaves a new drag alone.
  let ended ← message asked h.id 105 0 0 0 0
  let next ← message ended h.id 101 0x05000000 110 0 0 0x400011
  let kept ← survive next (next.seq.next-1) 20 0x400010
  return kept.xdnd.window? == some h &&
    (← message t h.id 101 0x05000000 110 0 0 0x400011).xdnd.window? == some h

/-- Synthetic wire transcripts through real Client operations and Xdnd.step. -/
def suite : Suite where
  name := "x11.xdndPeer"
  run := do
    let a ← expect "type query, translation, status, conversion ticket and Finished"
      ([3,4,5].all fun version => roundTrip version == some true)
    let b ← expect "invalid enters and incomplete properties" (invalid == some true)
    let c ← expect "foreign source, competing enters, leave and retirement" (lifetime == some true)
    let d ← expect "wrong screen, unsupported action and stale hit" (refusal == some true)
    let e ← expect "forced synchronization and retry" (barrier == some true)
    let f ← expect "a source that closed ends only its own drag" (vanished == some true)
    return a+b+c+d+e+f

end Tests.X11.XdndPeer

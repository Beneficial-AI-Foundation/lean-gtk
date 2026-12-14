import LeanGtk.Backend.X11.Windows
import Tests.Kit.Suite

/-! # Session-level RandR discovery and invalidation (Plan.md §4.10 B-1, B-3, B-6) -/

namespace Tests.X11.RandRSession
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def lim := {Limits.default with eventQueue := 18, displayReply := 128}
private abbrev S := MultiSession.State lim
private def cfg : Startup.Config := {title := "Test",size := ⟨200,100⟩}

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def packet (p : Array UInt8) : ByteArray :=
  ⟨p ++ Array.replicate (32-p.size) 0⟩

private def feed (s : S) (b : ByteArray) : Option S := do
  let .ready t _ [] next ← (s.receive (Reader.ofBytes b)).toOption | none
  guard (next.atEnd && !t.client.closed)
  return t

private def send (s : S) (op : UInt8) (serial : Nat) : Option S := do
  let some w ← s.poll.toOption | none
  guard (w.bytes[0]? == some op && w.serial == serial && !w.retry)
  return w.state

private def query : Option S := do
  let client ← (Client.start lim info).toOption
  guard (!(client.issue (.randr ⟨140,90⟩ 42 none .queryVersion)).isOk)
  let mut s ← (MultiSession.start cfg client).toOption
  for i in [1:10] do
    s ← send s 16 i
    s ← feed s (packet #[1,0,i.toUInt8,0,0,0,0,0,100+i.toUInt8])
  s ← send s 98 10
  s ← send s 20 11
  s ← feed s (packet #[1,0,10])
  s ← feed s (packet #[1,8,11,0,3,0,0,0,31,0,0,0,0,0,0,0,12] ++ "Xft.dpi:144\n".toUTF8)
  let some w ← s.poll.toOption | none
  guard (w.bytes.data == #[98,0,4,0,5,0,0,0,82,65,78,68,82,0,0,0] && w.serial == 12)
  return w.state

private def version : Option S := do
  let s ← feed (← query) (packet #[1,0,12,0,0,0,0,0,1,140,90])
  let some w ← s.poll.toOption | none
  guard (w.bytes.data == #[140,0,3,0,1,0,0,0,5,0,0,0] && w.serial == 13)
  return w.state

private def keyboard (s : S) : Option S := do
  let n := s.client.seq.next
  let s ← send s 101 n
  let s ← send s 119 (n+1)
  let s ← feed s (packet #[1,2,n.toUInt8,0,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  let s ← feed s (packet #[1,0,(n+1).toUInt8])
  guard (s.ready && s.canOpen && s.scale.factor == 3/2)
  return s

private def fallback : Bool := Id.run do
  let some q := query | return false
  let some absent := feed q (packet #[1,0,12]) >>= keyboard | return false
  let some v := version | return false
  let some old := feed v (packet #[1,0,13,0,0,0,0,0,1,0,0,0,4]) >>= keyboard | return false
  return absent.monitors.isNone && old.monitors.isNone && old.client.monitors.selected.isNone &&
    !(q.receive (Reader.ofBytes (packet #[1,0,12,0,0,0,0,0,1,140,60]))).isOk &&
    !(v.client.issue (.randr ⟨140,90⟩ 42 (some ⟨1,5⟩) .getMonitors)).isOk

private def active (s : S) : Option S := do
  let some w ← s.poll.toOption | none
  guard (w.bytes.data == #[140,42,3,0,42,0,0,0,1,0,0,0])
  return w.state

private def waiting : Option S := do
  let s ← feed (← version) (packet #[1,0,13,0,0,0,0,0,1,0,0,0,5])
  let some w ← s.poll.toOption | none
  guard (w.bytes.data == #[140,4,3,0,42,0,0,0,71,0,0,0] && w.serial == 14)
  active w.state

private def snapshot (seq time : UInt8) : ByteArray :=
  packet #[1,0,seq,0,7,0,0,0,time,0,0,0,1,0,0,0,1] ++
    ⟨#[11,0,0,0,1,0,1,0, 0,0,0,0,192,3,224,1,254,0,0,0,127,0,0,0,21,0,0,0]⟩

private def correlation : Bool := Id.run do
  let some s := waiting | return false
  let bytes := snapshot 15 7
  for i in [:bytes.size] do
    let .ok (.need _) := s.receive (Reader.ofBytes (bytes.extract 0 i)) | return false
  for bad in [snapshot 14 7,snapshot 16 7,bytes.set! 12 2,
      packet #[0,2,15,0,0,0,0,0,4,0,140],packet #[0,2,15,0,0,0,0,0,42,0,141]] do
    if (s.receive (Reader.ofBytes bad)).isOk then return false
  for (n,minor) in [(14,4),(15,42)] do
    let err := packet #[0,2,n,0,0,0,0,0,minor,0,140]
    let .ok (.ready dead (.response d) [] _) := s.receive (Reader.ofBytes err) | return false
    if !dead.client.closed || d.state.acknowledged != n.toNat then return false
  let .ok (.ready t _ [] tail) := s.receive (Reader.ofBytes (bytes ++ bytes)) | return false
  return tail.remaining == bytes.size && t.client.seq.acknowledged == 15 &&
    !(t.receive tail).isOk && !(s.client.issue (.randr ⟨140,90⟩ 43 (some ⟨1,5⟩) .getMonitors)).isOk

private def change (seq : UInt8) (root : UInt8 := 42) (code : UInt8 := 91) : ByteArray :=
  packet #[code,5,seq,0,0,0,0,0,root]

private def refresh : Bool := Id.run do
  let some s := waiting >>= (feed · (snapshot 15 7)) >>= keyboard | return false
  let some first := s.monitors | return false
  let #[m] := first.monitors | return false
  if first.timestamp != 7 || m.width != 960 || m.outputs != #[21] then return false
  for bad in [change 17 43,change 17 42 219,change 16,change 18,change 17 42 92] do
    let some same := feed s bad | return false
    if same.pending != 0 then return false
  let mut t := s
  for _ in [:80] do
    let some next := feed t (change 17) | return false
    t := next
  if t.pending != 1 then return false
  let some u := active t | return false
  t := u
  for _ in [:80] do
    let some next := feed t (change 18) | return false
    t := next
  if t.pending != 0 then return false
  let some stale := feed t (snapshot 18 8) | return false
  if stale.monitors != some first || stale.pending != 1 then return false
  let some fresh := active stale >>= (feed · (snapshot 19 9)) | return false
  let some empty := feed fresh (change 19) >>= active >>= (feed · (packet #[1,0,20])) | return false
  return fresh.monitors.map (·.timestamp) == some 9 && fresh.pending == 0 && fresh.ready &&
    empty.monitors.any (·.monitors.isEmpty) && empty.scale.factor == 3/2 && empty.canOpen

/-- Exercise the real job queue, serial matching and root filter with a simulated peer. -/
def suite : Suite where
  name := "x11.randrSession"
  run := do
    let a ← expect "absent or old RandR keeps Xft scale" fallback
    let b ← expect "subscription, serial, minor opcode and packet bounds" correlation
    let c ← expect "coalesce changes and discard superseded snapshots" refresh
    return a+b+c

end Tests.X11.RandRSession

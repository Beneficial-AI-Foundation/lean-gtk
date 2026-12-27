import LeanGtk.Backend.X11.Client
import Tests.Kit.Suite

/-! # Selection peer byte-stream transcripts (Plan.md §4.10 B-3, B-4, B-5, B-7) -/

namespace Tests.Backend.SelectionPeer
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Client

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

private def startClient (lim : Limits := .default) :=
  (connect lim (Reader.ofBytes packet)).toOption.map Prod.fst

private def frame (bytes : Array UInt8) : ByteArray :=
  ⟨bytes ++ Array.replicate (32 - bytes.size) 0⟩

private def reader (bytes : Array UInt8) := Reader.ofBytes (frame bytes)

private def create : Sequence.Operation :=
  .window (.createWindow 24 0 42 1 2 80 64 0 1 53 (.ofList 0x802 [0xffffff,0x28000]))

private abbrev Conn := State Limits.default

private def openWindow : Option (Conn × Ids.Handle) := do
  let s ← startClient
  let some a ← (s.issue create).toOption | none
  let cache : Atoms.Cache Limits.default := {
    entries := [("CLIPBOARD".toUTF8,100),("TARGETS".toUTF8,101),
      ("UTF8_STRING".toUTF8,102),("INCR".toUTF8,103)]
    entryBound := by decide
    bytesBound := by decide }
  return ({a.state with atoms := cache},← a.created)

private def request (peer : UInt32 := 0x400000) (target : UInt32 := 102)
    (property : UInt32 := 110) (code : UInt8 := 30) (serial : UInt16 := 1)
    (owner : UInt32 := 0x200000) : Reader :=
  Reader.ofBytes ((Writer.empty 32).u8 code |>.u8 0 |>.u16le serial |>.u32le 123
    |>.u32le owner |>.u32le peer |>.u32le 100 |>.u32le target |>.u32le property |>.zeros 4).bytes

private def deletion (serial : UInt16) (atom : UInt32 := 110) (code : UInt8 := 28)
    (deleted : UInt8 := 1) (window : UInt32 := 0x400000) : Reader :=
  Reader.ofBytes ((Writer.empty 32).u8 code |>.u8 0 |>.u16le serial |>.u32le window
    |>.u32le atom |>.u32le 130 |>.u8 deleted |>.zeros 15).bytes

private def consume (s : Conn) (r : Reader) : Option Conn := do
  let .ready t _ rest ← (s.receive r).toOption | none
  guard rest.atEnd
  return t

private def send (s : Conn) (tag : Nat := 77) : Option (Conn × Wire.WindowRequest) := do
  let some w ← (s.issueSelection tag).toOption | none
  guard (w.sent.serial == s.seq.next && w.sent.entry.tag == tag &&
    w.state.seq.pending == s.seq.pending ++ [w.sent.entry])
  return (w.state,← (Wire.WindowRequest.decode .default s.caps w.sent.bytes).toOption)

private def notify (op : Wire.WindowRequest) (property : UInt32) (target : UInt32 := 102)
    (peer : UInt32 := 0x400000) : Bool := Id.run do
  let .sendEvent false destination 0 bytes := op | return false
  let .ok (e,next) := Wire.ServerEvent.read .default (.ofBytes bytes) | return false
  let .selectionNotify 123 w 100 t p := e.data | return false
  return next.atEnd && destination == peer && w == peer && t == target && p == property

private def answer (s : Conn) (owner : Ids.Handle) (text : String) : Option Conn := do
  let value ← (Clipboard.decode .default text.toUTF8).toOption
  (s.answerSelection owner (some {clipboard := some value})).toOption

private def inactive (s : Conn) : Bool :=
  match s.issueSelection with
  | .ok none => true
  | _ => false

private def guardInputs : Bool := Id.run do
  let some (s,h) := openWindow | return false
  for frame in [request 0,request 1,request 42,request 44,request 53,request 0x200007,
      request 0x80000000,request (code := 158),request (serial := 0),request (serial := 2),
      request (owner := 0x200001),request (target := 0)] do
    let some t := consume s frame | return false
    if t.peers.count != 0 || (answer t h "test").isSome || !inactive t then return false
  let some t := consume s (request (peer := 0x400000)) | return false
  let some a := t.peers.request? | return false
  let op := Wire.WindowRequest.sendEvent false a.peer 0 (a.notification true)
  return (answer t {h with birth := 0} "bad").isNone &&
    !(t.issue (.window op) [h]).isOk &&
    !(t.issue (.window (.changeProperty 0 a.peer 110 102 8 "x".toUTF8)) [h]).isOk &&
    !(t.issue (.window (.changeWindowAttributes a.peer (.ofList 0x800 [0x400000]))) [h]).isOk

private def direct : Bool := Id.run do
  let some (s,h) := openWindow | return false
  let some pending := consume s (request (property := 0)) | return false
  let some ready := answer pending h "ok" | return false
  if (answer ready h "overwrite").isSome then return false
  let some (a,.changeProperty 0 0x400000 102 102 8 bytes) := send ready | return false
  let .ok (some query) := a.issue (.window .getInputFocus) | return false
  let some (b,.getInputFocus) := send query.state | return false
  let some other := consume b (reader #[1,0,3]) | return false
  let .ok (.ready c (.response d) _) := other.receive (reader #[1,0,4]) | return false
  let some (done,op) := send c | return false
  let .ok (.ready bad (.response err) _) := b.receive (reader #[0,3,2,0,0,0,64,0,0,0,18])
    | return false
  return bytes == "ok".toUTF8 && inactive b && inactive other && d.entry.tag == 77 &&
    notify op 102 && done.peers.count == 0 && inactive done &&
    bad.closed && bad.peers.count == 0 && err.entry.tag == 77 && !bad.issueSelection.isOk

private def incrStart : Option (Conn × Ids.Handle) := do
  let (s,h) ← openWindow
  let small := {s with info := {s.info with maxRequestLength := 11}}
  let pending ← consume small (request (peer := 0x400000))
  let ready ← answer pending h "01234567890123456789abc"
  let (a,.changeWindowAttributes 0x400000 v) ← send ready | none
  guard (v == .ofList 0x800 [0x420000])
  let (b,.changeProperty 0 0x400000 110 103 32 n) ← send a | none
  guard (n == (⟨#[23,0,0,0]⟩ : ByteArray))
  let (c,.getInputFocus) ← send b | none
  let d ← consume c (reader #[1,0,4])
  let (e,op) ← send d
  guard (notify op 110)
  return (e,h)

private def unwatch (s : Conn) : Bool := Id.run do
  let some (t,.changeWindowAttributes 0x400000 v) := send s | return false
  return v == .ofList 0x800 [0] && inactive t && t.peers.count == 0

private def incr : Bool := Id.run do
  let some (s,_) := incrStart | return false
  for event in [deletion 4,deletion 5 111,deletion 5 110 156,deletion 5 110 28 0,
      deletion 5 110 28 1 0x400001] do
    let some t := consume s event | return false
    if !inactive t then return false
  let .ok (.ready first .ignored _) := s.receive (deletion 5) | return false
  let some duplicate := consume first (deletion 5) | return false
  let some (a,.changeProperty 0 0x400000 110 102 8 bytes) := send duplicate | return false
  let some stale := consume a (deletion 5) | return false
  let some second := consume a (deletion 6) | return false
  let some (b,.changeProperty 0 0x400000 110 102 8 tail) := send second | return false
  let some last := consume b (deletion 7) | return false
  let some (done,.changeProperty 0 0x400000 110 102 8 zero) := send last | return false
  return inactive stale && bytes == "01234567890123456789".toUTF8 &&
    tail == "abc".toUTF8 && zero.isEmpty && unwatch done

private def revoked : Bool := Id.run do
  let some (s,h) := incrStart | return false
  let .ok (some destroy) := s.issue (.window (.destroyWindow h.id)) [h] | return false
  let .ok (some release) := s.issue (.window (.setSelectionOwner 0 100 0)) | return false
  let .ok (some other) := s.issue (.window (.setSelectionOwner 0 1 0)) | return false
  if !unwatch release.state || !inactive other.state then return false
  let some after := consume destroy.state (deletion 6) | return false
  let some lost := consume s (reader #[29,0,5,0,200,0,0,0,0,0,32,0,100]) | return false
  let some spoof := consume s (reader #[157,0,5,0,200,0,0,0,0,0,32,0,100]) | return false
  let some overlap := consume s (request 0x400001 (serial := 5)) | return false
  let some (t,op) := send overlap | return false
  return unwatch after && unwatch lost && inactive spoof && unwatch s.cancelSelection &&
    s.close.peers.count == 0 && overlap.peers.count == 2 && notify op 0 102 0x400001 &&
    inactive t && t.peers.count == 1

private def limits : Bool := Id.run do
  let some s := startClient {Limits.default with eventQueue := 2} | return false
  let .ok (some w) := s.issue create | return false
  let some owner := w.created | return false
  let .ok (.ready a _ _) := w.state.receive (request (peer := 0x400000)) | return false
  let .ok (.ready b _ _) := a.receive (request 0x400001) | return false
  let .error (.limitExceeded .eventQueue 3 2) := b.receive (request 0x400002) | return false
  let .ok decline := b.answerSelection owner none | return false
  let .ok (some barrier) := decline.issueSelection | return false
  let .ok none := barrier.state.issueSelection | return false
  let .ok (.ready unlocked (.response d) _) := barrier.state.receive (reader #[1,0,2])
    | return false
  let .ok (some retry) := unlocked.issueSelection | return false
  let .ok op := Wire.WindowRequest.decode .default s.caps retry.sent.bytes | return false
  return barrier.sent.entry.sync && d.entry.sync && unlocked.peers.count == 2 &&
    notify op 0 && retry.state.peers.count == 1

private def unsupported : Bool := Id.run do
  let some (s,h) := openWindow | return false
  let some unknown := consume s (request (target := 250)) | return false
  let some r := answer unknown h "not for this target" | return false
  let some (done,op) := send r | return false
  let some pending := consume s (request (target := 101)) | return false
  let some ready := answer pending h "text" | return false
  let some (_,.changeProperty 0 0x400000 110 4 32 data) := send ready | return false
  return notify op 0 250 && inactive done &&
    data == (⟨#[101,0,0,0,102,0,0,0]⟩ : ByteArray)

-- A BadWindow (3), BadAtom (5) or BadAlloc (11) packet for one request.
private def failure (code : UInt8) (serial : UInt16) (detail : UInt32) (major : UInt8) : Reader :=
  Reader.ofBytes ((Writer.empty 32).u8 0 |>.u8 code |>.u16le serial |>.u32le detail
    |>.u16le 0 |>.u8 major |>.zeros 21).bytes

private def survive (s : Conn) (r : Reader) : Option Conn := do
  let .ready t .ignored next ← (s.receivePeers r).toOption | none
  guard (next.atEnd && !t.closed && t.ids.rows.length == s.ids.rows.length)
  return t

-- Issue #47. The requestor closed before the text, or in the middle of a long transfer.
private def vanished : Option Bool := do
  let (s,h) ← openWindow
  let pending ← consume s (request (peer := 0x400000))
  let (sent,.changeProperty 0 0x400000 ..) ← send (← answer pending h "ok") | none
  for code in [3,5,11] do
    let t ← survive sent (failure code 2 0x400000 18)
    guard (t.peers.count == 0 && inactive t && t.ids.live h)
    -- The next program still gets the text.
    let again ← consume t (request (peer := 0x400001) (serial := 2))
    let (_,.changeProperty 0 0x400001 _ _ 8 bytes) ← send (← answer again h "ok") | none
    guard (bytes == "ok".toUTF8)
  let (long,_) ← incrStart
  -- A window that is gone has no watch left. After another error the watch is removed.
  guard ((← survive long (failure 3 5 0x400000 25)).peers.count == 0)
  guard (unwatch (← survive long (failure 11 5 0x400000 25)))
  let chunk ← consume long (deletion 5)
  let (chunk,.changeProperty ..) ← send chunk | none
  guard ((← survive chunk (failure 3 6 0x400000 18)).peers.count == 0)
  -- Closed while we wait for it to take a part: the slot is free at once, and only a real event
  -- about this window counts.
  let destroyed := fun (code : UInt8) (window : UInt32) => Reader.ofBytes ((Writer.empty 32).u8 code
    |>.u8 0 |>.u16le 5 |>.u32le window |>.u32le window |>.zeros 20).bytes
  guard ((← consume long (destroyed 17 0x400000)).peers.count == 0)
  guard ((← consume long (destroyed 17 0x400001)).peers.watching? == some 0x400000)
  guard ((← consume long (destroyed 145 0x400000)).peers.watching? == some 0x400000)
  -- The refusal of a second requestor fails. The first transfer goes on.
  let (other,op) ← send (← consume long (request 0x400001 (serial := 5)))
  guard (notify op 0 102 0x400001)
  let kept ← survive other (failure 3 6 0x400001 25)
  let next ← consume kept (deletion 6)
  let (_,.changeProperty 0 0x400000 110 102 8 bytes) ← send next | none
  return bytes == "01234567890123456789".toUTF8

-- Errors about our own window and the root still close the connection.
private def ours : Option Bool := do
  let (s,h) ← openWindow
  let own ← (← (s.issue (.window (.changeProperty 0 h.id 39 31 8 "x".toUTF8)) [h]).toOption)
  let .ready a (.response _) _ ← (own.state.receivePeers (failure 3 2 h.id 18)).toOption | none
  let query ← (← (s.issue (.window (.getProperty false 42 39 31 0 1))).toOption)
  let .ready b (.response _) _ ← (query.state.receivePeers (failure 3 2 42 20)).toOption | none
  return a.closed && b.closed && a.peers.count == 0

/-- Scope, sequencing and cleanup of ICCCM selection replies. -/
def suite : Suite where
  name := "x11.selectionPeer"
  run := do
    let a ← expect "real live-owner events only, no general authority" guardInputs
    let b ← expect "check before notify, matched error revokes" direct
    let c ← expect "INCR delete gate, chunking, termination and watch removal" incr
    let d ← expect "revocation, spoof resistance and concurrent refusal" revoked
    let e ← expect "bounded backlog and forced sync retry" limits
    let f ← expect "unknown targets refused, TARGETS uses ATOM" unsupported
    let g ← expect "a requestor that closed ends only its own transfer" (vanished == some true)
    let h ← expect "errors about our own window and the root stay terminal" (ours == some true)
    return a+b+c+d+e+f+g+h

end Tests.Backend.SelectionPeer

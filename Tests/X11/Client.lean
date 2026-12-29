import LeanGtk.Backend.X11.Client
import Tests.Kit.Suite

/-! # X11 connection transcript tests (Plan.md §4.10 B-3, B-4, B-5) -/

namespace Tests.X11.Client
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

private def stream : Bool := Id.run do
  let short := Reader.ofBytes (packet.extract 0 9)
  let .ok missing := setupNeed .default short | return false
  let .ok r := Client.append .default short (packet.extract 9 packet.size ++ frame #[34,0,0,0,1])
    | return false
  let .ok (s,r) := connect .default r | return false
  let .ok (.ready s (.mapping 0 _) endReader) := s.receive r | return false
  let .ok (some a) := s.issue create | return false
  let some w := a.created | return false
  let .ok (some b) := a.state.issue (.window (.mapWindow w.id)) [w] | return false
  let .ok (some c) := b.state.issue (.window .getInputFocus) [] 87 | return false
  let bytes := frame #[12,0,2,0,0,0,32,0,0,0,0,0,80,0,64,0] ++ frame #[1,0,3]
  let frag := Reader.ofBytes (bytes.extract 0 7)
  let .ok (.need 1) := c.state.receive frag | return false
  let .ok more := Client.append .default frag (bytes.extract 7 9) | return false
  let .ok (.need 23) := c.state.receive more | return false
  let .ok whole := Client.append .default more (bytes.extract 9 bytes.size) | return false
  let .ok (.ready t (.window hw 2 _) tail) := c.state.receive whole | return false
  let .ok (.ready u (.response d) rest) := t.receive tail | return false
  let .ok (some destroy) := u.issue (.window (.destroyWindow w.id)) [w] | return false
  let .ok (.ready v .ignored _) := destroy.state.receive (reader #[17,0,4,0,0,0,32,0,0,0,32])
    | return false
  let .ok (some sync) := v.issue (.window .getInputFocus) | return false
  let .ok (.ready z (.response _) _) := sync.state.receive (reader #[1,0,5]) | return false
  return missing == packet.size - 9 && endReader.atEnd && a.bytes[0]? == some 1 &&
    hw == w && t.seq.count == 3 && tail.remaining == 32 && d.entry.tag == 87 &&
    u.seq.count == 0 && u.ids.acknowledged == 3 && rest.atEnd && v.ids.rows.length == 1 &&
    !(v.issue (.window (.mapWindow w.id)) [w]).isOk && z.ids.rows.isEmpty && !z.closed

private def atoms : Bool := Id.run do
  let some s := startClient | return false
  let name := "WM_DELETE_WINDOW".toUTF8
  let .ok (.sent a) := s.intern name 9 | return false
  let .ok (.sent b) := a.state.intern "other".toUTF8 9 true | return false
  if (b.state.receive (reader #[1,0,2])).isOk then return false
  let .ok (.ready t (.response _) _) := b.state.receive (reader #[1,0,1,0,0,0,0,0,202])
    | return false
  let .ok (.ready u (.response _) _) := t.receive (reader #[1,0,2]) | return false
  let .ok (.cached 202) := u.intern name | return false
  let .ok (.sent c) := u.intern "other".toUTF8 | return false
  return u.atoms.name? 202 == some name && u.atoms.pending.isEmpty &&
    u.atoms.entries.length == 1 && c.out.sent.serial == 3 &&
    !(c.state.receive (reader #[1,0,3,0,0,0,0,0,202])).isOk

private def extension : Bool := Id.run do
  let some s := startClient | return false
  let enable := Sequence.Operation.graphics (.bigRequestsEnable 135)
  if (s.issue enable).isOk then return false
  let .ok (some a) := s.issue queryBig | return false
  let .ok (.ready t _ _) := a.state.receive (reader #[1,0,1,0,0,0,0,0,1,135]) | return false
  let .ok (some b) := t.issue enable | return false
  let .ok (.ready u _ _) := b.state.receive (reader #[1,0,2,0,0,0,0,0,0,0,1]) | return false
  return u.caps.big == some 65536 && !(u.issue enable).isOk &&
    !(t.issue (.graphics (.bigRequestsEnable 136))).isOk

-- Each query goes through the client's own issued-serial tracking. Use
-- distinct valid event bases so the only conflicting field is the opcode.
private structure Probe where
  name : String
  query : Sequence.Operation
  event : UInt8
  installed : Client.State Limits.default → Option UInt8

private def probes : List Probe :=
  [⟨"BIG-REQUESTS",queryBig,0,fun c => c.big.opcode⟩,
   ⟨"RandR",.graphics RandR.query,90,fun c => c.monitors.extension?.map (·.opcode)⟩,
   ⟨"MIT-SHM",.graphics Shm.query,80,fun c => c.shm.extension?.map (·.opcode)⟩,
   ⟨"Present",.graphics PresentExt.query,0,fun c => c.present.extension?.map (·.opcode)⟩,
   ⟨"XKB",queryKeyboard,85,fun c => c.xkb.extension?.map (·.opcode)⟩]

private def Probe.answer (p : Probe) (serial opcode : UInt8) : Reader :=
  reader #[1,0,serial,0,0,0,0,0,1,opcode,p.event,150]

-- Core QueryExtension itself and the last core code must fail. The first
-- extension code is valid on the identical connection and request.
private def rangeCheck (p : Probe) : Bool := Id.run do
  let some s := startClient | return false
  let .ok (some w) := s.issue p.query | return false
  let .error (.protocol ..) := w.state.receiveKeyed (p.answer 1 98) | return false
  let .error (.protocol ..) := w.state.receiveKeyed (p.answer 1 127) | return false
  let .ok (.ready t (.response d) rest) := w.state.receiveKeyed (p.answer 1 128) | return false
  return w.bytes[0]? == some 98 && !w.retry && d.state.acknowledged == 1 &&
    !t.closed && rest.atEnd && p.installed t == some 128

-- Keep both queries outstanding. A duplicate assignment must fail in
-- either order, including when the newly answered extension is checked
-- earlier than the incumbent in the client's reply handler.
private def separated (a b : Probe) : Bool := Id.run do
  let some s := startClient | return false
  let .ok (some x) := s.issue a.query | return false
  let .ok (some y) := x.state.issue b.query | return false
  let .ok (.ready t (.response _) tail) := y.state.receiveKeyed (a.answer 1 128) | return false
  if !tail.atEnd || a.installed t != some 128 || (b.installed t).isSome then return false
  let .error (.protocol _ "conflicting extension opcodes") :=
    t.receiveKeyed (b.answer 2 128) | return false
  let .ok (.ready u (.response d) rest) := t.receiveKeyed (b.answer 2 255) | return false
  return !u.closed && rest.atEnd && d.state.acknowledged == 2 && u.seq.count == 0 &&
    a.installed u == some 128 && b.installed u == some 255

private def errors : Bool := Id.run do
  let some s := startClient | return false
  let .ok (some a) := s.issue create [] 41 | return false
  let .ok (.ready t (.response d) _) := a.state.receive (reader #[0,3,1,0,0,0,0,0,0,0,1])
    | return false
  let .ok (.ready u (.window _ 1 _) _) := a.state.receive (reader #[17,0,1,0,0,0,32,0,0,0,32])
    | return false
  let .ok (.ready _ .ignored _) := a.state.receive (reader #[12,0,0,0,0,0,32]) | return false
  return t.closed && u.closed && d.entry.tag == 41 && !(t.issue create).isOk &&
    !(t.receive (reader #[34])).isOk && !(a.state.receive (reader #[0,3,1,0,0,0,0,0,0,0,2])).isOk &&
    !(s.receive (reader #[1,0,1,0,255,255,255,255])).isOk &&
    !(Client.append {Limits.default with displayReply := 32} (reader #[1]) ⟨#[1]⟩).isOk

private def sync : Bool := Id.run do
  let some s := startClient {Limits.default with eventQueue := 2} | return false
  let .ok (some a) := s.issue (.graphics .noOperation) | return false
  let .ok (some b) := a.state.issue create | return false
  let .ok none := b.state.issue create | return false
  let .ok (.ready u (.response d) _) := b.state.receive (reader #[1,0,2]) | return false
  let .ok (some c) := u.issue create | return false
  return b.retry && b.created.isNone && d.entry.sync && c.created.map Ids.Handle.birth == some 3

/-- End-to-end synthetic connection tests over split and concatenated frames. -/
def suite : Suite where
  name := "x11.client"
  run := do
    let a ← expect "split stream, events and acknowledgments" stream
    let b ← expect "correlated atom cache" atoms
    let c ← expect "BIG enable provenance" extension
    let d ← expect "terminal errors and stale events" errors
    let e ← expect "retry after barrier" sync
    let mut failures := a+b+c+d+e
    for first in probes do
      failures := failures + (← expect s!"{first.name} opcode range" (rangeCheck first))
      for second in probes do
        if first.name != second.name then
          failures := failures + (← expect s!"{first.name} then {second.name} opcode separation"
            (separated first second))
    return failures

end Tests.X11.Client

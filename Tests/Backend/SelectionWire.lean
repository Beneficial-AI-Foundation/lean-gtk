import LeanGtk.Backend.X11.Windows
import Tests.Kit.Suite

/-! # Selection transaction transcripts (Plan.md §4.10 B-2 through B-8) -/

namespace Tests.Backend.SelectionWire
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.MultiSession
open WindowRoster (Owner)

private def lim := {Limits.default with eventQueue := 24, clipboard := 256}
private abbrev S := MultiSession.State lim
private def cfg : Startup.Config := {title := "Test",size := ⟨200,100⟩}
private def first : Owner := ⟨.main,1⟩
private def other : Owner := ⟨.named "other",1⟩

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},32,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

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

private def feed (s : S) (b : ByteArray) : Option (S × Events) := do
  let .ready t _ events next ← (s.receive (Reader.ofBytes b)).toOption | none
  guard next.atEnd
  return (t,events)

private structure Trace where
  state : S
  codes : List UInt8
  events : Events
  packets : Array ByteArray

-- A strict peer consumes each complete packet before replying, including
-- forced sequence barriers. An unexpected stall or excessive traffic fails.
private def pump (s : S) : Option Trace := do
  let mut state := s
  let mut packets := #[]
  let mut codes := #[]
  let mut events := #[]
  for _ in [:100] do
    let some w ← state.poll.toOption | do
      guard (state.pending == 0 && !state.writable)
      return ⟨state,codes.toList,events.toList,packets⟩
    let code ← w.bytes[0]?
    guard (w.serial == state.client.seq.next && w.bytes.size ≤ lim.displayReply)
    if w.retry then
      guard (code == 43 && w.owner.isNone && !w.mapped && w.state.pending == state.pending)
    else
      guard (w.mapped == (code == 8))
      codes := codes.push code
      packets := packets.push w.bytes
    state := w.state
    if let some bytes := reply code w.serial.toUInt8 w.bytes then
      let (next,raw) ← feed state bytes
      events := events ++ raw.toArray
      state := next
  none

private def launch (base : UInt32 := 256) (mask : UInt32 := 15) : Option S := do
  let client ← (Client.start lim {info with resourceBase := base,resourceMask := mask}).toOption
  let start ← (MultiSession.start cfg client).toOption
  let s ← pump start
  let w ← (s.state.openWindow first "Main").toOption
  let live ← pump w
  guard live.state.ready
  return live.state.selectionTick 10

private def last (s : S) := (s.client.seq.next-1).toUInt16

private def packetIn (s : S) (bytes : ByteArray) : Option S := do
  let (next,[]) ← feed s bytes | none
  return next

private def header (s : S) (code : UInt8) : Writer :=
  (Writer.empty 32).u8 code |>.u8 0 |>.u16le (last s)

private def ack (s : S) (value : UInt32 := 0) : Option S :=
  packetIn s ((header s 1).zeros 4 |>.u32le value |>.zeros 20).bytes

private def property (s : S) (id atom time : UInt32) (code : UInt8 := 28)
    (deleted : UInt8 := 0) : Option S :=
  packetIn s ((header s code).u32le id |>.u32le atom |>.u32le time |>.u8 deleted |>.zeros 15).bytes

private def send (s : S) : Option (S × WindowRequest) := do
  let mut next := s
  for _ in [:2] do
    guard next.selectionWritable
    let some w ← next.pollSelection.toOption | none
    guard (w.sent.serial == next.client.seq.next && w.sent.bytes.size ≤ lim.displayReply)
    let op ← (WindowRequest.decode lim next.client.caps w.sent.bytes).toOption
    if w.sent.entry.sync then
      guard (op == .getInputFocus)
      next ← ack w.state
    else return (w.state,op)
  none

private def intern (s : S) : Option S := do
  let mut client := s
  for name in SelectionWire.names, i in [:6] do
    if (client.client.atoms.lookup name).isSome then continue
    let (next,.internAtom false word) ← send client | none
    guard (name == word)
    client ← ack next (150+i.toUInt32)
  return client

private def claim (s : S) (text : String) (channel : Clipboard.Channel := .clipboard)
    (time : UInt32 := 80) : Option S := do
  let slot ← s.lookup first
  let payload ← (Clipboard.decode lim text.toUTF8).toOption
  let q ← (s.submitSelection first 11 channel (.claim payload)).toOption
  guard (!(q.submitSelection first 12 .clipboard (.read .utf8)).isOk)
  let (a,.changeProperty 0 h 154 31 8 _) ← send (← intern q) | none
  guard (h == slot.window.id)
  let spoof ← property a h 154 time 156
  guard (!spoof.selectionWritable)
  let (b,.setSelectionOwner w sel stamp) ← send (← property spoof h 154 time) | none
  guard (w == h && sel == (if channel == .primary then 1 else 150) && stamp == time)
  let (c,.getSelectionOwner ch) ← send b | none
  guard (ch == sel && c.takeSelection.isNone)
  let some (result,next) := (← ack c h).takeSelection | none
  let .ok .owned := result.result | none
  guard (result.owner == first && result.tag == 11 && result.channel == channel &&
    next.selections.owner? channel == some slot.window)
  return next

private def reading (s : S) (channel : Clipboard.Channel := .clipboard)
    (target : Selection.Target := .utf8) : Option (S × UInt32) := do
  let q ← (s.submitSelection first 23 channel (.read target)).toOption
  guard (!q.canOpen)
  let (a,.createWindow 0 h 42 0 0 1 1 0 2 0 attrs) ← send (← intern q) | none
  guard (attrs == .ofList 0x800 [0x400000] && h != (← a.lookup first).window.id)
  let (b,.changeProperty 0 w 154 31 8 _) ← send a | none
  guard (w == h)
  let (c,.convertSelection window sel dest 155 99) ← send (← property b h 154 99) | none
  guard (window == h && sel == (if channel == .primary then 1 else 150) &&
    dest == (if target == .targets then 151 else 106))
  return (c,h)

private def notify (s : S) (h : UInt32) (prop : UInt32 := 155) (target : UInt32 := 106)
    (time : UInt32 := 99) (sel : UInt32 := 150) : Option S :=
  packetIn s ((header s 159).u32le time |>.u32le h |>.u32le sel |>.u32le target
    |>.u32le prop |>.zeros 8).bytes

private def request (s : S) (h : UInt32) (sel : UInt32 := 150)
    (time : UInt32 := 99) (target : UInt32 := 106) : Option S := do
  let w := (← s.lookup first).window
  packetIn s ((header s 30).u32le time |>.u32le w.id |>.u32le h |>.u32le sel
    |>.u32le target |>.u32le 155 |>.zeros 4).bytes

private def readValue (s : S) (h : UInt32) (ty : UInt32) (format : UInt8) (data : ByteArray)
    (after : UInt32 := 0) : Option S := do
  let (t,.getProperty true window 155 0 0 words) ← send s | none
  guard (h == window && words == 64)
  let bytes := (Writer.empty 32).u8 1 |>.u8 format |>.u16le (last t)
    |>.u32le ((data.size+3)/4).toUInt32 |>.u32le ty |>.u32le after
    |>.u32le (data.size / (format.toNat / 8)).toUInt32 |>.zeros 12 |>.append data |>.align 4
  packetIn t bytes.bytes

private def retire (s : S) (h : UInt32) : Option S := do
  let (a,.destroyWindow w) ← send s | none
  guard (w == h && (a.client.ids.window? h a.client.seq.next).isNone)
  let (b,.getInputFocus) ← send a | none
  let done ← ack b
  guard (done.client.ids.rows.length == 2 && !done.selectionWritable)
  return done

private def doneText (s : S) (h : UInt32) (text : String) : Bool := Id.run do
  let some (r,t) := s.takeSelection | return false
  let .ok (.text p) := r.result | return false
  let some clean := retire t h | return false
  return r.owner == first && r.tag == 23 && p.text == text && clean.selections.available &&
    clean.takeSelection.isNone && clean.selectionDeadline.isNone

-- Drive two independently granted clients, inspecting every owner write.
-- Forward the real SendEvent payload with server-replaced sequence and flag.
private def transfer (s : S) (text : String) (incremental : Bool) : Bool := Id.run do
  let some source := claim s text | return false
  let some target := launch 512 | return false
  let some (dst,h) := reading target | return false
  let some requested := request source h | return false
  let mut owner := requested
  if incremental then
    let some (next,.changeWindowAttributes w attrs) := send owner | return false
    if w != h || attrs != .ofList 0x800 [0x420000] then return false
    owner := next
  let some (a,.changeProperty 0 w 155 ty fmt data) := send owner | return false
  if w != h || (ty == 153) != incremental then return false
  let some (b,.getInputFocus) := send a | return false
  if b.selectionWritable then return false
  let some checked := ack b | return false
  let some (c,.sendEvent false dest 0 message) := send checked | return false
  if dest != h || message[0]? != some 31 then return false
  let some stamped := property dst h 155 101 | return false
  if stamped.selectionWritable then return false
  let some notified := packetIn stamped ((header stamped 159).bytes ++ message.extract 4 32)
    | return false
  let some r := readValue notified h ty fmt data | return false
  if !incremental then return doneText r h text && c.client.peers.count == 0
  owner := c
  let mut receiver := r
  for i in [:5] do
    if owner.selectionWritable || receiver.selectionWritable || receiver.takeSelection.isSome then
      return false
    let some deletion := property owner h 155 102 28 1 | return false
    let some (next,.changeProperty 0 id 155 106 8 bytes) := send deletion | return false
    if id != h || bytes.size > 104 then return false
    let some spoof := property receiver h 155 103 156 | return false
    let some wrong := property spoof h 154 103 | return false
    if wrong.selectionWritable then return false
    let some fresh := property wrong h 155 103 | return false
    let some received := readValue fresh h 106 8 bytes | return false
    if bytes.isEmpty then
      let some (done,.changeWindowAttributes win attrs) := send next | return false
      return i ≥ 2 && win == h && attrs == .ofList 0x800 [0] && done.client.peers.count == 0 &&
        done.selectionDeadline.isNone && doneText received h text
    owner := next
    receiver := received
  return false

private def failed (s : S) : Bool :=
  match s.takeSelection with
  | some (r,_) => match r.result with
    | .error _ => true
    | _ => false
  | none => false

private def localText (s : S) (channel : Clipboard.Channel) (expect : String) : Bool := Id.run do
  let .ok t := s.submitSelection first 1 channel (.read .utf8) | return false
  let some (r,next) := t.takeSelection | return false
  let .ok (.text p) := r.result | return false
  return !next.selectionWritable && p.text == expect && next.takeSelection.isNone &&
    r.tag == 1 && r.owner == first && r.channel == channel

private def channels (s : S) : Bool := Id.run do
  let some a := claim s "copied" | return false
  let some b := claim a "selected" .primary | return false
  let some early := request b 512 1 79 | return false
  let some (c,.sendEvent false 512 0 refusal) := send early | return false
  let .ok (msg,_) := ServerEvent.read lim (.ofBytes refusal) | return false
  let .selectionNotify 79 512 1 106 0 := msg.data | return false
  let some requestor := request c 512 1 | return false
  let some (_,.changeProperty 0 512 155 106 8 bytes) := send requestor | return false
  let some main := b.lookup first | return false
  let clear := fun (code : UInt8) =>
    ((header b code).u32le 120 |>.u32le main.window.id |>.u32le 1 |>.zeros 16).bytes
  let some spoof := packetIn b (clear 157) | return false
  let some lost := packetIn spoof (clear 29) | return false
  return localText b .clipboard "copied" && localText b .primary "selected" &&
    localText spoof .primary "selected" && lost.selections.owner? .primary == none &&
    localText lost .clipboard "copied" && bytes == "selected".toUTF8 &&
    !(b.submitSelection other 2 .primary (.read .utf8)).isOk

private def targets (s : S) : Bool := Id.run do
  let some (a,h) := reading s .primary .targets | return false
  let some b := notify a h 155 151 99 1 | return false
  let some done := readValue b h 4 32 (Values.ofList 0 [151,106]).words | return false
  let some (result,t) := done.takeSelection | return false
  let .ok (.targets true) := result.result | return false
  return result.channel == .primary && (retire t h).isSome

private def malformed (s : S) : Bool := Id.run do
  let some (a,h) := reading s | return false
  let some b := notify a h | return false
  let some refused := notify a h 0 | return false
  let some bad := readValue b h 106 8 ⟨#[0xff]⟩ | return false
  let some extra := readValue b h 106 8 "abc".toUTF8 1 | return false
  let some wrong := readValue b h 31 8 "abc".toUTF8 | return false
  let some big := readValue b h 153 32 (Fields.w32 257) | return false
  let some incr := readValue b h 153 32 (Fields.w32 3) | return false
  let some update := property incr h 155 110 | return false
  let some short := readValue update h 106 8 .empty | return false
  let some nested := readValue update h 153 32 (Fields.w32 3) | return false
  return [refused,bad,extra,wrong,big,short,nested].all fun next =>
    failed next && (retire next h).isSome && next.ready

private def expiry (s : S) : Bool := Id.run do
  let some (a,h) := reading s | return false
  let some deadline := a.selectionDeadline | return false
  let some unrelated := notify a h 155 106 98 | return false
  let some mismatch := notify unrelated h 156 | return false
  let stale := (mismatch.selectionTick (deadline-1)).selectionTick 1
  let expired := stale.selectionTick deadline
  let some (result,clean) := expired.takeSelection | return false
  let some retired := retire clean h | return false
  let some (next,newID) := reading retired | return false
  let some late := notify next h | return false
  let some leftover := property late h 155 123 | return false
  let some valid := notify leftover newID | return false
  let some done := readValue valid newID 106 8 "new".toUTF8 | return false
  let .ok closed := a.closeWindow first | return false
  let some tiny := launch 256 1 | return false
  return !mismatch.selectionWritable && stale.selections.now == deadline-1 &&
    stale.takeSelection.isNone && failed expired && result.tag == 23 &&
    expired.selectionDeadline.isNone && h != newID && !leftover.selectionWritable &&
    doneText done newID "new" && failed closed && closed.selectionWritable &&
    !(tiny.submitSelection first 1 .clipboard (.read .utf8)).isOk &&
    tiny.selections.available

private def longText := String.ofList (List.replicate 103 'x') ++ "💡" ++
  String.ofList (List.replicate 120 'y')

private def senderExpiry (s : S) : Bool := Id.run do
  let some source := claim s longText | return false
  let some requested := request source 512 | return false
  let some (watched,.changeWindowAttributes 512 _) := send requested | return false
  let some whenDue := watched.selectionDeadline | return false
  let expired := watched.selectionTick whenDue
  let some (done,.changeWindowAttributes 512 attrs) := send expired | return false
  return attrs == .ofList 0x800 [0] && done.client.peers.count == 0 &&
    localText done .clipboard longText && done.selectionDeadline.isNone

private def peerError (s : S) : Bool := Id.run do
  let some source := claim s "note" | return false
  let some (pending,_) := reading source .primary | return false
  let some requested := request pending 512 | return false
  let some (a,.changeProperty 0 512 ..) := send requested | return false
  let err := ((Writer.empty 32).u8 0 |>.u8 3 |>.u16le (last a)
    |>.u32le 512 |>.u16le 0 |>.u8 18 |>.zeros 21).bytes
  -- Issue #47: the requestor closed. Our own read and the ownership go on.
  let some (alive,[]) := feed a err | return false
  if alive.client.closed || failed alive || alive.client.peers.count != 0 ||
      (alive.selections.owner? .clipboard).isNone || alive.selectionDeadline.isNone ||
      !localText {alive with selections := source.selections} .clipboard "note" then return false
  -- The same error for our own window ends everything.
  let some mine := pending.client.seq.pending.getLast? | return false
  let own := ((Writer.empty 32).u8 0 |>.u8 3 |>.u16le (last pending)
    |>.u32le 0 |>.u16le 0 |>.u8 mine.opcode |>.zeros 21).bytes
  let some (dead,[(o,.window .disconnected)]) := feed pending own | return false
  return o == first && dead.client.closed && !dead.selectionWritable && failed dead &&
    dead.selections.owner? .clipboard == none && dead.selectionDeadline.isNone

private def barrier (s : S) : Bool := Id.run do
  let count := lim.eventQueue - 1 - s.client.seq.count
  let op : PresentOp := ⟨⟨0,0,1,1⟩,.bgrx,⟨#[1,2,3,255]⟩⟩
  let .ok queued := s.present first (Array.replicate count op) | return false
  let some pumped := pump queued | return false
  let .ok q := pumped.state.submitSelection first 0 .clipboard (.read .utf8) | return false
  let .ok (some w) := q.pollSelection | return false
  let .ok none := w.state.pollSelection | return false
  let some unlocked := ack w.state | return false
  let some (issued,.internAtom false name) := send unlocked | return false
  return w.sent.entry.sync && w.sent.bytes[0]? == some 43 &&
    w.state.selectionDeadline == q.selectionDeadline && name == "CLIPBOARD".toUTF8 &&
    issued.client.seq.count == 1

/-- Synthetic X11 server and two clients with disjoint grants. -/
def suite : Suite where
  name := "x11.selectionWire"
  run := do
    let some s := launch | return ← expect "open synthetic selection window" false
    let a ← expect "normal selection through two clients" (transfer s "first 💡" false)
    let b ← expect "INCR across a scalar boundary" (transfer s longText true)
    let c ← expect "local clipboard, PRIMARY, stale times and clear" (channels s)
    let d ← expect "remote PRIMARY TARGETS" (targets s)
    let e ← expect "refusal, invalid UTF-8, malformed and oversize transfers" (malformed s)
    let f ← expect "read timeout, stale peer property, close and XID pressure" (expiry s)
    let g ← expect "sender expiry removes watch without clearing ownership" (senderExpiry s)
    let h ← expect "BadWindow of a peer ends its transfer, of our own window the connection and the task" (peerError s)
    let i ← expect "selection retry at shared serial barrier" (barrier s)
    return a+b+c+d+e+f+g+h+i

end Tests.Backend.SelectionWire

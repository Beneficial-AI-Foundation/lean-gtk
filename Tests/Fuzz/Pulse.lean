import LeanGtk.Backend.Pulse.Loop
import Tests.Kit.Prop

/-!
# The sound client against damaged and hostile servers (Plan.md §4.15 M-5 to M-8, M-10, §9)

`lake exe fuzz pulse [cases [seed [start]]]`. Three cases in four are of the first kind.

**Bytes** (`Bytes`). A server stream is written by hand from `docs/sound-protocol.md`: the
handshake, then answers and messages, with values the document allows and some it does not. It is
damaged by somebody who knows the framing (lengths, flags, kinds of value, frames lost, repeated
and exchanged) or at random, cut anywhere, and given to `Client.State.receive`, with requests in
between.

**Sessions** (`Session`). A random app, a random server and a random clock drive
`Pulse.Loop.State.step`. The app starts, writes, pauses, flushes, changes the gain, asks and stops.
The server grants any credit, answers late, twice, wrongly or never, opens streams with another
format or on a channel in use, kills them, stops reading, or sends garbage. The driver moves bytes
in pieces, reports things twice and wakes up late, and its clock can go back. Every session ends
with a shutdown.

**What the checkers add to the theorems.** The guarantees of the client, the streams and the loop
are proved, but of the definitions as written, and in terms of the client's own events and tables.
Here the compiled code runs (with every `@[csimp]` replacement), and it is judged from outside:

* `Ear` is a second reading of the server's half of the protocol, on plain offsets, and `sentAt` of
  the client's half. They share no code with the codec, so both sides of the wire are checked
  against the document and not against each other. After every read the client must have said what
  `Ear` heard, hold the same bytes back and wait for the same answers.
* `Voice` is a second model of a stream, kept from what the app asked and what passed on the socket.
  The checker reads three things of the machine only: its operations, its plan and the bytes it
  offers. From these it checks, after every event: the bytes offered are the old ones without
  those taken, then whole new packets, each allowed now; sound only on an open channel, within the
  credit and of the frames the app wrote, scaled by the gain in force; no sound kept back without
  its reason (the server has none of the stream, less than the latency target is queued, and the
  wait is not over), none sent before that, and no request of the app forgotten; every answer, once, and its counters exactly; when the server is
  given up and why it may be; the bound on waiting bytes.
* The time to wait must be the time to the next deadline the checker knows, to the nanosecond, and
  none if there is none. So a deadline that is lost, one that is early, and a wake-up without a
  reason all show. (While the silent device plays, its ticks are only known to come no later; but
  a stream the app has left alone for longer than its queue lasts must cause none.)
* A server that gives no first credit loses the stream after 5 s and the latency target, not before
  and not for another reason; and a gap in the sound of the silent device is one underrun.
* After a shutdown the end comes within 3 s, however the server behaves.

The theorems say nothing about sound that is kept back, exact deadlines, the exact counters after a
given script, or the layout of the packets as the document has it.

A failing case is reduced with the shrinking loop of the test kit and printed.
-/

namespace Tests.Fuzz.Pulse
open LeanGtk Tests.Kit

/-- Low limits, so that the generated traffic reaches them. -/
def limits : Limits :=
  { Limits.default with
    audioReply := 512, audioStreams := 3, audioQueue := 1000, audioWrite := 3000 }

/-! ## The wire, read by hand -/

private def byte (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

private def word (b : ByteArray) (i : Nat) : Nat :=
  ((byte b i * 256 + byte b (i + 1)) * 256 + byte b (i + 2)) * 256 + byte b (i + 3)

/-- The channel word of control packets. -/
private def noChannel : Nat := 0xffffffff

/-- One tagged value, as far as anybody here wants to know it. -/
private inductive Item where
  | word (n : Nat)
  | bool (b : Bool)
  | signed (n : Int)
  | spec (format channels rate : Nat)
  | other
  deriving Repr, BEq

/-- The offset after the first zero byte from `p` on. -/
private def textEnd (b : ByteArray) (p : Nat) : Option Nat := Id.run do
  for i in [p:b.size] do
    if byte b i == 0 then return some (i + 1)
  return none

/-- The offset after a property list whose tag is before `p`. -/
private def propsEnd (b : ByteArray) (p : Nat) : Option Nat := Id.run do
  let mut p := p
  for _ in [:b.size] do
    if b.size ≤ p then return none
    if byte b p == 0x4e then return some (p + 1)
    if byte b p != 0x74 then return none
    let some e := textEnd b (p + 1) | return none
    let n := word b (e + 1)
    if b.size < e + 10 + n || byte b e != 0x4c || byte b (e + 5) != 0x78 || word b (e + 6) != n then
      return none
    p := e + 10 + n
  return none

/-- The value at `p`, which is inside, and the offset after it. -/
private def item (b : ByteArray) (p : Nat) : Option (Item × Nat) :=
  let fits (n : Nat) (x : Item) := if p + n ≤ b.size then some (x, p + n) else none
  match byte b p with
  | 0x4c => fits 5 (.word (word b (p + 1)))
  | 0x52 | 0x55 | 0x54 => fits 9 .other
  | 0x72 =>
    let n : Int := word b (p + 1) * 2 ^ 32 + word b (p + 5)
    fits 9 (.signed (if n < 2 ^ 63 then n else n - 2 ^ 64))
  | 0x74 => (textEnd b (p + 1)).map (Item.other, ·)
  | 0x4e => fits 1 .other
  | 0x31 => fits 1 (.bool true)
  | 0x30 => fits 1 (.bool false)
  | 0x78 => if p + 5 ≤ b.size then fits (5 + word b (p + 1)) .other else none
  | 0x61 => fits 7 (.spec (byte b (p + 1)) (byte b (p + 2)) (word b (p + 3)))
  | 0x6d => if p + 2 ≤ b.size then fits (2 + byte b (p + 1)) .other else none
  | 0x76 => if p + 2 ≤ b.size then fits (2 + 4 * byte b (p + 1)) .other else none
  | 0x50 => (propsEnd b (p + 1)).map (Item.other, ·)
  | _ => none

/-- The first `n` values, or all if there are fewer; `none` if one of them is malformed. -/
private def items (b : ByteArray) (n : Nat) : Option (List Item) := Id.run do
  let mut p := 0
  let mut out := #[]
  for _ in [:n] do
    if b.size ≤ p then break
    let some (x, q) := item b p | return none
    out := out.push x
    p := q
  return some out.toList

/-- A request that waits for its answer. -/
structure Asked where
  /-- Its tag. -/
  tag : Nat
  /-- The number of its command. -/
  command : Nat
  /-- The stream it is about. -/
  key : Nat := 0
  deriving Repr, BEq

/-- Why the connection is over. -/
inductive Why where
  /-- The authentication was refused. -/
  | denied (code : Nat)
  /-- The client's name was refused. -/
  | unnamed (code : Nat)
  /-- A frame above the limit. -/
  | tooLong (size : Nat)
  /-- Bytes that are no frame or no value. -/
  | malformed
  /-- Values that are not the right ones, or an answer nobody waits for. -/
  | protocol
  deriving Repr, BEq

/-- What the server said. -/
inductive Heard where
  /-- Authenticated; the server's version. -/
  | welcome (version : Nat)
  /-- The client is named. -/
  | named (index : Nat)
  /-- A stream is open. -/
  | created (to : Asked) (channel index credit : Nat) (buffer : List Nat) (spec : Nat × Nat × Nat)
  /-- Where playback is. -/
  | position (to : Asked) (playing : Bool) (written read : Int)
  /-- Another request was carried out. -/
  | done (to : Asked)
  /-- A request was refused. -/
  | error (to : Asked) (code : Nat)
  /-- More credit. -/
  | request (channel bytes : Nat)
  /-- A message about a channel, with the number of its command. -/
  | about (command : Nat) (channel : Option Nat) (on : Bool := false)
  /-- A command nobody knows. -/
  | other (command : Nat)
  /-- The connection is over. -/
  | over (why : Why)
  deriving Repr, BEq

/-- What one knows who hears the server and has seen the requests. -/
structure Ear where
  /-- The requests without an answer, the newest first. -/
  pending : List Asked := []
  /-- Requests may be sent. -/
  ready : Bool := false
  /-- Nothing counts any more. -/
  isOver : Bool := false
  /-- The start of a frame. -/
  rest : ByteArray := .empty

private def values (b : ByteArray) (n : Nat) : Except Why (List Item) :=
  match items b n with
  | some l => .ok l
  | none => .error .malformed

/-- The answer to `a`, by section 6 of the document. -/
private def answerTo (a : Asked) (b : ByteArray) : Except Why Heard := do
  match a.command with
  | 8 =>
    let [_, _, .word v] ← values b 3 | throw .protocol
    if v % 65536 < 13 then throw .protocol
    return .welcome (v % 65536)
  | 9 =>
    let [_, _, .word n] ← values b 3 | throw .protocol
    return .named n
  | 3 =>
    let [_, _, .word c, .word index, .word credit, .word cap, .word target, .word pre, .word least,
      .spec format channels rate] ← values b 10 | throw .protocol
    if c == noChannel || cap == 0 || cap < target || cap < pre || cap < least then throw .protocol
    if 12 < format || channels == 0 || 32 < channels || rate == 0 || 768000 < rate then
      throw .protocol
    return .created a c index credit [cap, target, pre, least] (format, channels, rate)
  | 14 =>
    let [_, _, _, _, .bool playing, _, _, .signed w, .signed r] ← values b 9 | throw .protocol
    return .position a playing w r
  | _ => return .done a

/-- One control packet, by sections 6.2 and 7 of the document. -/
private def Ear.packet (e : Ear) (b : ByteArray) : Except Why (Ear × Heard) := do
  let [.word command, .word tag] ← values b 2 | throw .protocol
  let channel : Except Why Nat := do
    let _ :: _ :: .word c :: _ ← values b 3 | throw .protocol
    if c == noChannel then throw .protocol else return c
  let asked : Except Why (Asked × Ear) := do
    let some a := e.pending.find? (·.tag == tag) | throw .protocol
    return (a, { e with pending := e.pending.filter (·.tag != tag) })
  match command with
  | 2 =>
    let (a, e) ← asked
    let h ← answerTo a b
    match a.command with
    | 8 => return ({ e with pending := [⟨tag + 1, 9, 0⟩] }, h)
    | 9 => return ({ e with ready := true }, h)
    | _ => return (e, h)
  | 0 =>
    let [_, _, .word code] ← values b 3 | throw .protocol
    let (a, e) ← asked
    if a.command == 8 then throw (.denied code)
    if a.command == 9 then throw (.unnamed code)
    return (e, .error a code)
  | 61 =>
    let [_, _, _, .word n] ← values b 4 | throw .protocol
    return (e, .request (← channel) n)
  | 76 =>
    let [_, _, _, .bool on] ← values b 4 | throw .protocol
    return (e, .about 76 (some (← channel)) on)
  | 62 | 64 | 78 =>
    let _ ← values b 3
    return (e, .about command (some (← channel)))
  | 63 | 86 =>
    match ← values b 3 with
    | [_, _, .word c] => return (e, .about command (if c == noChannel then none else some c))
    | _ => return (e, .about command none)
  | n => return (e, .other n)

/-- The next bytes of the server, by section 4 of the document. -/
def Ear.hear (e : Ear) (input : ByteArray) : Ear × List Heard := Id.run do
  if e.isOver then return (e, [])
  let b := e.rest ++ input
  let mut e := e
  let mut p := 0
  let mut out := #[]
  let over (e : Ear) (out : Array Heard) (why : Why) :=
    ({ e with pending := [], ready := false, isOver := true, rest := .empty },
      (out.push (.over why)).toList)
  for _ in [:b.size] do
    if b.size < p + 20 then break
    let n := word b p
    let control := word b (p + 4) == noChannel
    let flags := word b (p + 16)
    if limits.audioReply < n then return over e out (.tooLong n)
    if n == 0 || (if control then flags != 0 else 3 < flags) then return over e out .malformed
    if b.size < p + 20 + n then break
    if control then
      match e.packet (b.extract (p + 20) (p + 20 + n)) with
      | .error why => return over e out why
      | .ok (next, h) =>
        e := next
        out := out.push h
    p := p + 20 + n
  return ({ e with rest := b.extract p b.size }, out.toList)

/-! ### Writing -/

private def nats (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

private def join (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) .empty

private def be4 (n : Nat) : ByteArray := nats [n / 2 ^ 24, n / 2 ^ 16, n / 2 ^ 8, n]

/-- A tagged 32-bit word. -/
private def u32 (n : Nat) : ByteArray := nats [0x4c] ++ be4 n

private def flag (b : Bool) : ByteArray := nats [if b then 0x31 else 0x30]

private def text (s : String) : ByteArray := nats [0x74] ++ s.toUTF8 ++ nats [0]

/-- A property list with one text entry. -/
private def props (key value : String) : ByteArray :=
  let v := value.toUTF8 ++ nats [0]
  join [nats [0x50], text key, u32 v.size, nats [0x78], be4 v.size, v, nats [0x4e]]

private def frame (channel : Nat) (payload : ByteArray) (flags : Nat := 0) : ByteArray :=
  join [be4 payload.size, be4 channel, be4 0, be4 0, be4 flags, payload]

private def control (parts : List ByteArray) : ByteArray := frame noChannel (join parts)

/-- A message of the server that answers nothing. -/
private def message (command : Nat) (fields : List ByteArray) : ByteArray :=
  control (u32 command :: u32 noChannel :: fields)

private def reply (tag : Nat) (fields : List ByteArray := []) : ByteArray :=
  control (u32 2 :: u32 tag :: fields)

private def refusal (tag code : Nat) : ByteArray := control [u32 0, u32 tag, u32 code]

private def specOf (s : Nat × Nat × Nat) : ByteArray := nats [0x61, s.1, s.2.1] ++ be4 s.2.2

private def signed (n : Int) : ByteArray :=
  let m := (n % 2 ^ 64).toNat
  nats [0x72] ++ be4 (m / 2 ^ 32) ++ be4 m

private def createdReply (tag channel credit : Nat) (spec : Nat × Nat × Nat)
    (buffer : List Nat := [4194304, 7680, 2, 960]) : ByteArray :=
  reply tag ([u32 channel, u32 7, u32 credit] ++ buffer.map u32 ++ [specOf spec, nats [0x4e]])

private def positionReply (tag : Nat) (playing : Bool) (w r : Int) : ByteArray :=
  let zeros (t : Nat) := nats (t :: List.replicate 8 0)
  reply tag [zeros 0x55, zeros 0x55, flag playing, zeros 0x54, zeros 0x54, signed w, signed r,
    zeros 0x52, zeros 0x52]

/-! ### What the client sends -/

/-- The names the client is given. -/
private def clientName : String := "fuzz"
private def streamName : String := "noise"

/-- One packet of the client. -/
inductive Sent where
  /-- The greeting. -/
  | auth (tag : Nat) (cookie : ByteArray)
  /-- The client's name. -/
  | name (tag : Nat)
  /-- A new stream; the sizes are in bytes. -/
  | create (tag : Nat) (spec : Nat × Nat × Nat) (corked : Bool) (target prebuffer sync : Nat)
  /-- A request about a stream. -/
  | ask (tag command channel : Nat) (on : Bool)
  /-- Sound. -/
  | audio (channel : Nat) (data : ByteArray)

/-- The packet at `p`, which must be laid out exactly as sections 4 and 6 of the document say, and
the offset after it. The few free fields are read; then the packet is written again from
them and compared. -/
def sentAt (b : ByteArray) (p : Nat) : Except String (Sent × Nat) := do
  let n := word b p
  let c := word b (p + 4)
  if b.size < p + 20 || b.size < p + 20 + n then throw "part of a packet"
  let whole := b.extract p (p + 20 + n)
  let same (what : String) (want : ByteArray) (s : Sent) : Except String (Sent × Nat) :=
    if want == whole then .ok (s, p + 20 + n) else .error s!"{what} is not laid out as documented"
  let x := b.extract (p + 20) (p + 20 + n)
  if c != noChannel then
    if n == 0 || 65536 < n || limits.audioReply < n then throw s!"a packet of {n} bytes of sound"
    same "sound" (frame c x) (.audio c x)
  else
    let command := word x 1
    let tag := word x 6
    let start := [u32 command, u32 tag]
    let channel := word x 11
    match command with
    | 8 =>
      let cookie := x.extract 20 276
      same "auth" (control (start ++ [u32 13, nats [0x78], be4 256, cookie])) (.auth tag cookie)
    | 9 => same "the name" (control (start ++ [props "application.name" clientName])) (.name tag)
    | 3 =>
      let channels := byte x 12
      let spec := (byte x 11, channels, word x 13)
      let q := 19 + channels
      let corked := byte x (q + 11) == 0x31
      let (target, prebuffer, sync) := (word x (q + 13), word x (q + 18), word x (q + 28))
      let map := nats (0x6d :: channels :: if channels == 1 then [0] else [1, 2])
      let volumes := join (nats [0x76, channels] :: List.replicate channels (be4 0x10000))
      let want := start ++ [specOf spec, map, u32 noChannel, nats [0x4e], u32 noChannel,
        flag corked, u32 target, u32 prebuffer, u32 noChannel, u32 sync, volumes] ++
        List.replicate 9 (flag false) ++ [props "media.name" streamName]
      same "create" (control want) (.create tag spec corked target prebuffer sync)
    | 41 =>
      let on := byte x 15 == 0x31
      same "cork" (control (start ++ [u32 channel, flag on])) (.ask tag 41 channel on)
    | 4 | 12 | 42 =>
      same "a request" (control (start ++ [u32 channel])) (.ask tag command channel false)
    | 14 =>
      same "latency" (control (start ++ [u32 channel, nats (0x54 :: List.replicate 8 0)]))
        (.ask tag 14 channel false)
    | _ => throw s!"command {command}, which this client may not send"

/-! ## First kind: bytes -/

namespace Bytes
open LeanGtk.Pulse.Client (Event Failure)

private abbrev Client := LeanGtk.Pulse.Client.State limits Nat
private abbrev Request := LeanGtk.Pulse.Wire.Request

private def askedOf (e : LeanGtk.Pulse.Client.Entry Nat) : Asked :=
  ⟨e.tag.toNat, e.command.code.toNat, e.key⟩

/-- An event of the client in the words of `Ear`. -/
private def heardOf : Event Nat → Heard
  | .authenticated v => .welcome v
  | .ready i => .named i.toNat
  | .reply e (.created c) => .created (askedOf e) c.channel.toNat c.index.toNat c.credit.toNat
      ([c.buffer.cap, c.buffer.target, c.buffer.prebuffer, c.buffer.minRequest].map (·.toNat))
      (c.spec.format.toNat, c.spec.channels.toNat, c.spec.rate.toNat)
  | .reply e (.latency p) => .position (askedOf e) p.playing p.writeIndex.toInt p.readIndex.toInt
  | .reply e _ => .done (askedOf e)
  | .error e code => .error (askedOf e) code.toNat
  | .notice m => match m with
    | .request c n => .request c.toNat n.toNat
    | .overflow c => .about 62 (some c.toNat)
    | .underflow c => .about 63 (c.map (·.toNat))
    | .killed c => .about 64 (some c.toNat)
    | .suspended c on => .about 76 (some c.toNat) on
    | .moved c => .about 78 (some c.toNat)
    | .started c => .about 86 (c.map (·.toNat))
    | .other n => .other n.toNat
    | .reply _ | .error _ _ => .other 0
  | .failed reason => .over <| match reason with
    | .denied code _ => .denied code.toNat
    | .unnamed code => .unnamed code.toNat
    | .peer (.limitExceeded .audioReply n _) => .tooLong n
    | .peer (.malformed _ _ _) => .malformed
    | .peer _ | .closed => .protocol

/-- One case: the server's frames, damaged already, in two parts. -/
structure Case where
  /-- The handshake. -/
  hello : List ByteArray
  /-- The requests the caller makes after it: a command number and a channel. -/
  asks : List (Nat × Nat)
  /-- The rest of the stream. -/
  talk : List ByteArray
  /-- The sizes of the reads, over and over. -/
  cuts : List Nat

/-- What the campaign has reached. -/
structure Stats where
  /-- The connection went on, with nothing left over. -/
  complete : Nat := 0
  /-- The connection went on, with part of a frame left over. -/
  partly : Nat := 0
  /-- Authentication or name refused. -/
  refused : Nat := 0
  /-- Ended by a frame above the limit. -/
  tooLong : Nat := 0
  /-- Ended by malformed bytes. -/
  malformed : Nat := 0
  /-- Ended by a protocol error. -/
  protocol : Nat := 0
  /-- Answers matched to a request. -/
  answers : Nat := 0
  /-- Messages that answer nothing. -/
  notices : Nat := 0
  /-- The longest incomplete frame kept. -/
  maxRest : Nat := 0
  deriving Repr

/-- Every outcome was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  let ends := [s.complete, s.partly, s.refused, s.tooLong, s.malformed, s.protocol]
  ends.foldl (· + ·) 0 == count &&
    (count < 20000 || (ends ++ [s.answers, s.notices]).all (0 < ·))

private def cookie : LeanGtk.Pulse.Wire.Request.Cookie := .zero

private def requestOf (command channel : Nat) : Request :=
  let c := UInt32.ofNat channel
  match command with
  | 3 => .create
      { spec := {}, name := streamName, buffer := { target := channel + 1, prebuffer := some 4 }
        syncId := channel }
  | 4 => .delete c
  | 8 => .auth cookie
  | 9 => .setClientName clientName
  | 12 => .drain c
  | 14 => .latency c
  | 41 => .cork c (channel % 2 == 1)
  | _ => .flush c

private def cutUp (b : ByteArray) (cuts : List Nat) : List ByteArray := Id.run do
  let mut p := 0
  let mut out := #[]
  let cuts := cuts.toArray
  for i in [:b.size] do
    if b.size ≤ p then break
    let n := max 1 (cuts[i % max 1 cuts.size]?.getD b.size)
    out := out.push (b.extract p (p + n))
    p := p + n
  return out.toList

/-- Both hear the same bytes. -/
private def listen (c : Client) (e : Ear) (b : ByteArray) :
    Except String (Client × Ear × List Heard) := do
  let r := c.receive b
  let (e', want) := e.hear b
  let got := r.events.toList.map heardOf
  unless got == want do throw s!"heard {repr got} instead of {repr want}"
  unless r.state.buffer == e'.rest do
    throw s!"{r.state.buffer.size} bytes kept instead of {e'.rest.size}"
  unless r.state.phase.isReady == e'.ready && r.state.phase.isFailed == e'.isOver do
    throw "ready or over at the wrong time"
  let waits := e'.pending.filter fun a => a.command != 8 && a.command != 9
  unless r.state.phase.pending.map askedOf == waits do throw "waits for other answers"
  let welcome := want.any fun | .welcome _ => true | _ => false
  if welcome then
    match sentAt r.send 0 with
    | .ok (.name 2, n) => unless n == r.send.size do throw "sent more than its name"
    | _ => throw "did not send its name"
  else unless r.send.isEmpty do throw "sent something nobody asked for"
  return (r.state, e', want)

/-- The caller asks: refused, or sent with a new tag. -/
private def ask (c : Client) (e : Ear) (key command channel : Nat) :
    Except String (Client × Ear) := do
  let allowed := e.ready && command != 8 && command != 9 && e.pending.length < 24 &&
    (if command == 3 then channel + 1 < noChannel else channel != noChannel)
  match c.request key (requestOf command channel) with
  | .error err =>
    if allowed then throw s!"command {command} refused: '{err}'"
    return (c, e)
  | .ok sent =>
    unless allowed do throw s!"command {command} for channel {channel} sent"
    let (tag, right, n) ← match ← sentAt sent.bytes 0 with
      | (.create tag _ _ target _ _, n) => pure (tag, command == 3 && target == channel + 1, n)
      | (.ask tag said c on, n) =>
        pure (tag, said == command && c == channel && on == (command == 41 && channel % 2 == 1), n)
      | _ => throw "another packet than the request"
    unless right && n == sent.bytes.size do throw "another request than the one made"
    if tag == noChannel || e.pending.any (·.tag == tag) then throw s!"tag {tag} used twice"
    let a : Asked := ⟨tag, command, key⟩
    unless askedOf sent.entry == a do throw "the entry is not that of the packet"
    return (sent.state, { e with pending := a :: e.pending })

/-- Hears `b` in one piece and in many; both ways must end alike. -/
private def both (c : Client) (e : Ear) (b : ByteArray) (cuts : List Nat) :
    Except String (Client × Ear × List Heard) := do
  let (c1, e1, h1) ← listen c e b
  let mut (c2, e2, h2) := (c, e, #[])
  for part in cutUp b cuts do
    let (c', e', h) ← listen c2 e2 part
    c2 := c'
    e2 := e'
    h2 := h2 ++ h.toArray
  unless h2.toList == h1 && c1.phase == c2.phase && c1.buffer == c2.buffer do
    throw "the way the stream is cut matters"
  return (c1, e1, h1)

/-- Runs one case. -/
def run (x : Case) (stats : Stats) : Except String Stats := do
  let .ok (c, first) := LeanGtk.Pulse.Client.start limits clientName cookie
    | throw "no client"
  let .ok (.auth 1 sent, n) := sentAt first 0 | throw "no greeting"
  unless n == first.size && sent == cookie.bytes do throw "another greeting"
  let (c, e, h1) ← both c { pending := [⟨1, 8, 0⟩] } (join x.hello) x.cuts
  let mut (c, e) := (c, e)
  for (command, channel) in x.asks, key in [0:x.asks.length] do
    let (c', e') ← ask c e key command channel
    c := c'
    e := e'
  let (c', e', h2) ← both c e (join x.talk) x.cuts
  if e'.isOver then
    -- A connection that is over stays over.
    let _ ← listen c' e' (join x.hello)
    let _ ← ask c' e' 0 4 1
  let heard := h1 ++ h2
  let answers := heard.countP fun
    | .created .. | .position .. | .done _ | .error .. => true
    | _ => false
  let notices := heard.countP fun | .request .. | .about .. | .other _ => true | _ => false
  let stats := { stats with
    answers := stats.answers + answers, notices := stats.notices + notices
    maxRest := max stats.maxRest e'.rest.size }
  match heard.getLast? with
  | some (.over (.denied _)) | some (.over (.unnamed _)) =>
    return { stats with refused := stats.refused + 1 }
  | some (.over (.tooLong _)) => return { stats with tooLong := stats.tooLong + 1 }
  | some (.over .malformed) => return { stats with malformed := stats.malformed + 1 }
  | some (.over .protocol) => return { stats with protocol := stats.protocol + 1 }
  | _ =>
    if e'.rest.isEmpty then return { stats with complete := stats.complete + 1 }
    return { stats with partly := stats.partly + 1 }

/-! ### Generating -/

private def pick {α : Type} (first : α) (more : List α) : Gen α :=
  Gen.oneOf (pure first) (more.map pure)

private def number : Gen Nat := do
  match ← Gen.nat 5 with
  | 0 => pick 0 [noChannel, noChannel - 1, 0x80000000, 65536, 13]
  | _ => Gen.nat 50

/-- One value of any kind the document has, and some it does not. -/
private def anything : Gen ByteArray := do
  match ← Gen.nat 13 with
  | 0 => return u32 (← number)
  | 1 => return nats (0x52 :: (← Gen.vector 8 (Gen.nat 255)))
  | 2 => return signed (← Gen.int (2 ^ 63 - 1))
  | 3 => return nats (0x55 :: (← Gen.vector 8 (Gen.nat 255)))
  | 4 => return nats (0x54 :: (← Gen.vector 8 (Gen.nat 255)))
  | 5 => return text (← pick "" ["sink", "a longer name"])
  | 6 => return nats [0x4e]
  | 7 => return flag (← Gen.bool)
  | 8 =>
    let n ← Gen.nat 20
    return nats [0x78] ++ be4 n ++ nats (List.replicate n 1)
  | 9 => return specOf (← Gen.nat 14, ← Gen.nat 33, ← pick 0 [1, 48000, 768000, 768001])
  | 10 =>
    let n ← Gen.nat 4
    return nats (0x6d :: n :: List.replicate n 1)
  | 11 =>
    let n ← Gen.nat 4
    return nats (0x76 :: n :: List.replicate (4 * n) 0)
  | 12 => return props (← pick "" ["media.name"]) (← pick "" ["x", "some text"])
  | _ => return nats [← pick 0x42 [0x56, 0x66, 0, 0xff]]

/-- A message that answers nothing. -/
private def notice : Gen ByteArray := do
  let c := u32 (← number)
  let more ← Gen.listOf 2 anything
  match ← Gen.nat 9 with
  | 0 | 1 | 2 => return message 61 ([c, u32 (← number)] ++ more)
  | 3 => return message (← pick 62 [64, 78]) (c :: more)
  | 4 | 5 => return message (← pick 63 [86]) (if ← Gen.bool then c :: more else more)
  | 6 => return message 76 ([c, flag (← Gen.bool)] ++ more)
  | 7 => return message (← Gen.nat 110) more
  | 8 => return frame (← Gen.nat 50) (nats (← Gen.vector 9 (Gen.nat 255))) (← Gen.nat 4)
  | _ => return message (← pick 61 [62, 63, 76]) more

/-- An answer to the request with this tag and command. -/
private def answer (tag command : Nat) : Gen ByteArray := do
  if (← Gen.nat 5) == 0 then return refusal tag (← number)
  match command with
  | 3 =>
    let cap ← pick 4194304 [1, 0, noChannel]
    let size := pick cap [cap, cap - 1, 0, cap / 2, cap + 1]
    let spec ← pick (3, 2, 48000) [(0, 1, 8000), (12, 32, 768000), (13, 1, 1), (3, 33, 1),
      (3, 0, 1), (3, 1, 0), (3, 1, 768001)]
    return createdReply tag (← number) (← number) spec [cap, ← size, ← size, ← size]
  | 14 =>
    let index := pick (0 : Int) [-1, 5000, 2 ^ 63 - 1, -2 ^ 63]
    return positionReply tag (← Gen.bool) (← index) (← index)
  | _ => return reply tag (← Gen.listOf 2 anything)

private def exchange (l : List ByteArray) (i : Nat) : List ByteArray :=
  match l[i]?, l[i + 1]? with
  | some a, some b => (l.set i b).set (i + 1) a
  | _, _ => l

/-- Puts bytes over others. -/
private def over (b : ByteArray) (i : Nat) (x : ByteArray) : ByteArray :=
  b.extract 0 i ++ x ++ b.extract (i + x.size) b.size

/-- One piece of damage to a stream of frames. -/
private def damage (l : List ByteArray) : Gen (List ByteArray) := do
  let i ← Gen.nat (l.length - 1)
  let some f := l[i]? | return l
  let n := f.size - 20
  let put (x : ByteArray) := l.set i x
  match ← Gen.nat 14 with
  | 0 => return l.eraseIdx i
  | 1 => return l ++ [f]
  | 2 => return exchange l i
  | 3 => return put (over f 0 (be4 (← pick 0 [n + 1, n - 1, 512, 513, 0x1000000, noChannel])))
  | 4 => return put (over f 16 (be4 (← pick 1 [3, 4, 0x80000000, 0x100])))
  | 5 => return put (over f 4 (be4 (← number)))
  | 6 => return put (over f 8 (be4 (← number)))
  | 7 | 8 =>
    -- A payload cut short, with the right length.
    let k ← Gen.nat n
    return put (over (f.extract 0 (20 + k)) 0 (be4 k))
  | 9 =>
    let x ← anything
    return put (over (f ++ x) 0 (be4 (n + x.size)))
  | 10 =>
    -- As large as the limit allows, or one byte more.
    let size := limits.audioReply + (← Gen.nat 1)
    return put (over (f ++ nats (List.replicate (size - n) 0x4e)) 0 (be4 size))
  | 11 => return l.take i ++ [f.extract 0 (← Gen.nat f.size)]
  | 12 =>
    -- Another kind of value: these bytes are where the first four values start.
    let at_ ← pick 20 [25, 30, 35]
    return put (over f at_ (nats [← pick 0x4e [0x30, 0x31, 0x74, 0x72, 0x78, 0x50, 0]]))
  | _ => return put (over f (← Gen.nat (f.size - 1)) (nats [← Gen.nat 255]))

private def damaged (l : List ByteArray) (often : Nat) : Gen (List ByteArray) := do
  if often ≤ (← Gen.nat 99) then return l
  let mut l := l
  for _ in [:← pick 1 [1, 2, 3]] do l ← damage l
  return l

/-- A case that a reader who trusts nobody has to survive. -/
def gen : Gen Case := do
  let version ← pick 35 [13, 0x8000000d, 0xffff, 12, 0]
  let version := if ← Gen.bool then 35 else version
  let code ← pick 1 [5, 0]
  let welcome := if (← Gen.nat 19) == 0 then refusal 1 code else reply 1 [u32 version]
  let index ← number
  let name := if (← Gen.nat 29) == 0 then refusal 2 1 else reply 2 [u32 index]
  let hello ← damaged [welcome, name] 10
  let command := pick 4 [3, 3, 14, 14, 41, 42, 12, 8, 9]
  let few ← Gen.nat 9
  let asks ← Gen.listOf (if few == 0 then 40 else 6) do return (← command, ← number)
  -- The tags the client will give, if nothing goes wrong.
  let mut waits := #[]
  for (command, channel) in asks do
    if command != 8 && command != 9 && channel + 1 < noChannel && waits.size < 24 then
      waits := waits.push (waits.size + 3, command)
  let mut talk := #[]
  for _ in [:← Gen.nat (waits.size + 5)] do
    if waits.isEmpty || (← Gen.nat 2) == 0 then talk := talk.push (← notice)
    else
      let i ← Gen.nat (waits.size - 1)
      let (tag, command) := waits[i]?.getD (0, 0)
      waits := waits.eraseIdxIfInBounds i
      talk := talk.push (← answer tag command)
  let cuts ← match ← Gen.nat 5 with
    | 0 => pure [1]
    | 1 => pure [20, 1]
    | _ => Gen.vector 5 (Gen.natRange 1 60)
  return { hello, asks, talk := ← damaged talk.toList 60, cuts }

/-- Simpler cases. -/
def Case.shrink (x : Case) : List Case :=
  let fewer {α : Type} (l : List α) := shrinkList (fun _ => []) l
  (fewer x.talk).map ({ x with talk := · }) ++ (fewer x.asks).map ({ x with asks := · }) ++
    (fewer x.hello).map ({ x with hello := · }) ++ (fewer x.cuts).map ({ x with cuts := · })

private def hex (b : ByteArray) : String :=
  let digit (n : Nat) : Char := (Nat.toDigits 16 n).headD '0'
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

/-- A case for a person. -/
def Case.describe (x : Case) : String :=
  s!"  handshake {x.hello.map hex}\n  requests {x.asks}\n  stream {x.talk.map hex}\n  cuts {x.cuts}"

end Bytes

/-! ## Second kind: sessions -/

namespace Session
open LeanGtk.Pulse.Loop (Op Answer)

private abbrev Machine := LeanGtk.Pulse.Loop.State limits
private abbrev Event := LeanGtk.Pulse.Loop.Event
private abbrev App := LeanGtk.Audio.Request

@[noinline] private def ms : Nat := 1000000
@[noinline] private def second : Nat := 1000000000

/-- The bound on the bytes that wait, worked out by hand from `limits`: twice three streams of
1000 frames of four bytes, and 64 KiB. -/
private def maxWaiting : Nat := 89536

/-! ### The checker's own model of a stream -/

/-- An open channel, as the socket shows it. -/
structure Channel where
  /-- Its number. -/
  number : Nat
  /-- Bytes granted and not used. -/
  credit : Nat
  /-- What the server was last told. -/
  corked : Bool
  /-- The app has flushed and the server does not know. -/
  flushDue : Bool := false
  /-- The app has asked for the position and the server has not been asked. -/
  measureDue : Bool := false
  /-- The server has sound of the stream. -/
  written : Bool := false
  /-- The server has none that plays: nothing was sent since the start, a flush or an underrun. -/
  dry : Bool := true
  /-- The sink is asleep. -/
  suspended : Bool := false

/-- Where a stream is on the server. -/
inductive Site where
  /-- Not asked for yet. -/
  | wanted
  /-- Asked for; whether it is to begin held. -/
  | asked (corked : Bool)
  /-- Open. -/
  | opened (c : Channel)
  /-- Its deletion is asked for. -/
  | leaving
  /-- Not there, now or later. -/
  | away

/-- How far the app is with a stream. -/
inductive Life where
  /-- It writes. -/
  | live
  /-- Stopped, and frames are left. -/
  | draining
  /-- Over. -/
  | closed
  /-- It drained when it moved to the silent device, so only the device knows. -/
  | unsure
  deriving BEq, Repr

/-- A stream of the app: a second model of the session, the queue and the server's side. -/
structure Voice where
  /-- The number the socket shows: streams are numbered as they are started. -/
  key : Nat
  /-- The app's name. -/
  id : Nat
  /-- Format code, channels and rate. -/
  spec : Nat × Nat × Nat
  /-- The most frames queued. -/
  cap : Nat
  /-- What to do with more. -/
  policy : Audio.Overflow
  /-- The latency target in frames. -/
  latency : Nat
  /-- The bytes queued. Meaningless once the stream has failed. -/
  queue : ByteArray := .empty
  /-- The gain in 1/65536. -/
  gain : Nat := 65536
  /-- The app holds it. -/
  paused : Bool := false
  /-- How far the app is with it. -/
  life : Life := .live
  /-- To be played out on the server and then deleted. -/
  drainDue : Bool := false
  /-- To be deleted at once. -/
  deleteDue : Bool := false
  /-- A device plays it. -/
  started : Bool := false
  /-- It failed before it was closed: the silent device plays it. -/
  failed : Bool := false
  /-- The server's stream has failed, before or after the app closed it. -/
  given : Bool := false
  /-- Frames counted. -/
  accepted : Nat := 0
  /-- Frames seen on the socket. -/
  sent : Nat := 0
  /-- Frames dropped. -/
  dropped : Nat := 0
  /-- Underruns the server reported. -/
  underruns : Nat := 0
  /-- The app wrote since the start or the last flush. -/
  primed : Bool := false
  /-- An underrun was reported with nothing queued, and the app has written nothing since. -/
  counted : Bool := false
  /-- The most underruns the silent device can have counted: one for each write, and one for the
  sound it took over. -/
  gaps : Nat := 0
  /-- On the silent device: when it has nothing left to do for the stream at the latest, if the app
  leaves it alone. -/
  quietAt : Option Nat := none
  /-- A write was refused and the app does not know. -/
  fault : Bool := false
  /-- Where it is on the server. -/
  site : Site := .wanted

/-- Bytes in one frame. -/
private def Voice.frame (v : Voice) : Nat := v.spec.2.1 * if v.spec.1 == 0 then 1 else 2

private def Voice.queued (v : Voice) : Nat := v.queue.size / v.frame

private def Voice.closed (v : Voice) : Bool := v.life == .closed

private def Voice.isAway (v : Voice) : Bool := match v.site with | .away => true | _ => false

private def Voice.channel? (v : Voice) : Option Channel :=
  match v.site with | .opened c => some c | _ => none

/-- The time that frames of the stream take. -/
private def Voice.lasts (v : Voice) (frames : Nat) : Nat := frames * second / v.spec.2.2

/-- Why queued sound may stay here. -/
inductive Reason where
  /-- The server has none, and too little is queued to begin. -/
  | few
  /-- The server never let any be sent, though it could play it. -/
  | broke
  deriving BEq, Repr

/-- The rule for sound that waits, and how long it may, by what is queued now. -/
private def Voice.reason? (v : Voice) : Option (Reason × Nat) :=
  match v.site with
  | .opened c =>
    if c.flushDue || v.given || !v.started || v.paused || v.closed || v.queue.isEmpty then none
    else if c.credit < v.frame then
      if c.written || c.corked || c.suspended then none
      else some (.broke, 5 * second + v.lasts v.latency)
    else if c.dry && v.life != .draining && v.queued < min v.latency v.cap then
      some (.few, 10 * ms + v.lasts v.queued)
    else none
  | _ => none

/-- Samples scaled by a gain, by the definition of M-2: at 16 bits, rounded down, held in range. -/
private def scale (code gain : Nat) (b : ByteArray) : ByteArray := Id.run do
  if gain == 65536 then return b
  let level (x : Int) : Int := max (-32768) (min 32767 (x * gain / 65536))
  let mut out := ByteArray.emptyWithCapacity b.size
  if code == 0 then
    for i in [:b.size] do
      out := out.push (UInt8.ofNat (level (((byte b i : Int) - 128) * 256) / 256 + 128).toNat)
  else
    for i in [:b.size / 2] do
      let x : Int := byte b (2 * i) + 256 * byte b (2 * i + 1)
      let y := (level (if x < 32768 then x else x - 65536) % 65536).toNat
      out := (out.push (UInt8.ofNat y)).push (UInt8.ofNat (y / 256))
  return out

/-- The app writes. -/
private def Voice.write (v : Voice) (b : ByteArray) : Voice :=
  if v.life != .live || b.size % v.frame != 0 || limits.audioWrite < b.size then
    { v with fault := true }
  else
    let all := v.queue ++ b
    let most := v.cap * v.frame
    let queue :=
      if all.size ≤ most then all
      else match v.policy with
        | .dropNewest => all.extract 0 most
        | .dropOldest => all.extract (all.size - most) all.size
        | .flush => b.extract (b.size - min most b.size) b.size
    { v with
      queue := if v.failed then .empty else queue
      accepted := v.accepted + b.size / v.frame
      dropped := v.dropped + (all.size - queue.size) / v.frame
      primed := v.primed || !b.isEmpty
      counted := v.counted && b.isEmpty
      gaps := v.gaps + if v.failed && !b.isEmpty then 1 else 0
      quietAt := none }

/-- The app drops what is queued, and the stream is over if `ends`. -/
private def Voice.clear (v : Voice) (ends : Bool) : Voice :=
  { v with
    queue := .empty, dropped := v.dropped + v.queued
    life := if ends then .closed else v.life, deleteDue := v.deleteDue || ends }

private def Voice.flush (v : Voice) : Voice :=
  match v.life with
  | .closed => v
  | .live =>
    let site := match v.site with
      | .opened c => .opened { c with flushDue := true }
      | s => s
    { v.clear false with primed := false, site }
  | _ => { v.clear true with primed := false }

private def Voice.stop (v : Voice) (drain : Bool) : Voice :=
  if v.closed then { v with deleteDue := v.deleteDue || !drain }
  else if !drain then v.clear true
  else if v.failed then { v with life := .unsure }
  else if v.queue.isEmpty then
    { v with life := .closed, drainDue := !v.paused, deleteDue := v.paused }
  else { v with life := .draining }

/-- The server's stream has failed: the silent device takes over, unless the app is done. -/
private def Voice.fail (v : Voice) : Voice :=
  let v := { v with given := true, deleteDue := true }
  if v.closed || v.failed then v
  else { v with
    failed := true, started := true, queue := .empty
    gaps := if v.primed && !v.counted then 1 else 0
    life := if v.life == .live then .live else .unsure }

/-- A stream that ends before it is asked for never reaches the server. -/
private def Voice.tidy (v : Voice) : Voice :=
  match v.site with
  | .wanted => if v.closed || v.given then { v with site := .away } else v
  | _ => v

/-- Compares an answer with the model. -/
private def Voice.compare (v : Voice) (s : Audio.Status) : Except String Unit := do
  let state := match s.state with
    | .closed => 0 | .starting => 1 | .playing => 2 | .paused => 3 | .failed _ => 4
  let want : List Nat :=
    if v.fault then [4] else
    match v.life with
    | .closed => [0]
    | .unsure => [0, 4]
    | _ => [if v.failed then 4 else if v.paused then 3 else if v.started then 2 else 1]
  unless want.contains state do
    throw s!"stream {v.id}: the state is {repr s.state}, not one of {want}"
  unless s.accepted == v.accepted && s.accepted == s.delivered + s.queued + s.dropped do
    throw s!"stream {v.id}: {repr s}, but {v.accepted} frames were written"
  if v.failed then
    unless v.sent ≤ s.delivered && v.underruns ≤ s.underruns &&
        s.underruns ≤ v.underruns + v.gaps && s.queued ≤ v.cap do
      throw s!"stream {v.id}: {repr s}, but {v.sent} frames were sent, \
        underruns {v.underruns} and at most {v.gaps}"
  else unless s.delivered == v.sent && s.queued == v.queued && s.dropped == v.dropped &&
      s.underruns == v.underruns do
    throw s!"stream {v.id}: {repr s}, but sent {v.sent}, queued {v.queued}, dropped {v.dropped}, \
      underruns {v.underruns}"

/-! ### The case -/

/-- How the server and the driver behave. -/
structure Manner where
  /-- Percent of the server's answers that are not what they should be. -/
  odd : Nat := 0
  /-- Percent of the moves after which everything on its way arrives. -/
  eager : Nat := 100
  /-- The first credit of a stream. -/
  credit : Nat := 1000
  /-- The server asks for as much as it gets. -/
  plays : Bool := false
  /-- The most bytes moved at once. -/
  piece : Nat := 65536
  /-- How many connections are refused with "access denied". -/
  denies : Nat := 0
  /-- The server takes only so many bytes. -/
  takes : Option Nat := none
  /-- Whether there is a server: 0 yes, 1 it refuses, 2 it hangs, 3 none is configured. -/
  absent : Nat := 0
  /-- There is a cookie file. -/
  cookie : Bool := true
  /-- `Config.prebuffer`. -/
  prebuffer : Nat := 1
  deriving Repr

/-- One case: the seed is for the server's whims and the sound. A move is a kind and two numbers
(`World.move`). -/
structure Case where
  /-- For what the moves leave open. -/
  seed : Nat
  /-- The server and the driver. -/
  manner : Manner
  /-- What happens. -/
  moves : List (Nat × Nat × Nat)

/-- What the campaign has reached. -/
structure Stats where
  /-- The server was kept to the end. -/
  kept : Nat := 0
  /-- No stream was ever started. -/
  unused : Nat := 0
  /-- The server was given up. -/
  lost : Nat := 0
  /-- A second connection was made. -/
  again : Nat := 0
  /-- The shutdown had to wait for its deadline. -/
  forced : Nat := 0
  /-- Events given to the machine. -/
  turns : Nat := 0
  /-- Packets on the socket. -/
  packets : Nat := 0
  /-- Frames on the socket. -/
  frames : Nat := 0
  /-- Frames scaled by a gain. -/
  scaled : Nat := 0
  /-- Streams opened. -/
  opened : Nat := 0
  /-- Streams played out and deleted. -/
  drained : Nat := 0
  /-- Streams that failed alone. -/
  failed : Nat := 0
  /-- Requests that were not answered in time. -/
  expired : Nat := 0
  /-- Sound that was sent because it had waited long enough. -/
  released : Nat := 0
  /-- Streams given up because the server gave no credit. -/
  starved : Nat := 0
  /-- Answers compared in every number. -/
  exact : Nat := 0
  /-- Positions told. -/
  positions : Nat := 0
  /-- Times to wait that had to be exact. -/
  waits : Nat := 0
  /-- Turns after which nothing was to be waited for. -/
  quiet : Nat := 0
  /-- The connection was given up because too much waited. -/
  flooded : Nat := 0
  /-- The most bytes that waited. -/
  maxWaiting : Nat := 0
  deriving Repr

/-- Every kind of session was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.kept + s.unused + s.lost == count &&
    (count < 5000 || [s.kept, s.unused, s.lost, s.again, s.forced, s.scaled, s.drained, s.failed,
      s.expired, s.released, s.starved, s.exact, s.positions, s.waits, s.quiet, s.flooded].all (0 < ·))

/-! ### The checker and the world around the machine -/

/-- The connection, as the operations and the driver's reports show it. A number is a deadline. -/
inductive Link where
  /-- None yet. -/
  | idle
  /-- Waiting to try again. -/
  | resting (due : Nat)
  /-- The cookies are being read. -/
  | reading (due : Nat)
  /-- Told to connect. -/
  | connecting (due : Nat)
  /-- Connected. The deadline is for the handshake. -/
  | opened (due : Nat)
  /-- None any more. -/
  | gone

/-- Everything: the machine, what the checker knows, and the server. -/
structure World where
  /-- How the others behave. -/
  manner : Manner
  /-- The machine. The checker looks at its operations, its plan and what it offers. -/
  loop : Machine
  /-- Random numbers. -/
  rng : Rng
  /-- The driver's clock. -/
  clock : Nat
  /-- The clock at the last event. -/
  last : Nat
  /-- The time that has passed, counted forwards only. -/
  now : Nat := 0
  /-- The connection. -/
  link : Link := .idle
  /-- The second attempt has been used. -/
  again : Bool := false
  /-- The server is given up. -/
  lost : Bool := false
  /-- When the shutdown is over at the latest. -/
  closing : Option Nat := none
  /-- The session has ended. -/
  ended : Bool := false
  /-- What was heard on the connection. -/
  ear : Ear := {}
  /-- The cookie this connection has to show. -/
  cookie : ByteArray
  /-- The greeting and the name are still to come. -/
  greetDue : Bool := true
  /-- The name is still to come. -/
  nameDue : Bool := false
  /-- Bytes offered and not taken. -/
  unsent : ByteArray := .empty
  /-- When the server is given up if it takes nothing. -/
  stall : Nat := 0
  /-- Deadlines of requests, by tag. -/
  dues : List (Nat × Nat) := []
  /-- Sound that waits: the stream, why, since when and until when. -/
  waiting : List (Nat × Reason × Nat × Nat) := []
  /-- Every stream that was started, the oldest first. -/
  voices : List Voice := []
  /-- The keys the app can still ask about, the oldest first. -/
  entries : List Nat := []
  /-- The checker no longer knows which streams can be asked about: that depended on when the
  silent device finished one. -/
  lax : Bool := false
  /-- What the driver has to report after an operation. -/
  news : Option Event := none
  /-- Bytes the server got, not yet a whole packet. -/
  partly : ByteArray := .empty
  /-- Bytes the server took on all connections. -/
  taken : Nat := 0
  /-- Bytes the server has said and the driver has not read. -/
  says : ByteArray := .empty
  /-- Answers the server keeps back. -/
  held : List ByteArray := []
  /-- The next channel the server gives out. -/
  nextChannel : Nat := 40
  /-- Counters. -/
  stats : Stats := {}

private abbrev M := StateT World (Except String)

private def rand (n : Nat) : M Nat := do
  let w ← get
  let (x, rng) := Gen.nat n w.rng
  set { w with rng }
  return x

private def count (f : Stats → Stats) : M Unit := modify fun w => { w with stats := f w.stats }

private def World.voice? (w : World) (key : Nat) : Option Voice := w.voices.find? (·.key == key)

/-- Streams that `enter` dropped although only the device knows whether they are over. If one is
not, the session has kept it: it takes a place, its name is in use, and requests still reach it. A
later stream of the same name shows that it was over. -/
private def World.hidden (w : World) : List Voice :=
  w.voices.filter fun v => v.life == .unsure && !w.entries.contains v.key &&
    !w.voices.any fun x => x.id == v.id && v.key < x.key

/-- The stream the app's name stands for. -/
private def World.named (w : World) (id : Nat) : Option Voice :=
  (w.entries.filterMap w.voice? ++ w.hidden).find? (·.id == id)

private def World.onChannel (w : World) (c : Nat) : Option (Voice × Channel) :=
  w.voices.findSome? fun v =>
    v.channel?.bind fun ch => if ch.number == c then some (v, ch) else none

private def put (v : Voice) : M Unit :=
  modify fun w => { w with voices := w.voices.map fun x => if x.key == v.key then v.tidy else x }

/-- Until when the sound of a stream may wait, if it may: the time counts from the turn in which it
began to wait for this reason, and more sound can only make it longer. -/
private def World.waitOf (w : World) (v : Voice) : Option (Reason × Nat × Nat) :=
  v.reason?.map fun (why, patience) =>
    match w.waiting.find? fun (k, r, _) => k == v.key && r == why with
    | some (_, _, since, due) => (why, since, max due (since + patience))
    | none => (why, w.now, w.now + patience)

private def putChannel (v : Voice) (c : Channel) : M Unit := put { v with site := .opened c }

/-- A request other than creation, deletion, greeting and name is outstanding for the stream. -/
private def World.busy (w : World) (key : Nat) : Bool :=
  w.ear.pending.any fun a => a.key == key && [12, 14, 41, 42].contains a.command

private def World.hasSocket (w : World) : Bool :=
  match w.link with | .connecting _ | .opened _ => true | _ => false

private def World.isOpen (w : World) : Bool := match w.link with | .opened _ => true | _ => false

/-- What the machine should do, apart from answers, positions and lines for the log. -/
inductive Deed where
  /-- Connect. -/
  | connect
  /-- Read the cookies. -/
  | cookies
  /-- Close the socket. -/
  | close
  /-- Tell of the loss. -/
  | lost
  /-- Tell of the end. -/
  | ended
  deriving BEq, Repr

private def deedOf : Op → Option Deed
  | .connect _ => some .connect
  | .readCookies _ _ => some .cookies
  | .close => some .close
  | .lost _ => some .lost
  | .ended => some .ended
  | .answer _ _ | .position _ _ | .log _ => none

/-- The socket is given back. -/
private def unlink (link : Link) : M (List Deed) := do
  let w ← get
  set { w with
    link, unsent := .empty, dues := [], waiting := [], ear := { isOver := true }, news := none
    partly := .empty, says := .empty, held := [] }
  return if w.hasSocket then [.close] else []

/-- The server is given up. -/
private def lose : M (List Deed) := do
  if (← get).lost then return []
  let deeds ← unlink .gone
  modify fun w => { w with
    lost := true, voices := w.voices.map fun v => { v.fail with site := .away } }
  return deeds ++ [.lost]

/-- A first connection for the first stream. -/
private def begin : M (List Deed) := do
  let w ← get
  match w.link with
  | .idle =>
    if w.voices.all (·.isAway) then return []
    if w.manner.absent == 3 then lose
    else
      set { w with link := .connecting (w.now + 5 * second) }
      return [.connect]
  | _ => return []

/-- What the server said, in order. Returns whether the server is to be given up, and the
positions told. -/
private def learn (heard : List Heard) : M (List Deed × List (Nat × Bool × Int × Int)) := do
  let mut positions := []
  for h in heard do
    let w ← get
    match h with
    | .welcome _ => set { w with nameDue := true }
    | .named _ => pure ()
    | .created a c _ credit _ spec =>
      if (w.onChannel c).isSome then return (← lose, positions)
      let some v := w.voice? a.key | throw "an answer for no stream"
      let .asked corked := v.site | throw "a stream is opened twice"
      let v := { v with site := .opened { number := c, credit, corked } }
      count ({ · with opened := w.stats.opened + 1 })
      if spec == v.spec then put (if v.given then v else { v with started := true })
      else
        count ({ · with failed := w.stats.failed + 1 })
        put v.fail
    | .position a playing x y =>
      if let some v := w.voice? a.key then
        if w.entries.contains v.key then positions := positions ++ [(v.id, playing, x, y)]
    | .done a =>
      let some v := w.voice? a.key | throw "an answer for no stream"
      match v.site with
      | .opened _ => if a.command == 12 then put { v with deleteDue := true }
      | .leaving =>
        if a.command == 4 then
          count ({ · with drained := w.stats.drained + if v.drainDue then 1 else 0 })
          put { v with site := .away }
      | _ => pure ()
    | .error a code =>
      let some v := w.voice? a.key | throw "an answer for no stream"
      match v.site with
      | .asked _ =>
        count ({ · with failed := w.stats.failed + 1 })
        put { v.fail with site := .away }
      | .opened _ =>
        count ({ · with failed := w.stats.failed + 1 })
        put (if code == 5 then { v.fail with site := .away } else v.fail)
      | .leaving => if a.command == 4 then put { v with site := .away }
      | _ => pure ()
    | .request c n =>
      if let some (v, ch) := w.onChannel c then putChannel v { ch with credit := ch.credit + n }
    | .about 63 (some c) _ =>
      if let some (v, _) := w.onChannel c then
        if !v.given && v.started && !v.paused && v.life == .live && v.primed then
          put { v with
            underruns := v.underruns + 1, counted := v.counted || v.queue.isEmpty }
      -- The next sound is held back until there is enough of it.
      if let some (v, ch) := (← get).onChannel c then
        if !v.given then putChannel v { ch with dry := true }
    | .about 76 (some c) on =>
      if let some (v, ch) := w.onChannel c then putChannel v { ch with suspended := on }
    | .about 64 (some c) _ =>
      if let some (v, _) := w.onChannel c then
        count ({ · with failed := w.stats.failed + 1 })
        put { v.fail with site := .away }
    | .about .. | .other _ => pure ()
    | .over why =>
      -- Access denied without a cookie: once more, a little later.
      if why == .denied 1 && w.cookie.toList.all (· == 0) && !w.again then
        let deeds ← unlink (.resting (w.now + 200 * ms))
        modify ({ · with again := true })
        return (deeds, positions)
      return (← lose, positions)
  return ([], positions)

/-- Whether the frames of a duration are what a stream can have. -/
private def framesIn (rate d : Nat) : Option Nat :=
  let n := rate * d / second
  if 1 ≤ n && n ≤ limits.audioQueue then some n else none

/-- A start: whether the checker expects it to be taken, if it can tell, and the new stream. -/
private def World.start (w : World) (id : Nat) (spec : Audio.Spec) (cfg : Audio.StreamConfig) :
    Option Bool × Option Voice :=
  let code := if spec.format == .u8 then 0 else 3
  let channels := if spec.channels == .mono then 1 else 2
  let voice := do
    let latency ← framesIn spec.rate cfg.latency
    let cap ← framesIn spec.rate cfg.maxQueue
    guard (8000 ≤ spec.rate && spec.rate ≤ limits.audioRate)
    return {
      key := w.voices.length, id, spec := (code, channels, spec.rate), cap, latency
      policy := cfg.overflow, failed := w.lost, given := w.lost, started := w.lost
      site := if w.lost then .away else .wanted : Voice }
  let mine := w.entries.filterMap w.voice?
  let leaving := w.voices.countP fun v => v.closed && !v.given && !v.isAway
  let hidden := w.hidden
  let least := leaving + mine.countP fun v => !v.closed && v.life != .unsure
  let most := leaving + hidden.length + mine.countP fun v => !v.closed
  let used := mine.find? fun v => v.id == id && !v.closed
  let expect :=
    if voice.isNone || limits.audioStreams ≤ least then some false
    else match used with
      | some v => if v.life == .unsure then none else some false
      | none =>
        if most < limits.audioStreams && !hidden.any (·.id == id) then some true else none
  (if w.lax && w.lost then none else expect, voice)

/-- The new stream takes the place of the old one of its name, or of the oldest that is over. -/
private def enter (v : Voice) : M Unit := do
  let w ← get
  let others := w.entries.filter fun k => (w.voice? k).any (·.id != v.id)
  let life (k : Nat) : Life := (w.voice? k).elim .live (·.life)
  let mut lax := w.lax
  let mut entries := others
  if limits.audioStreams ≤ others.length then
    match others.find? fun k => life k == .closed || life k == .unsure with
    | some k =>
      if life k == .unsure then lax := true
      entries := others.filter (· != k)
    | none => lax := true
  set { w with entries := entries ++ [v.key], voices := w.voices ++ [v], lax }

/-- What a request does to the model, and whether the answer is right. -/
private def ask (r : App) (a : Answer) : M Unit := do
  let w ← get
  let v? := w.named r.id
  match r, a with
  | .start id spec cfg, .status s =>
    let (expect, voice) := w.start id spec cfg
    let refused := match s.state with | .failed _ => true | _ => false
    let empty := s.accepted == 0 && s.delivered == 0 && s.queued == 0 && s.dropped == 0 &&
      s.underruns == 0
    unless empty do throw s!"a new stream begins with {repr s}"
    if w.lost then
      -- A stream that is taken has failed too, so the answer does not tell which it is.
      unless refused do throw "a start after the loss is not told of it"
      match expect, voice with
      | some true, some v => enter v
      | some false, _ => pure ()
      | _, _ => modify ({ · with lax := true })
    else
      if expect == some refused then throw s!"a start is answered with {repr s}"
      if !refused then
        unless s.state == .starting do throw s!"a new stream is {repr s.state}"
        let some v := voice | throw "a stream that cannot be was started"
        enter v
  | .query _, .status s | .stop _ _, .status s =>
    let v? : Option Voice := match r with
      | .stop _ drain => v?.map fun v => v.stop drain
      | _ => v?
    match v? with
    | none =>
      unless w.lax || s == ({} : Audio.Status) do
        throw s!"a stream that is not there has {repr s}"
    | some v =>
      if w.lax && v.failed || w.lax && v.closed then
        unless s.accepted == s.delivered + s.queued + s.dropped do throw s!"lost count: {repr s}"
      else
        match v.compare s with
        | .error e => throw e
        | .ok () => pure ()
        if !v.failed then count ({ · with exact := w.stats.exact + 1 })
      let life : Life := if v.life == .unsure && s.state == .closed then .closed else v.life
      put { v with fault := false, life }
  | .write _ b, .done => if let some v := v? then put (v.write b)
  | .pause _ paused, .done => if let some v := v? then if !v.closed then put { v with paused, quietAt := none }
  | .flush _, .done => if let some v := v? then put v.flush
  | .gain _ gain, .done => if let some v := v? then put { v with gain }
  | _, _ => throw s!"the answer {repr a} does not fit the request"

/-- What an event does, before anything is sent. -/
private def apply (e : Event) (answers : List (Nat × Answer)) :
    M (List Deed × List (Nat × Bool × Int × Int)) := do
  let w ← get
  let told (deeds : List Deed) := (deeds, ([] : List (Nat × Bool × Int × Int)))
  match e, answers with
  | .request r, [(id, a)] =>
    unless id == r.id do throw "an answer for another stream"
    if w.closing.isSome then
      unless a matches .refused _ do throw "a request is taken after the shutdown"
    else ask r a
  | .request _, _ => throw s!"{answers.length} answers to a request"
  | _, _ :: _ => throw "an answer nobody waits for"
  | .measure id, [] =>
    if w.isOpen then
      if let some v := w.named id then
        if let some c := v.channel? then putChannel v { c with measureDue := true }
  | .opened, [] =>
    match w.link with
    | .connecting due => set { w with link := .opened due, stall := w.now + 5 * second }
    | .opened _ => pure ()
    | _ => return told [.close]
  | .refused _, [] | .closed _, [] => if w.hasSocket then return told (← lose)
  | .cookies reads, [] =>
    if let .reading _ := w.link then
      let good := reads.filterMap fun r => r.filter (·.size == 256)
      set { w with
        link := .connecting (w.now + 5 * second), ear := {}, greetDue := true, nameDue := false
        cookie := good.headD ⟨Array.replicate 256 0⟩ }
      return told [.connect]
  | .received b, [] =>
    if w.isOpen then
      let (ear, heard) := w.ear.hear b
      set { w with ear, dues := w.dues.filter fun (tag, _) => ear.pending.any (·.tag == tag) }
      return ← learn heard
  | .wrote n, [] =>
    if w.isOpen && 0 < n then
      set { w with unsent := w.unsent.extract n w.unsent.size, stall := w.now + 5 * second }
  | .shutdown, [] =>
    if w.closing.isNone then
      set { w with
        closing := some (w.now + 3 * second)
        voices := w.voices.map fun (v : Voice) =>
          if w.entries.contains v.key && !v.closed then (v.stop (!v.paused)).tidy else v }
  | .tick, [] => pure ()
  return told []

/-- One new packet: allowed now, and what it changes. `late` are the streams whose deadline has
passed in this turn. -/
private def packet (late : List Nat) (s : Sent) : M Unit := do
  let w ← get
  let fresh (tag command key : Nat) (wait : Option Nat) : M Unit := do
    if tag == noChannel || w.ear.pending.any (·.tag == tag) then throw s!"tag {tag} is in use"
    if 24 ≤ w.ear.pending.length then throw "too many requests outstanding"
    modify fun w => { w with
      ear := { w.ear with pending := ⟨tag, command, key⟩ :: w.ear.pending }
      dues := match wait with
        | some d => (tag, w.now + d) :: w.dues
        | none => w.dues }
  count ({ · with packets := w.stats.packets + 1 })
  match s with
  | .auth tag cookie =>
    unless w.greetDue && cookie == w.cookie do throw "a wrong greeting"
    fresh tag 8 0 none
    modify ({ · with greetDue := false })
  | .name tag =>
    unless w.nameDue && w.ear.pending.any (· == ⟨tag, 9, 0⟩) || w.ear.ready do
      throw "the name at the wrong time"
    set { w with nameDue := false }
  | .create tag spec corked target prebuffer sync =>
    let some v := w.voice? sync | throw s!"stream {sync} was never started"
    unless w.ear.ready && v.site matches .wanted && spec == v.spec && corked == v.paused do
      throw s!"stream {sync} is created wrongly"
    unless target == v.latency * v.frame &&
        prebuffer == v.frame * max 1 (min w.manner.prebuffer v.latency) do
      throw s!"stream {sync}: buffer sizes {target} and {prebuffer}"
    fresh tag 3 v.key (some (5 * second))
    put { v with site := .asked corked }
  | .ask tag command c on =>
    let some (v, ch) := w.onChannel c
      | throw s!"command {command} for channel {c}, which is not open"
    let busy := w.busy v.key
    if command == 4 then
      unless late.contains v.key || v.deleteDue || (v.drainDue && !ch.written && !busy) do
        throw s!"stream {v.key} is deleted without a reason"
      fresh tag 4 v.key (some (5 * second))
      if late.contains v.key then count ({ · with expired := w.stats.expired + 1 })
      let v := if late.contains v.key then v.fail else v
      put { v with site := if v.given then .away else .leaving }
    else
      if busy then throw s!"stream {v.key}: command {command} while another is outstanding"
      if v.deleteDue then throw s!"stream {v.key}: command {command} instead of its deletion"
      match command with
      | 41 =>
        unless on == v.paused && on != ch.corked do throw s!"stream {v.key}: a needless cork"
        fresh tag 41 v.key (some (5 * second))
        putChannel v { ch with corked := on }
      | 42 =>
        unless ch.flushDue do throw s!"stream {v.key}: a flush nobody asked for"
        fresh tag 42 v.key (some (5 * second))
        putChannel v { ch with flushDue := false, written := false, dry := true }
      | 14 =>
        unless ch.measureDue do throw s!"stream {v.key}: a question nobody asked"
        fresh tag 14 v.key (some (5 * second))
        putChannel v { ch with measureDue := false }
      | _ =>
        unless v.drainDue && ch.written && !ch.flushDue do
          throw s!"stream {v.key}: a needless drain"
        fresh tag 12 v.key (some (10 * second + v.latency * second / v.spec.2.2))
  | .audio c data =>
    let some (v, ch) := w.onChannel c | throw s!"sound for channel {c}, which is not open"
    if ch.credit < data.size then throw s!"stream {v.key}: {data.size} bytes for credit {ch.credit}"
    if v.given || v.closed || v.paused || ch.flushDue || !v.started then
      throw s!"stream {v.key}: sound at the wrong time"
    if let some (.few, since, due) := w.waitOf v then
      if w.now < due then throw s!"stream {v.key}: sound that should wait from {since} to {due}"
      count ({ · with released := w.stats.released + 1 })
    if data.size % v.frame != 0 then throw s!"stream {v.key}: part of a frame"
    unless data.size ≤ v.queue.size &&
        data == scale v.spec.1 v.gain (v.queue.extract 0 data.size) do
      throw s!"stream {v.key}: other sound than the app wrote"
    let n := data.size / v.frame
    count fun s => { s with
      frames := s.frames + n, scaled := s.scaled + if v.gain == 65536 then 0 else n }
    let queue := v.queue.extract data.size v.queue.size
    let ends := v.life == .draining && queue.isEmpty
    put { v with
      queue, sent := v.sent + n, life := if ends then .closed else v.life
      drainDue := v.drainDue || ends
      site := .opened
        { ch with credit := ch.credit - data.size, written := true, dry := false } }

/-- The bytes offered now: the old ones, then new whole packets. -/
private def readOffer (late : List Nat) : M Unit := do
  let w ← get
  let (b, off) := w.loop.offer
  let offered := b.extract off b.size
  let old := w.unsent.size
  unless offered.extract 0 old == w.unsent do throw "the bytes that wait have changed"
  let mut p := old
  for _ in [:offered.size] do
    if offered.size ≤ p then break
    match sentAt offered p with
    | .error e => throw e
    | .ok (s, next) =>
      packet late s
      p := next
  modify fun w => { w with
    unsent := offered, stall := if old == 0 && 0 < offered.size then w.now + 5 * second else w.stall
    stats := { w.stats with maxWaiting := max w.stats.maxWaiting offered.size } }
  if maxWaiting < offered.size then throw s!"{offered.size} bytes wait"

/-- Nothing that can be done now is left undone. -/
private def nothingLeft : M Unit := do
  let w ← get
  if w.greetDue || w.nameDue then
    if w.isOpen then throw "the greeting or the name is missing"
  if !w.ear.ready then return
  for v in w.voices do
    match v.site with
    | .wanted => throw s!"stream {v.key} is not created"
    | .opened c =>
      if v.deleteDue then throw s!"stream {v.key} is not deleted"
      if !w.busy v.key then
        if c.flushDue || c.measureDue || c.corked != v.paused || v.drainDue then
          throw s!"stream {v.key}: a request is forgotten"
      if v.started && !v.paused && !c.flushDue && !v.closed && !v.queue.isEmpty &&
          v.frame ≤ c.credit && v.reason?.isNone then
        throw s!"stream {v.key}: {v.queued} frames kept back with credit {c.credit}"
    | _ => pure ()
  let mut waiting := []
  for v in w.voices do
    if let some (why, since, due) := w.waitOf v then
      if due ≤ w.now then throw s!"stream {v.key}: {repr why} since {since}, but only until {due}"
      waiting := waiting ++ [(v.key, why, since, due)]
  set { w with waiting }

/-- The plan says what the checker expects. -/
private def checkPlan : M Unit := do
  let w ← get
  let plan := w.loop.plan
  if w.ended then
    unless plan == {} do throw "something to wait for after the end"
    return
  unless plan.read == w.isOpen do throw "reading at the wrong time"
  unless plan.write == (w.isOpen && !w.unsent.isEmpty) do throw "writing at the wrong time"
  let link := match w.link with
    | .resting due | .reading due | .connecting due => [due]
    | .opened due => (if w.ear.ready then [] else [due]) ++
        (if w.unsent.isEmpty then [] else [w.stall])
    | _ => []
  let first := (link ++ w.closing.toList ++ w.dues.map (·.2) ++
    w.waiting.map (·.2.2.2)).min?.map (· - w.now)
  if plan.wait == some 0 then throw "a wait of no time"
  -- Streams the silent device may be playing, also one the checker could not enter.
  -- One plays what it has, notices the end at its next look, and is quiet.
  let voices := w.voices.map fun v =>
    if v.failed && v.quietAt.isNone then
      { v with quietAt := some (w.now + v.lasts (v.cap + v.latency + 2) + 1) }
    else v
  set { w with voices }
  let silent := (w.lax && w.lost) || voices.any fun v =>
    v.failed && !v.closed && !v.paused && v.quietAt.all (w.now < ·)
  if silent then
    if let some d := first then
      unless plan.wait.any (· ≤ d) do throw s!"waits {plan.wait}, but {d} is the next deadline"
  else
    unless plan.wait == first do throw s!"waits {plan.wait} instead of {first}"
    count fun s => { s with
      waits := s.waits + if first.isSome then 1 else 0
      quiet := s.quiet + if first.isNone then 1 else 0 }

/-- No stream is left on the server, once what is due now is done. -/
private def World.empty (w : World) (late : List Nat) : Bool :=
  w.voices.all fun v =>
    match v.site with
    | .away => true
    | .opened _ => v.given || late.contains v.key
    | .leaving => late.contains v.key
    | _ => false

private def finish (late : List Nat) : M (List Deed) := do
  let w ← get
  match w.closing with
  | some due =>
    if w.ended || !(w.empty late || due ≤ w.now) then return []
    let deeds ← unlink .gone
    count ({ · with forced := w.stats.forced + if w.empty late then 0 else 1 })
    modify ({ · with ended := true })
    return deeds ++ [.ended]
  | none => return []

/-- The deadlines of the connection. -/
private def expire : M (List Deed) := do
  let w ← get
  let stalled := !w.unsent.isEmpty && w.stall ≤ w.now
  match w.link with
  | .resting due =>
    if w.now < due then return []
    set { w with link := .reading (w.now + 5 * second) }
    return [.cookies]
  | .reading due | .connecting due => if due ≤ w.now then lose else return []
  | .opened due => if (!w.ear.ready && due ≤ w.now) || stalled then lose else return []
  | _ => return []

/-- Gives one event to the machine and checks everything. -/
private def turn (e : Event) : M Unit := do
  let w ← get
  let r := w.loop.step w.clock e
  let passed := w.clock - w.last
  let waited := w.unsent.size + w.voices.foldl (fun n v => n + v.queue.size) 0
  set { w with
    loop := r.state, last := w.clock, now := w.now + passed
    stats.turns := w.stats.turns + 1 }
  let answers : List (Nat × Answer) :=
    r.ops.filterMap fun | .answer id a => some (id, a) | _ => none
  let got := r.ops.filterMap deedOf
  if w.ended then
    match e, answers with
    | .request q, [(id, .refused _)] => unless id == q.id do throw "an answer for another stream"
    | .request _, _ => throw "a request after the end is not refused"
    | _, _ => unless answers.isEmpty do throw "an answer nobody waits for"
    unless got == (if e matches .opened then [.close] else []) do throw s!"{repr got} after the end"
    unless r.state.offer.1.isEmpty do throw "bytes to write after the end"
    checkPlan
    return
  let (first, positions) ← apply e answers
  let mut deeds := first ++ (← begin)
  -- Too much may have waited inside the machine, where the checker does not see it. Then the
  -- server may be given up, but only if there was that much sound.
  let reason := r.ops.findSome? fun | .lost reason => some reason | _ => none
  if reason == some "the sound server stopped reading" && !(← get).lost &&
      (← get).now < (← get).stall && maxWaiting < 2 * waited + 6000 then
    count ({ · with flooded := w.stats.flooded + 1 })
    deeds := deeds ++ (← lose)
  deeds := deeds ++ (← finish [])
  let mut late := []
  if !(← get).ended then
    let w ← get
    let tags := (w.dues.filter fun (_, due) => due ≤ w.now).map (·.1)
    late := (w.ear.pending.filter fun a => tags.contains a.tag).map (·.key)
    set { w with dues := w.dues.filter fun (_, due) => w.now < due }
    for v in w.voices do
      if let some (.broke, _, due) := w.waitOf v then
        if due ≤ w.now && !late.contains v.key then
          late := late ++ [v.key]
          count fun s => { s with starved := s.starved + 1 }
    deeds := deeds ++ (← expire)
    deeds := deeds ++ (← finish late)
  unless got == deeds do
    throw s!"does {repr got}{reason.elim "" (s!" ({·})")} instead of {repr deeds}"
  let told := r.ops.filterMap fun
    | .position id p => some (id, p.playing, p.writeIndex.toInt, p.readIndex.toInt)
    | _ => none
  unless told == positions do throw s!"positions {told} instead of {positions}"
  count fun s => { s with positions := s.positions + positions.length }
  if (← get).ended || (← get).lost then
    unless r.state.offer.1.isEmpty do throw "bytes to write without a connection"
  else
    readOffer late
    -- Streams that are given up without a packet: not created or not deleted in time.
    for key in late do
      if let some v := (← get).voice? key then
        match v.site with
        | .asked _ =>
          count fun s => { s with expired := s.expired + 1 }
          put v.fail
        | .leaving => put { v.fail with site := .away }
        | .opened _ => throw s!"stream {key} is not given up in time"
        | _ => pure ()
    nothingLeft
  checkPlan
  -- What the driver has to do now.
  for op in r.ops do
    match op with
    | .connect _ => modify fun w => { w with news := match w.manner.absent with
        | 0 => some .opened
        | 1 => some (.refused "no server")
        | _ => none }
    | .readCookies _ limit =>
      unless limit == 257 do throw "another limit for cookies"
      let n ← rand 3
      let file (k : Nat) : Option ByteArray := some ⟨Array.replicate k 9⟩
      modify ({ · with news := some (.cookies [[none], [file 256], [file 257, file 256],
        [file 255]][n]!) })
    | _ => pure ()

/-! ### The server -/

private def say (b : ByteArray) : M Unit := modify fun w => { w with says := w.says ++ b }

/-- The server answers a request, more or less as it should. -/
private def answer (tag : Nat) (right : ByteArray) : M Unit := do
  let w ← get
  if w.manner.odd ≤ (← rand 99) then say right
  else match ← rand 9 with
    | 0 | 1 => pure ()
    | 2 | 3 | 4 => modify ({ · with held := w.held ++ [right] })
    | 5 => say (refusal tag 5)
    | 6 | 7 => say (refusal tag (1 + (← rand 5)))
    | 8 => say (right ++ if (← rand 9) == 0 then right else .empty)
    | _ => if (← rand 9) == 0 then say (reply (tag + 1)) else say (refusal tag 3)

/-- An answer of the handshake, which is right more often: most of a session comes after it. -/
private def greet (tag : Nat) (right : ByteArray) : M Unit := do
  if (← rand 5) == 0 then answer tag right else say right

/-- The server reads one packet. -/
private def serve (s : Sent) : M Unit := do
  let w ← get
  match s with
  | .auth tag _ =>
    if w.manner.denies > (if w.again then 1 else 0) then say (refusal tag 1)
    else greet tag (reply tag [u32 35])
  | .name tag => greet tag (reply tag [u32 7])
  | .create tag spec _ target _ _ =>
    let odd := (← rand 99) < w.manner.odd
    let c := if odd && (← rand 5) == 0 then w.nextChannel - 1 else w.nextChannel
    let spec := if odd && (← rand 4) == 0 then (3, 2, 44100) else spec
    modify ({ · with nextChannel := c + 1 })
    answer tag (createdReply tag c w.manner.credit spec [4194304, target, 2, 960])
  | .ask tag 14 _ _ =>
    let x ← rand 5000
    answer tag (positionReply tag (x % 2 == 0) x ((x : Int) - 700))
  | .ask tag .. => answer tag (reply tag)
  | .audio c data => if w.manner.plays then say (message 61 [u32 c, u32 data.size])

/-- The server takes in what has arrived. -/
private def serveAll : M Unit := do
  for _ in [:200] do
    let w ← get
    let n := 20 + word w.partly 0
    if w.partly.size < 20 || w.partly.size < n then break
    match sentAt w.partly 0 with
    | .error e => throw s!"the server got something else: {e}"
    | .ok (s, _) =>
      set { w with partly := w.partly.extract n w.partly.size }
      serve s

/-! ### The driver -/

private def report : M Bool := do
  let w ← get
  match w.news with
  | none => return false
  | some e =>
    set { w with news := none }
    turn e
    return true

/-- The socket takes at most `n` bytes. -/
private def writeSome (n : Nat) : M Bool := do
  let w ← get
  let room := w.manner.takes.elim w.unsent.size (· - w.taken)
  let n := min n (min room w.unsent.size)
  if !w.loop.plan.write || n == 0 then return false
  set { w with partly := w.partly ++ w.unsent.extract 0 n, taken := w.taken + n }
  turn (.wrote n)
  serveAll
  return true

/-- At most `n` bytes arrive. -/
private def readSome (n : Nat) : M Bool := do
  let w ← get
  let n := min n w.says.size
  if !w.loop.plan.read || n == 0 then return false
  set { w with says := w.says.extract n w.says.size }
  turn (.received (w.says.extract 0 n))
  return true

/-- Moves everything that is on its way. -/
private def rest : M Unit := do
  let n := (← get).manner.piece
  for _ in [:400] do
    unless (← report) || (← writeSome n) || (← readSome n) do break

/-- Lets `d` nanoseconds pass; wakes up when the plan says, `slack` too late. -/
private def pass (d slack : Nat) : M Unit := do
  let mut left := d
  for _ in [:200] do
    if left == 0 then return
    let w ← get
    match w.loop.plan.wait with
    | some n =>
      if left < n then break
      set { w with clock := w.clock + n + slack }
      left := left - n
      turn .tick
    | none => break
  modify fun w => { w with clock := w.clock + left }

private def noise (n : Nat) : M ByteArray := do
  let w ← get
  let mut rng := w.rng
  let mut b := ByteArray.emptyWithCapacity (n + 8)
  for _ in [:(n + 7) / 8] do
    let (x, next) := rng.next
    rng := next
    for i in [:8] do b := b.push (x >>> (8 * i.toUInt64)).toUInt8
  set { w with rng }
  return b.extract 0 n

private def request (r : App) : M Unit := turn (.request r)

private def startStream (id a b : Nat) : M Unit := do
  let spec : Audio.Spec :=
    { rate := #[8000, 48000, 44100, 8000, 11025, 7999][b % 6]!
      channels := if a / 4 % 2 == 0 then .mono else .stereo
      format := if a / 8 % 3 == 0 then .u8 else .s16le }
  let cfg : Audio.StreamConfig :=
    { latency := #[20 * ms, 20 * ms, 10 * ms, 125000, 1000 * ms, 20833][b / 6 % 6]!
      maxQueue := #[20 * ms, 10 * ms, 1 * ms, 20 * ms, 125000, 0][b / 36 % 6]!
      overflow := #[.flush, .dropOldest, .dropNewest][a / 24 % 3]! }
  request (.start id spec cfg)

/-- The server says something nobody asked for. -/
private def speak (a b : Nat) : M Unit := do
  let w ← get
  let open_ := w.voices.filterMap fun v => v.channel?.map (·.number)
  let c := if b % 5 == 0 then 40 + b % 7 else (open_[b % max 1 open_.length]?).getD (40 + b % 7)
  match a % 14 with
  | 0 => say (message 64 [u32 c])
  | 1 | 2 | 3 => say (message 63 [u32 c])
  | 4 => say (message 63 [])
  | 5 => say (message 86 [u32 c])
  | 6 => say (message 76 [u32 c, flag (b % 2 == 0)])
  | 7 => say (message 62 [u32 c])
  | 8 => say (message 78 [u32 c, u32 1, text "other"])
  | 9 => say (message (87 + b % 8) [u32 c])
  | 10 => say (frame c (nats [1, 2, 3]))
  | _ => say (message 61 [u32 c, u32 (if b % 50 == 0 then 0xffffffff else b)])

/-- Garbage. -/
private def spoil (a b : Nat) : M Unit := do
  let w ← get
  match a % 6 with
  | 0 => say (frame noChannel (nats [0x4c, 0, 0]))
  | 1 => say (be4 (b * 1000) ++ be4 0 ++ be4 0 ++ be4 0 ++ be4 0)
  | 2 => say (reply b)
  | 3 => say (refusal (1 + b % 12) 5)
  | 4 => say (message 61 [u32 noChannel, u32 5])
  | _ =>
    if w.says.isEmpty then say (← noise 24)
    else
      let i := b % w.says.size
      set { w with says := w.says.extract 0 i ++ nats [a] ++ w.says.extract (i + 1) w.says.size }

/-- One move. The numbers of a move are read modulo what they can mean. -/
private def move (kind a b : Nat) : M Unit := do
  let w ← get
  let id := a % 4
  match kind with
  | 0 => startStream id a b
  | 1 =>
    let size := if a % 11 == 5 then b * 4 else b / 4 * 4
    request (.write id (← noise size))
  | 2 => request (.pause id (b % 2 == 0))
  | 3 => request (.flush id)
  | 4 => request (.gain id (#[65536, 0, 32768, 65535, 100000, 1000000][b % 6]!))
  | 5 => request (.query id)
  | 6 => request (.stop id)
  | 7 => request (.stop id false)
  | 8 => turn (.measure id)
  | 9 => rest
  | 10 => discard <| readSome (1 + b % 90)
  | 11 => discard <| writeSome (1 + b % 700)
  | 12 => discard report
  | 13 => pass (b * ms) (a % 3 * a)
  | 14 => pass (b * 5 * ms) 0
  | 15 =>
    -- The driver was asleep, or the clock was set back.
    set { w with clock := if a % 3 == 0 then w.clock - b * ms else w.clock + b * 2 * ms }
    turn .tick
  | 16 => speak 13 b
  | 17 => speak a b
  | 18 =>
    -- The server gives an answer it has kept.
    if let some x := w.held[a % max 1 w.held.length]? then
      set { w with held := w.held.eraseIdx (a % w.held.length) }
      say x
  | 19 => spoil a b
  | 20 =>
    -- Reports that come too late or twice.
    match a % 5 with
    | 0 => if !w.hasSocket || w.isOpen then turn .opened
    | 1 => if !w.hasSocket then turn (.refused "late")
    | 2 => if !w.isOpen then turn (.received (reply 1 [u32 35]))
    | 3 => if !w.isOpen then turn (.wrote b)
    | _ => if !(w.link matches .reading _) then turn (.cookies [none])
  | 21 => if w.hasSocket then turn (.closed (if a % 2 == 0 then none else some "broken pipe"))
  | 22 => turn .shutdown
  | _ => request (.query id)

/-- The app ends: whatever the server does, the end comes in time. -/
private def shutdown : M Unit := do
  if (← get).closing.isNone then turn .shutdown
  let deaf := (← rand 3) == 0
  for i in [:1000] do
    if (← get).ended then break
    if !deaf then rest
    let w ← get
    if w.ended then break
    let some n := w.loop.plan.wait | throw "nothing to wait for before the end"
    -- After many ticks of the silent device, sleep to the end.
    let n := if i < 300 then n else w.closing.elim n (· - w.now)
    set { w with clock := w.clock + n }
    turn .tick
  unless (← get).ended do throw "no end"
  request (.query 0)
  request (.start 1 {} {})
  turn .opened
  turn (.closed none)
  turn .shutdown

private def session (x : Case) : M Unit := do
  -- The greeting is there from the beginning.
  readOffer []
  for (kind, a, b) in x.moves do
    move kind a b
    if (← rand 99) < x.manner.eager then rest
  -- Every stream is asked about before the end, then the app ends.
  if (← get).closing.isNone then
    for id in [:4] do request (.query id)
  shutdown

/-- Runs one case. -/
def run (x : Case) (stats : Stats) : Except String Stats := do
  let cookie : ByteArray := ⟨Array.replicate 256 7⟩
  let config : LeanGtk.Pulse.Loop.Config :=
    { playback := { client := clientName, stream := streamName, prebuffer := x.manner.prebuffer }
      server := if x.manner.absent == 3 then .error (.notFound "server")
        else LeanGtk.Pulse.Address.Server.ofPath "/run/native"
      cookiePaths := ["/c"] }
  let clock := 7 * second
  let .ok loop := LeanGtk.Pulse.Loop.State.start limits config
      [none, if x.manner.cookie then some cookie else none] clock
    | throw "no session"
  let w : World :=
    { manner := x.manner, loop, clock, last := clock, rng := Rng.ofSeed x.seed, stats
      cookie := if x.manner.cookie then cookie else ⟨Array.replicate 256 0⟩ }
  let ((), w) ← (session x).run w
  let s := w.stats
  let s := if w.again then { s with again := s.again + 1 } else s
  if w.lost then return { s with lost := s.lost + 1 }
  if w.voices.isEmpty then return { s with unused := s.unused + 1 }
  return { s with kept := s.kept + 1 }

/-! ### Generating -/

/-- A session: mostly a server that does its work, sometimes one that does not. -/
def gen : Gen Case := do
  let pick {α : Type} (first : α) (more : List α) : Gen α :=
    Gen.oneOf (pure first) (more.map pure)
  let manner : Manner := {
    odd := ← pick 0 [0, 5, 20, 60]
    eager := ← pick 100 [100, 70, 30, 0]
    credit := ← pick 1000 [0, 3, 300, 5000, 0xffffffff]
    plays := ← Gen.bool
    piece := ← pick 65536 [65536, 65536, 100, 33]
    denies := ← Gen.frequency (pure 0) [(12, pure 0), (1, pure 1), (1, pure 2)]
    takes := ← Gen.frequency (pure none) [(20, pure none), (1, pure (some 1500)),
      (1, pure (some 700)), (1, pure (some 30))]
    absent := ← Gen.frequency (pure 0) [(27, pure 0), (1, pure 1), (1, pure 2), (1, pure 3)]
    cookie := (← Gen.nat 2) != 0
    prebuffer := ← pick 1 [0, 7, 5000] }
  let seed := (← Gen.uint64).toNat
  if (← Gen.nat 99) == 0 then
    -- A server that asks for everything and then stops reading, and an app that goes on.
    let manner := { manner with
      odd := 0, denies := 0, absent := 0, credit := 0xffffffff, takes := some 1000, eager := 100 }
    -- 16 bits stereo at 48 000 Hz with 20 ms of queue, so that a write is taken whole, and a
    -- latency of 6 frames, so that it is sent at once.
    return { seed, manner, moves := [(0, 12, 19), (0, 13, 19), (0, 14, 19)] ++
      (List.range 60).map fun i => (1, i % 3, 3000) }
  let common : Gen Nat := Gen.frequency (pure 1)
    [(6, pure 0), (22, pure 1), (6, pure 2), (3, pure 3), (4, pure 4), (6, pure 5), (3, pure 6),
     (2, pure 7), (3, pure 8), (5, pure 9), (5, pure 10), (5, pure 11), (3, pure 12), (6, pure 13),
     (3, pure 14), (2, pure 15), (10, pure 16), (4, pure 17), (4, pure 18)]
  let rare : Gen Nat := pick 20 [20, 20, 19, 21, 22]
  let hostile ← pick 0 [0, 0, 0, 3, 10]
  let one : Gen (Nat × Nat × Nat) := do
    let kind ← if (← Gen.nat 99) < hostile then rare else common
    return (kind, ← Gen.nat 200, ← Gen.nat 1200)
  let start := do return (0, ← Gen.nat 200, ← pick 0 [1, 2, 7, 78, 151])
  let first ← match ← Gen.nat 9 with
    | 0 => pure []
    | 1 | 2 | 3 => Gen.vector 2 start
    | _ => Gen.vector 1 start
  return { seed, manner, moves := first ++ (← Gen.listOf 60 one) }

/-- Simpler cases: fewer moves, smaller numbers, a better server. -/
def Case.shrink (x : Case) : List Case :=
  let m := x.manner
  let kinder := (if m.odd != 0 then [{ m with odd := 0 }] else []) ++
    (if m.denies != 0 then [{ m with denies := 0 }] else []) ++
    (if m.takes.isSome then [{ m with takes := none }] else []) ++
    (if m.plays then [{ m with plays := false }] else []) ++
    (if m.piece != 65536 then [{ m with piece := 65536 }] else []) ++
    (if m.eager != 100 then [{ m with eager := 100 }] else [])
  kinder.map ({ x with manner := · }) ++
    (shrinkList Shrink.shrink x.moves).map ({ x with moves := · })

private def nameOf (kind : Nat) : String :=
  #["start", "write", "pause", "flush", "gain", "query", "drain", "stop", "measure", "rest", "read",
    "write to the socket", "report", "pass", "pass long", "sleep", "grant", "message", "release",
    "garbage", "late report", "closed", "shutdown"].getD kind "query"

/-- A case for a person. -/
def Case.describe (x : Case) : String :=
  s!"  seed {x.seed}\n  {repr x.manner}\n  moves (stream or choice, size): " ++
    ", ".intercalate (x.moves.map fun (k, a, b) => s!"{nameOf k} {a} {b}")

end Session

/-! ## The campaign -/

/-- What both kinds have reached. -/
structure Stats where
  /-- Cases of the first kind. -/
  streams : Nat := 0
  /-- Their outcomes. -/
  bytes : Bytes.Stats := {}
  /-- Cases of the second kind. -/
  sessions : Nat := 0
  /-- Their outcomes. -/
  session : Session.Stats := {}
  deriving Repr

/-- Every kind of outcome was reached, in a campaign that is long enough. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.streams + s.sessions == count && s.bytes.covered s.streams && s.session.covered s.sessions

private def reduced {α σ : Type} [Inhabited σ] (shrink : α → List α)
    (run : α → σ → Except String σ) (describe : α → String) (x : α) (reason : String) : String :=
  let (small, steps) := shrinkLoop shrink (fun x => (run x default).toBool) 300 x 0
  let reason := match run small default with
    | .error e => e
    | .ok _ => reason
  let reason := reason.replace "Tests.Fuzz.Pulse." ""
  s!"{reason}\n  reduced in {steps} steps to\n{describe small}\n "

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (seed index : Nat) (stats : Stats) : Except String Stats :=
  let start := (mix64 (seed.toUInt64 + index.toUInt64 * goldenGamma)).toNat
  if index % 4 == 3 then
    let x := Session.gen.sample start
    match Session.run x stats.session with
    | .ok session => .ok { stats with sessions := stats.sessions + 1, session }
    | .error e =>
      let _ : Inhabited Session.Stats := ⟨{}⟩
      .error (reduced Session.Case.shrink Session.run Session.Case.describe x e)
  else
    let x := Bytes.gen.sample start
    match Bytes.run x stats.bytes with
    | .ok bytes => .ok { stats with streams := stats.streams + 1, bytes }
    | .error e =>
      let _ : Inhabited Bytes.Stats := ⟨{}⟩
      .error (reduced Bytes.Case.shrink Bytes.run Bytes.Case.describe x e)

end Tests.Fuzz.Pulse

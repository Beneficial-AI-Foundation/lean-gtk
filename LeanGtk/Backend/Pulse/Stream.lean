import LeanGtk.Audio.Session
import LeanGtk.Backend.Pulse.Client

/-!
# Playback streams on the sound server (Plan.md §4.15 M-7 (b)–(d), M-8, M-10; §3.4, §5.10)

One pure machine that joins the sound session of the app (`Audio.Session`) and the client of one
connection (`Pulse.Client`), written from `docs/sound-protocol.md` (sections 6.6 to 6.10 and 7
to 9). `State` holds both and a table of `Slot`s, one for each stream of the session that lives
on the server. `State.step` takes one `Input` (a request of the app, bytes of the server, …) and
gives a `Step`: the new state, the answer for the app, the bytes to send, and what a silent
device has to do for the streams the server does not play. The driver moves bytes and keeps the
time; it decides nothing.

**A step** has two parts. First the input is taken in: the session answers a request, or the
client's events change the table (`Step.hear`); nothing is sent. Then `Step.settle` goes over the
table once and sends whatever is due. Nothing else sends, so an input that makes nothing due
sends nothing (M-10).

**A slot** goes through four phases (`Phase`).

* `wanted`: the connection is not ready yet. A stream that ends here never reaches the server.
* `creating`: the creation request is outstanding. Pausing and ending are kept in the slot.
* `live`: the server gave a channel and the first credit. Sound may be sent.
* `deleting`: the deletion is outstanding. The channel is forgotten, so whatever the server
  still says about it finds no slot.

**Creation.** The target is the latency of the stream in bytes; the capacity and the minimum
request are left to the server. The prebuffer is `Config.prebuffer` frames, one by default, and
never more than the target. With the server's default (the target) a sound shorter than the
target would stay silent until more is written or the stream is drained; with one frame the
server plays whatever arrives, and it is this machine that decides when to begin. Each stream has
its own synchronisation group. A stream whose reply names another sample format than the one asked
for has failed.

**Holding back.** A server that begins with the first small write of an app runs dry before the
next one. So while the server has nothing of a stream (`Channel.hold`: after the creation, a flush
and every underrun) its sound is held back until the latency target is queued (`cushion`), or the
stream drains. A shorter sound must be heard too: `State.waiting` names the streams with sound that
is held back, the loop gives each a short deadline and then gives `Input.release`. Once sound was
sent, more of it goes out at once. `cushion` never exceeds the queue; an app whose queue is hardly
longer than its latency target should know that sound held back takes room in it.

**No credit.** `State.waiting` also names the streams with sound for which the server never gave
credit although it has nothing of them and could play them (`Wait.credit`). For those the loop has a
long deadline, and then the stream is given up with `Input.expire`.

**Credit.** The creation reply and every `request` message for the channel add to it; every
audio packet takes its size. Nothing else changes it: after a flush the old credit is kept and
none is made up, so what is sent never exceeds what was granted, and more credit comes when the
server asks for it.

**Requests of a live stream** are not queued but merged: the slot remembers that a flush is due,
whether the stream is to be paused, and that its position is wanted. One of them is outstanding
at a time, so an app that toggles pause a thousand times has one request outstanding and one
to follow. A deletion does not wait for them. While a flush is due no sound is sent, so the flush
never drops sound that was written after it.

**The end.** `drain` comes from the session when the last frame has been handed over. Then the
machine sends the drain request, waits for its reply, deletes the stream, and reports `closed`
when the deletion is answered. `close` deletes at once. A stream without sound on the server is
not drained but deleted.

**Failures.** An error for one stream, a kill, or a wrong format ends that stream only: the
session is told `failed` and describes the stream again for the silent device. Error 5 means that
the stream is gone; after any other error it is deleted (`Slot.forsaken` until that is sent). When
the connection fails, or the driver gives up (`Input.lose`), the whole device is lost, once
and for all, nothing is sent any more, and what the server still says is not read. The exception
is `Failure.reconnect`: the authentication was refused and a second attempt may succeed; then
`Step.retry` is true, the streams keep waiting, and the driver answers with `Input.reconnect` or
`Input.lose`.

**The silent device.** `Step.silent` has the actions for the streams the server does not play:
those that failed, and all of them once the device is lost. The driver gives them to the null
device and passes its events back with `Input.silent`, which ignores a stream that is on the
server.

**Records.** `Observer` is what somebody who watches the socket knows about the channels; it does
not look into the machine. The guarantees compare the two (`History`).

**The proofs** follow the definitions: `History.good` (what the machine knows is what the watcher
knows), then `State.Due` (what can be done for a stream now) with `History.sound` (after any
history nothing is due, and each stream has the requests outstanding that its phase says), and
`State.settled_step` (a stream leaves the table only when the session has heard of its end).
-/

namespace LeanGtk.Pulse.Playback
open Wire
open Wire.Request (Packet Cookie)
open LeanGtk.Audio (StreamKey Action)

/-! ## The table of streams -/

/-- What a stream still has to do before it ends. -/
inductive Ending where
  /-- The app has not ended it, or frames are still queued in the session. -/
  | no
  /-- Play what the server has, then delete it. -/
  | drain
  /-- Delete it now. -/
  | now
  deriving DecidableEq, Repr

/-- A stream that is open on the server. -/
structure Channel where
  /-- The server's name for it. -/
  number : UInt32
  /-- The bytes that may be sent now. -/
  credit : Nat
  /-- Whether the server was last told to hold it. -/
  corked : Bool
  /-- A flush has to be sent. -/
  flush : Bool := false
  /-- Its position has to be asked for. -/
  measure : Bool := false
  /-- A cork, flush, latency or drain request is outstanding. -/
  busy : Bool := false
  /-- Sound was sent since it was opened or last flushed. -/
  written : Bool := false
  /-- The server said that its sink is suspended, so nothing plays now. -/
  suspended : Bool := false
  /-- The server has nothing of the stream to play, so its next sound waits until there is enough
  of it (`ample`) or `Input.release` comes. -/
  hold : Bool := true
  deriving DecidableEq, Repr

/-- How far a stream has come on the server (see the module doc). -/
inductive Phase where
  /-- To be created. -/
  | wanted
  /-- The creation is outstanding; whether it asked for a corked stream. -/
  | creating (corked : Bool)
  /-- Open. -/
  | live (channel : Channel)
  /-- The deletion is outstanding. -/
  | deleting
  deriving DecidableEq, Repr

/-- A stream of the session on the server. -/
structure Slot where
  /-- The session's name for it. -/
  key : StreamKey
  /-- The format of its frames. -/
  spec : Audio.Spec
  /-- Its latency target in frames. -/
  latency : Nat
  /-- The app holds it. -/
  paused : Bool := false
  /-- How it is to end. -/
  ending : Ending := .no
  /-- The session was told that it failed; it only has to be deleted. -/
  forsaken : Bool := false
  /-- How far it has come. -/
  phase : Phase := .wanted
  deriving DecidableEq, Repr

/-- The open channel of a slot. -/
def Slot.channel? (s : Slot) : Option Channel :=
  match s.phase with
  | .live ch => some ch
  | _ => none

/-- The slot of a key. -/
def find (slots : List Slot) (key : StreamKey) : Option Slot := slots.find? fun s => s.key == key

/-- Puts a slot in the place of the one with its key. -/
def put (slots : List Slot) (s : Slot) : List Slot :=
  slots.map fun x => if x.key = s.key then s else x

/-- Takes the slot of a key out. -/
def drop (slots : List Slot) (key : StreamKey) : List Slot := slots.filter fun s => s.key != key

/-- The slot whose open channel has this number, with that channel. -/
def onChannel (slots : List Slot) (number : UInt32) : Option (Slot × Channel) :=
  slots.findSome? fun s =>
    match s.phase with
    | .live ch => if ch.number = number then some (s, ch) else none
    | _ => none

/-- What an action of the session changes in the slot it is about. -/
def Slot.wish (s : Slot) : Action → Slot
  | .open _ _ _ _ _ | .ready _ => s
  | .cork _ paused => { s with paused }
  | .flush _ =>
    match s.phase with
    | .live ch => { s with phase := .live { ch with flush := true } }
    | _ => s
  | .drain _ => if s.ending = .now then s else { s with ending := .drain }
  | .close _ => { s with ending := .now }

/-! ## Holding sound back -/

/-- The frames that must be queued before the first of them is sent to a server that has none:
the latency target, but no more than the queue can hold, and at least one. -/
def cushion {lim : Limits} (st : Audio.Stream lim) : Nat := max 1 (min st.latency st.cap)

/-- Enough is queued to begin, or no more will come. -/
def ample {lim : Limits} (st : Audio.Stream lim) : Bool :=
  st.phase = .draining || cushion st ≤ st.queue.queued

/-- Sound of the stream may go to its channel: the server still has some, or enough is queued. -/
def freed {lim : Limits} (s : Audio.Session lim) (key : StreamKey) (ch : Channel) : Bool :=
  !ch.hold || match s.findKey key with
    | some e => ample e.stream
    | none => false

/-- What queued sound waits for on an open stream. -/
inductive Wait where
  /-- More sound of the app, for at most a short time: then `Input.release` is due. -/
  | more
  /-- Credit. The server has nothing of the stream and lets nothing be sent. -/
  | credit
  deriving DecidableEq, Repr

/-- The most bytes one take may ask for: the credit, and what fits one packet. -/
def Step.budget (lim : Limits) (ch : Channel) : Nat :=
  min ch.credit (min Frame.maxSend lim.audioReply)

/-- What the sound of a slot waits for, if it is a thing that needs a deadline. -/
def Slot.waits {lim : Limits} (session : Audio.Session lim) (s : Slot) : Option Wait :=
  match s.phase, session.findKey s.key with
  | .live ch, some e =>
    if ch.flush ∨ s.forsaken ∨ e.stream.hasFrames = false then none
    else if Step.budget lim ch < e.stream.deviceSpec.frameBytes then
      if ch.written ∨ ch.corked ∨ ch.suspended then none else some .credit
    else if ch.hold ∧ ample e.stream = false then some .more else none
  | _, _ => none

/-! ## The machine -/

/-- What the driver chooses when it opens the device. -/
structure Config where
  /-- The client's `application.name`. -/
  client : String
  /-- The `media.name` of every stream. -/
  stream : String := "sound"
  /-- How many frames the server waits for before it starts to play, at most the latency target
  of the stream; 0 counts as 1. -/
  prebuffer : Nat := 1
  deriving DecidableEq, Repr

/-- The sound device on the server, with the app's session (see the module doc). -/
structure State (lim : Limits) where
  /-- The connection. The key of a request is the stream it is about. -/
  client : Client.State lim StreamKey
  /-- The streams of the app. -/
  session : Audio.Session lim
  /-- The streams on the server. -/
  slots : List Slot := []
  /-- The names and the prebuffer. -/
  config : Config
  /-- The device is lost for good. -/
  over : Bool := false
  /-- How often the server said that a buffer overflowed. -/
  overflows : Nat := 0

/-- One input of the machine. -/
inductive Input where
  /-- The app asks. -/
  | request (r : Audio.Request)
  /-- Bytes of the server arrive. -/
  | receive (bytes : ByteArray)
  /-- The connection was closed or lost. -/
  | disconnect
  /-- The driver gives up on the server, for example after a deadline. -/
  | lose (reason : String)
  /-- The driver gives up on one stream, for example when a drain takes too long. -/
  | expire (key : StreamKey) (reason : String)
  /-- Sound of the stream was held back long enough: send what there is. -/
  | release (key : StreamKey)
  /-- Connected again after `Step.retry`: the cookie for the new connection. -/
  | reconnect (cookie : Cookie)
  /-- An event of the silent device. Ignored for a stream that is on the server. -/
  | silent (event : Audio.Event)
  /-- Ask the server where playback of a stream is. The answer comes in `Step.positions`; there
  is none for a stream that is not open. -/
  | measure (key : StreamKey)

/-- What one step gives. -/
structure Step (lim : Limits) where
  /-- The state after it. -/
  state : State lim
  /-- The answer for the app, for `start`, `query` and `stop`. -/
  answer : Option Audio.Status := none
  /-- The frames for the silent device, when it asked. -/
  pcm : Option Audio.Pcm := none
  /-- What the silent device has to do, in order. -/
  silent : List Action := []
  /-- What the client said, in order. -/
  heard : List (Client.Event StreamKey) := []
  /-- The client's packet of the handshake, if there is one. -/
  hello : ByteArray := .empty
  /-- The requests and the audio sent, in order. -/
  packets : Array Packet := #[]
  /-- The bytes to send: `hello`, then the packets. -/
  send : ByteArray := .empty
  /-- The positions the server gave. -/
  positions : List (StreamKey × PlaybackPosition) := []
  /-- The device was lost in this step, and why. -/
  lost : Option String := none
  /-- The authentication was refused and one more attempt may succeed. The streams wait for
  `Input.reconnect` or `Input.lose`. -/
  retry : Bool := false
  /-- Errors for the driver's log. -/
  log : List Error := []

/-- The sample spec of the wire for a format. -/
def wireSpec (s : Audio.Spec) : SampleSpec :=
  ⟨Request.formatCode s.format, s.channels.count.toUInt8, s.rate.toUInt32⟩

/-- The creation request of a slot. -/
def Slot.creation (config : Config) (s : Slot) : Request.Stream where
  spec := s.spec
  name := config.stream
  buffer :=
    { target := s.spec.bytesOfFrames s.latency
      prebuffer := some (s.spec.bytesOfFrames (max 1 (min config.prebuffer s.latency))) }
  syncId := s.key.toUInt32.toNat
  corked := s.paused

/-- The reason of a failed connection, for the app. -/
def reasonOf : Client.Failure → String
  | .denied code _ => s!"the sound server refused the connection: {ServerError.describe code}"
  | .unnamed code => s!"the sound server refused the client's name: {ServerError.describe code}"
  | .peer e => toString e
  | .closed => "the sound server closed the connection"

/-- The reason of a request refused by the server, for the app. -/
def refusedBy (code : UInt32) : String :=
  s!"the sound server refused the stream: {ServerError.describe code}"

/-- The reason of a stream the server ended. -/
def killed : String := "the sound server ended the stream"

/-- The reason of a stream opened with another format. -/
def otherFormat : String := "the sound server opened the stream with another sample format"

/-- The reason when the server's channels make no sense. -/
def confused : String := "sound server: a stream was created twice or not asked for"

namespace Step

variable {lim : Limits}

/-- Replaces the table. -/
def withSlots (w : Step lim) (slots : List Slot) : Step lim :=
  { w with state := { w.state with slots } }

/-- An action of the session: for the slot of its stream, or for the silent device. -/
def pass (w : Step lim) (a : Action) : Step lim :=
  match find w.state.slots a.key with
  | some s => if s.forsaken then { w with silent := w.silent ++ [a] }
      else w.withSlots (put w.state.slots (s.wish a))
  | none => { w with silent := w.silent ++ [a] }

/-- An action that answers a request of the app: only here a stream is opened on the server. -/
def order (w : Step lim) (a : Action) : Step lim :=
  match a with
  | .open key _ spec latency _ =>
    if w.state.over then { w with silent := w.silent ++ [a] }
    else w.withSlots (w.state.slots ++ [{ key, spec, latency }])
  | a => w.pass a

/-- Tells the session of an event and does what it answers. -/
def tell (w : Step lim) (ev : Audio.Event) : Step lim :=
  let r := w.state.session.event ev
  r.actions.foldl pass
    { w with state := { w.state with session := r.session }, log := w.log ++ r.log.toList }

/-- The whole device is lost. -/
def lose (w : Step lim) (reason : String) : Step lim :=
  if w.state.over then w
  else
    let r := w.state.session.event (.lost reason)
    { w with
      state := { w.state with session := r.session, slots := [], over := true }
      silent := w.silent ++ r.actions
      lost := some reason }

/-- The stream of a slot is gone from the server. -/
def gone (w : Step lim) (s : Slot) (ev : Audio.Event) : Step lim :=
  let w := w.withSlots (drop w.state.slots s.key)
  if s.forsaken then w else w.tell ev

/-- The stream of a slot has failed, but the server may still have it. -/
def forsake (w : Step lim) (s : Slot) (reason : String) : Step lim :=
  if s.forsaken then w
  else (w.withSlots (put w.state.slots { s with forsaken := true, ending := .now })).tell
    (.failed s.key reason)

/-! ### Taking in what the client says -/

/-- The server created a stream for the key. -/
def created (w : Step lim) (key : StreamKey) (c : CreatedStream) : Step lim :=
  match onChannel w.state.slots c.channel, find w.state.slots key with
  | none, some s =>
    match s.phase with
    | .creating corked =>
      let s := { s with phase := .live { number := c.channel, credit := c.credit.toNat, corked } }
      let w := w.withSlots (put w.state.slots s)
      if c.spec = wireSpec s.spec then
        if s.forsaken then w else w.tell (.started key)
      else w.forsake s otherFormat
    | _ => w.lose confused
  | _, _ => w.lose confused

/-- The server carried out a request other than a creation. -/
def done (w : Step lim) (key : StreamKey) (command : Request.Command) : Step lim :=
  match find w.state.slots key with
  | none => w
  | some s =>
    match s.phase with
    | .live ch =>
      let ending := if command = .drain then .now else s.ending
      w.withSlots (put w.state.slots { s with ending, phase := .live { ch with busy := false } })
    | .deleting => if command = .delete then w.gone s (.closed key) else w
    | _ => w

/-- The server refused a request. -/
def refused (w : Step lim) (key : StreamKey) (command : Request.Command) (code : UInt32) :
    Step lim :=
  match find w.state.slots key with
  | none => w
  | some s =>
    match s.phase with
    | .wanted => w
    | .creating _ => w.gone s (.failed key (refusedBy code))
    | .live _ =>
      if code = ServerError.noEntity then w.gone s (.failed key (refusedBy code))
      else w.forsake s (refusedBy code)
    | .deleting =>
      if command = .delete then
        w.gone s (if code = ServerError.noEntity then .closed key else .failed key (refusedBy code))
      else w

/-- A message that answers nothing. One about a channel that is not open here does nothing, and
neither does one that names none. -/
def notice (w : Step lim) : ServerMessage → Step lim
  | .request c n =>
    match onChannel w.state.slots c with
    | some (s, ch) =>
      w.withSlots (put w.state.slots { s with
        phase := .live { ch with credit := ch.credit + n.toNat } })
    | none => w
  | .underflow (some c) =>
    match onChannel w.state.slots c with
    | some (s, ch) =>
      if s.forsaken then w
      else (w.withSlots (put w.state.slots { s with phase := .live { ch with hold := true } })).tell
        (.underflow s.key)
    | none => w
  | .overflow c =>
    match onChannel w.state.slots c with
    | some _ => { w with state := { w.state with overflows := w.state.overflows + 1 } }
    | none => w
  | .killed c =>
    match onChannel w.state.slots c with
    | some (s, _) => w.gone s (.failed s.key killed)
    | none => w
  | .suspended c on =>
    match onChannel w.state.slots c with
    | some (s, ch) =>
      w.withSlots (put w.state.slots { s with phase := .live { ch with suspended := on } })
    | none => w
  | .underflow none | .started _ | .moved _ | .other _ | .reply _ | .error _ _ => w

/-- One event of the client. -/
def hear (w : Step lim) (ev : Client.Event StreamKey) : Step lim :=
  if w.state.over then w
  else match ev with
    | .authenticated _ | .ready _ => w
    | .reply e (.created c) => w.created e.key c
    | .reply e (.latency p) => { w.done e.key e.command with positions := w.positions ++ [(e.key, p)] }
    | .reply e _ => w.done e.key e.command
    | .error e code => w.refused e.key e.command code
    | .notice m => w.notice m
    | .failed reason =>
      if reason.reconnect ∧ w.state.slots.all (fun s => s.phase = .wanted) then
        { w with retry := true }
      else w.lose (reasonOf reason)

/-! ### Sending what is due -/

/-- Sends a request about a stream and puts the slots as they are after it. The client refuses
one only when too many are outstanding, so the server has stopped answering: then the device is
lost. -/
def ask (w : Step lim) (key : StreamKey) (r : Request) (slots : List Slot) : Step lim :=
  match w.state.client.request key r with
  | .ok sent => { w with
      state := { w.state with client := sent.state, slots }
      packets := w.packets.push (.control sent.entry.tag r)
      send := w.send ++ sent.bytes }
  | .error e => w.lose (toString e)

/-- Asks for the creation of a stream. If that is not possible, the stream has failed. -/
def create (w : Step lim) (s : Slot) : Step lim :=
  let r := Request.create (s.creation w.state.config)
  match w.state.client.request s.key r with
  | .ok sent => { w with
      state := { w.state with
        client := sent.state
        slots := put w.state.slots { s with phase := .creating s.paused } }
      packets := w.packets.push (.control sent.entry.tag r)
      send := w.send ++ sent.bytes }
  | .error e => w.gone s (.failed s.key (toString e))

/-- Deletes a stream. The slot of a forsaken one goes at once. -/
def delete (w : Step lim) (s : Slot) (ch : Channel) : Step lim :=
  w.ask s.key (.delete ch.number)
    (if s.forsaken then drop w.state.slots s.key else put w.state.slots { s with phase := .deleting })

/-- Sends the next of the merged requests of a stream, if none is outstanding: the flush, then
the cork, then the question for the position. -/
def control (w : Step lim) (s : Slot) (ch : Channel) : Step lim :=
  let after (ch : Channel) := put w.state.slots { s with phase := .live { ch with busy := true } }
  if ch.busy then w
  else if ch.flush then
    w.ask s.key (.flush ch.number)
      (after { ch with flush := false, written := false, hold := true })
  else if ch.corked ≠ s.paused then
    w.ask s.key (.cork ch.number s.paused) (after { ch with corked := s.paused })
  else if ch.measure then w.ask s.key (.latency ch.number) (after { ch with measure := false })
  else w

/-- Sends sound of a stream, packet by packet, while there is credit and the session gives
frames. Each packet is what one `take` of the session gave. `fuel` is `lim.audioQueue`: each
packet has a frame at least, and no more are queued. -/
def pump : Nat → Step lim → StreamKey → Step lim
  | 0, w, _ => w
  | fuel + 1, w, key =>
    match find w.state.slots key with
    | none => w
    | some s =>
      match s.phase with
      | .live ch =>
        if ch.flush ∨ s.forsaken ∨ freed w.state.session key ch = false then w
        else
          let r := w.state.session.event (.take key (budget lim ch))
          match r.pcm with
          | none => w
          | some p =>
            match w.state.client.audio ch.number p.bytes with
            | .error _ => w
            | .ok bytes =>
              let ch := { ch with
                credit := ch.credit - p.bytes.size, written := true, hold := false }
              pump fuel (r.actions.foldl pass { w with
                state := { w.state with
                  session := r.session
                  slots := put w.state.slots { s with phase := .live ch } }
                packets := w.packets.push (.audio ch.number p.bytes)
                send := w.send ++ bytes }) key
      | _ => w

/-- Ends a stream that drains, once the session has given its last frame and no request is
outstanding: a drain request if the server has sound of it, otherwise the deletion. -/
def finish (w : Step lim) (key : StreamKey) : Step lim :=
  match find w.state.slots key with
  | none => w
  | some s =>
    match s.phase with
    | .live ch =>
      if s.ending = .drain ∧ ch.busy = false ∧ ch.flush = false then
        if ch.written then
          w.ask key (.drain ch.number)
            (put w.state.slots { s with phase := .live { ch with busy := true } })
        else w.delete s ch
      else w
    | _ => w

/-- Sends what is due for one stream. -/
def serve (w : Step lim) (key : StreamKey) : Step lim :=
  match find w.state.slots key with
  | none => w
  | some s =>
    match s.phase with
    | .wanted =>
      if s.ending ≠ .no then w.gone s (.closed key)
      else if w.state.client.phase.isReady then w.create s
      else w
    | .live ch =>
      if s.ending = .now then w.delete s ch
      else ((w.control s ch).pump lim.audioQueue key).finish key
    | _ => w

/-- Sends what is due for every stream. -/
def settle (w : Step lim) : Step lim := (w.state.slots.map Slot.key).foldl serve w

end Step

namespace State

variable {lim : Limits}

/-- Opens the device: the state and the first bytes to send. Refuses a name with a NUL or of more
than 256 bytes. The streams get their own formats; the server converts. -/
def start (lim : Limits) (config : Config) (cookie : Cookie) : Result (State lim × ByteArray) :=
  match Request.ensure (Request.ValidName config.stream) "sound stream: name with a NUL or too long",
      Client.start lim config.client cookie with
  | .ok _, .ok (client, bytes) => .ok ({ client, session := .empty lim, config }, bytes)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- The key has a stream on the server that has not failed. -/
def holds (s : State lim) (key : StreamKey) : Bool :=
  match find s.slots key with
  | some x => !x.forsaken
  | none => false

/-- Takes an input in, before anything is sent. -/
def takeIn (s : State lim) : Input → Step lim
  | .request r =>
    let a := s.session.handle r
    a.actions.foldl Step.order
      { state := { s with session := a.session }, answer := a.answer, log := a.log.toList }
  | .receive bytes =>
    if s.over then { state := s }
    else
      let r := s.client.receive bytes
      r.events.toList.foldl Step.hear
        { state := { s with client := r.state }, heard := r.events.toList
          hello := r.send, send := r.send }
  | .disconnect =>
    let r := s.client.disconnect
    r.events.toList.foldl Step.hear
      { state := { s with client := r.state }, heard := r.events.toList }
  | .lose reason => Step.lose { state := s } reason
  | .expire key reason =>
    match find s.slots key with
    | none => { state := s }
    | some x =>
      match x.phase with
      | .wanted | .deleting => Step.gone { state := s } x (.failed key reason)
      | _ => Step.forsake { state := s } x reason
  | .reconnect cookie =>
    if s.over = false ∧ s.client.phase.isFailed then
      match Client.start lim s.config.client cookie with
      | .ok (client, bytes) => { state := { s with client }, hello := bytes, send := bytes }
      | .error e => Step.lose { state := s } (toString e)
    else { state := s }
  | .silent ev =>
    match ev.key? with
    | none => { state := s }
    | some key =>
      if s.holds key then { state := s }
      else
        let r := s.session.event ev
        { state := { s with session := r.session }, pcm := r.pcm, silent := r.actions
          log := r.log.toList }
  | .measure key =>
    match find s.slots key with
    | none => { state := s }
    | some x =>
      match x.phase with
      | .live ch => { state := { s with
          slots := put s.slots { x with phase := .live { ch with measure := true } } } }
      | _ => { state := s }
  | .release key =>
    match find s.slots key with
    | none => { state := s }
    | some x =>
      match x.phase with
      | .live ch => { state := { s with
          slots := put s.slots { x with phase := .live { ch with hold := false } } } }
      | _ => { state := s }

/-- What the queued sound of the streams waits for, where that needs a deadline. -/
def waiting (s : State lim) : List (StreamKey × Wait) :=
  s.slots.filterMap fun x => (x.waits s.session).map fun w => (x.key, w)

/-- One input: it is taken in, then what is due is sent. -/
def step (s : State lim) (i : Input) : Step lim := (s.takeIn i).settle

end State

/-! ## What a watcher of the socket knows -/

/-- One thing that passes on the socket, as far as streams are concerned. -/
inductive Happened where
  /-- The client said this about what the server sent. -/
  | heard (ev : Client.Event StreamKey)
  /-- This was sent to the server. -/
  | sent (p : Packet)

/-- The stream that has a channel now. -/
structure Tenant where
  /-- The stream the channel was created for. -/
  key : StreamKey
  /-- The sample spec in the creation reply. -/
  spec : SampleSpec
  /-- The bytes granted and not used. -/
  credit : Nat

/-- What is known about the channels and the sound sent. -/
structure Observer where
  /-- The stream on each open channel. -/
  tenant : UInt32 → Option Tenant := fun _ => none
  /-- All the sound sent for each stream. -/
  played : StreamKey → List UInt8 := fun _ => []

namespace Observer

/-- Puts a stream on a channel, or takes it off. -/
def set (o : Observer) (c : UInt32) (t : Option Tenant) : Observer :=
  { o with tenant := fun x => if x = c then t else o.tenant x }

/-- Learns from one thing on the socket. A creation reply opens a channel, with its first credit.
A `request` message adds credit. A kill, the deletion request, an error 5 for the stream, and the
end of the connection close it. Sound uses credit up. -/
def see (o : Observer) : Happened → Observer
  | .heard (.reply e (.created c)) => o.set c.channel (some ⟨e.key, c.spec, c.credit.toNat⟩)
  | .heard (.error e code) =>
    if code = ServerError.noEntity then
      { o with tenant := fun c => (o.tenant c).filter fun t => t.key != e.key }
    else o
  | .heard (.notice (.request c n)) =>
    o.set c ((o.tenant c).map fun t => { t with credit := t.credit + n.toNat })
  | .heard (.notice (.killed c)) => o.set c none
  | .heard (.failed _) => { o with tenant := fun _ => none }
  | .sent (.control _ (.delete c)) => o.set c none
  | .sent (.audio c data) =>
    match o.tenant c with
    | some t =>
      { tenant := (o.set c (some { t with credit := t.credit - data.size })).tenant
        played := fun k => o.played k ++ if k = t.key then data.data.toList else [] }
    | none => o
  | _ => o

/-- What is known after all of this. -/
def watch (l : List Happened) : Observer := l.foldl see {}

end Observer

/-- The channel a request names. -/
def _root_.LeanGtk.Pulse.Wire.Request.channel? : Request → Option UInt32
  | .delete c | .cork c _ | .flush c | .drain c | .latency c => some c
  | .auth _ | .setClientName _ | .create _ => none

/-- What may be sent when this much is known: the creation of a stream, any other request only for
an open channel, and sound only for an open channel, in whole frames of the format the server
confirmed, at most 64 KiB, at most `lim.audioReply` and at most the credit. -/
def Observer.Allows (lim : Limits) (o : Observer) : Packet → Prop
  | .control _ r => (∃ s, r = .create s) ∨ ∃ c t, r.channel? = some c ∧ o.tenant c = some t
  | .audio c data => ∃ t spec, o.tenant c = some t ∧ t.spec = wireSpec spec ∧
      spec.WholeFrames data.size ∧ 0 < data.size ∧ data.size ≤ 65536 ∧
      data.size ≤ lim.audioReply ∧ data.size ≤ t.credit

/-- The request of the app in an input. -/
def Input.request? : Input → Option Audio.Request
  | .request r => some r
  | _ => none

/-- A machine with the record of its past, for the statements. Nothing that runs keeps one. -/
structure History (lim : Limits) where
  /-- The machine now. -/
  state : State lim
  /-- All that passed on the socket about streams, in order. -/
  happened : List Happened := []
  /-- For each stream, the bytes the silent device got. -/
  hushed : StreamKey → List UInt8 := fun _ => []

namespace History

variable {lim : Limits}

/-- One input. What the client said comes before what was sent. -/
def step (h : History lim) (i : Input) : History lim where
  state := (h.state.step i).state
  happened := h.happened ++ (h.state.step i).heard.map .heard ++
    (h.state.step i).packets.toList.map .sent
  hushed := fun k => h.hushed k ++
    match i with
    | .silent ev => if ev.key? = some k then Audio.Session.bytesOf (h.state.step i).pcm else []
    | _ => []

/-- Several inputs, in order. -/
def run (h : History lim) (is : List Input) : History lim := is.foldl step h

end History

/-! ## The table -/

section Table

/-- A found slot is in the table and has the key. -/
theorem find_some {l : List Slot} {k : StreamKey} {s : Slot} (h : find l k = some s) :
    s ∈ l ∧ s.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Without a slot no key matches. -/
theorem find_none {l : List Slot} {k : StreamKey} (h : find l k = none) : ∀ s ∈ l, s.key ≠ k := by
  intro s hs e
  simpa [e] using List.find?_eq_none.mp h s hs

/-- A slot found by its channel is live there. -/
theorem onChannel_some {l : List Slot} {c : UInt32} {s : Slot} {ch : Channel}
    (h : onChannel l c = some (s, ch)) : s ∈ l ∧ s.phase = .live ch ∧ ch.number = c := by
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i ch' hp
    split at h
    · cases h; exact ⟨hx, hp, ‹_›⟩
    · cases h
  · cases h

/-- No slot is live on a channel that is not found. -/
theorem onChannel_none {l : List Slot} {c : UInt32} (h : onChannel l c = none) :
    ∀ s ∈ l, ∀ ch, s.phase = .live ch → ch.number ≠ c := by
  intro s hs ch hp e
  have := List.findSome?_eq_none_iff.mp h s hs
  simp [hp, e] at this

/-- Replacing a slot keeps the keys. -/
theorem keys_put (l : List Slot) (s : Slot) : (put l s).map Slot.key = l.map Slot.key := by
  unfold put
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  split
  · exact Eq.symm ‹_›
  · rfl

/-- What is in the table after a replacement. -/
theorem mem_put {l : List Slot} {s x : Slot} (h : x ∈ put l s) :
    x = s ∨ (x ∈ l ∧ x.key ≠ s.key) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  split
  · exact .inl rfl
  · exact .inr ⟨hy, ‹_›⟩

/-- What is in the table after a removal. -/
theorem mem_drop {l : List Slot} {k : StreamKey} {x : Slot} (h : x ∈ drop l k) :
    x ∈ l ∧ x.key ≠ k := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, by simpa using h2⟩

/-- With distinct keys a slot is known by its key. -/
theorem eq_of_key {l : List Slot} (hn : (l.map Slot.key).Nodup) {a b : Slot} (ha : a ∈ l)
    (hb : b ∈ l) (h : a.key = b.key) : a = b := by
  induction l with
  | nil => cases ha
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', h.symm⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', h⟩) hn.1
    · exact ih hn.2 ha' hb'

/-- The wishes of the session change neither the names of a slot nor what the server knows. -/
theorem wish_same (s : Slot) (a : Action) : (s.wish a).key = s.key ∧ (s.wish a).spec = s.spec ∧
    (s.wish a).forsaken = s.forsaken ∧ ∀ ch, (s.wish a).phase = .live ch →
      ∃ ch', s.phase = .live ch' ∧ ch'.number = ch.number ∧ ch'.credit = ch.credit := by
  cases a with
  | flush k =>
    simp only [Slot.wish]
    split
    · rename_i ch' hp
      exact ⟨rfl, rfl, rfl, fun ch h => by cases h; exact ⟨ch', hp, rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, fun ch h => ⟨ch, h, rfl, rfl⟩⟩
  | drain k =>
    simp only [Slot.wish]
    split <;> exact ⟨rfl, rfl, rfl, fun ch h => ⟨ch, h, rfl, rfl⟩⟩
  | _ => exact ⟨rfl, rfl, rfl, fun ch h => ⟨ch, h, rfl, rfl⟩⟩

end Table

/-! ## The session behind the machine -/

section Behind

variable {lim : Limits}

/-- An operation changes no format. -/
theorem follows_spec {st st' : Audio.Stream lim} {ops : List Audio.Stream.Op} {out : List UInt8}
    (f : Audio.Session.Follows st ops st' out) : st'.deviceSpec = st.deviceSpec := by
  obtain ⟨h1, -⟩ := f { stream := st } rfl
  obtain ⟨a, b, -⟩ := Audio.Stream.History.run_config { stream := st } ops
  rw [h1] at a b
  unfold Audio.Stream.deviceSpec
  rw [a, b]

/-- After an event every entry has the format it had. -/
theorem event_spec (s : Audio.Session lim) (ev : Audio.Event) {x : Audio.Session.Entry lim}
    (hx : x ∈ (s.event ev).session.entries) :
    ∃ e ∈ s.entries, e.key = x.key ∧ x.stream.deviceSpec = e.stream.deviceSpec := by
  rcases s.step_entry (.device ev) x hx with ⟨e, he, _, hk, f⟩ | ⟨_, _, _, h, _⟩
  · exact ⟨e, he, hk, follows_spec f⟩
  · cases h

/-- Events for one stream other than `take` and `demand` give no frames. -/
theorem event_pcm (s : Audio.Session lim) {ev : Audio.Event}
    (h1 : ∀ k c, ev ≠ .take k c) (h2 : ∀ k n, ev ≠ .demand k n) :
    Audio.Session.bytesOf (s.event ev).pcm = [] := by
  rcases s.event_cases ev with ⟨r, rfl, h⟩ | ⟨k, _, _, h⟩ | ⟨e, he, _, hc, h⟩ <;> rw [h]
  · rfl
  · rfl
  · have fail : ∀ r, (e.fail r).pcm = none := by
      intro r; unfold Audio.Session.Entry.fail; split <;> rfl
    show Audio.Session.bytesOf (e.device ev).pcm = []
    cases ev with
    | take k c => exact absurd rfl (h1 k c)
    | demand k n => exact absurd rfl (h2 k n)
    | started k => rfl
    | underflow k => rfl
    | failed k r => simp only [Audio.Session.Entry.device, fail]; rfl
    | lost r => simp only [Audio.Session.Entry.device, fail]; rfl
    | closed k => simp only [Audio.Session.Entry.device, fail]; rfl

/-- What a take gives: the frames of the stream with the key, in its format. -/
theorem take_pcm (s : Audio.Session lim) {k c : Nat} {p : Audio.Pcm}
    (h : (s.event (.take k c)).pcm = some p) :
    ∃ e ∈ s.entries, e.key = k ∧ e.stream.deviceSpec.WholeFrames p.bytes.size ∧
      p.bytes.size ≤ c := by
  rcases s.event_cases (.take k c) with ⟨r, hr, _⟩ | ⟨k', _, _, h3⟩ | ⟨e, he, hk, hc, h3⟩
  · cases hr
  · rw [h3] at h; cases h
  · rw [h3] at h
    have : p = (e.stream.take c).1 := (Option.some.inj h).symm
    subst this
    exact ⟨e, he, (Option.some.inj hk).symm, e.stream.whole_take c, e.stream.size_take_le c⟩

/-- A request opens no stream but the one that gets the next key; its description names the
format of its entry. -/
theorem handle_actions (s : Audio.Session lim) (r : Audio.Request) :
    (∀ a ∈ (s.handle r).actions, ∀ k i f l c, a ≠ .open k i f l c) ∨
      ∃ e : Audio.Session.Entry lim, e.key = s.nextKey ∧ e ∈ (s.handle r).session.entries ∧
        (s.handle r).session.nextKey = s.nextKey + 1 ∧
        (s.handle r).actions = Audio.Session.describe e := by
  rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
  · left
    rw [h3]
    cases r with
    | start a b c => exact absurd rfl (h2 a b c)
    | _ => exact fun a ha => nomatch ha
  · rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, h6, _, h7, _, _, _, _, h8, _⟩
    · left; rw [h3, h4]; exact fun a ha => nomatch ha
    · right
      rw [h3]
      exact ⟨_, rfl, by rw [h6]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), h7, h8⟩
  · left
    rw [h3]
    show ∀ a ∈ (e.request (s.leaving.contains e.key) r).actions, _
    have ready : ∀ (st : Audio.Stream lim), ∀ a ∈ Audio.Session.readyFor e.key st,
        ∀ k i f l c, a ≠ Action.open k i f l c := by
      intro st a ha
      unfold Audio.Session.readyFor at ha
      split at ha
      · rw [List.mem_singleton.mp ha]; exact fun _ _ _ _ _ => nofun
      · cases ha
    intro a ha
    cases r with
    | start => cases ha
    | query => cases ha
    | gain => cases ha
    | write i b =>
      simp only [Audio.Session.Entry.request] at ha
      split at ha
      · exact ready _ a ha
      · cases ha
    | pause i p =>
      simp only [Audio.Session.Entry.request] at ha
      split at ha
      · cases ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact fun _ _ _ _ _ => nofun
        · exact ready _ a ha
    | flush i =>
      simp only [Audio.Session.Entry.request] at ha
      repeat' split at ha
      all_goals first | cases ha; done | (rw [List.mem_singleton.mp ha]; exact fun _ _ _ _ _ => nofun)
    | stop i d =>
      simp only [Audio.Session.Entry.request] at ha
      repeat' split at ha
      all_goals first | cases ha; done | (rw [List.mem_singleton.mp ha]; exact fun _ _ _ _ _ => nofun)

end Behind

/-! ## The machine and the watcher agree -/

/-- What holds between the machine, what a watcher knows, the bytes the silent device got and the
requests of the app. -/
structure Good (o : Observer) (hushed : StreamKey → List UInt8) (asked : List Audio.Request)
    {lim : Limits} (s : State lim) : Prop where
  /-- Each key has at most one slot. -/
  keys : (s.slots.map Slot.key).Nodup
  /-- An open channel is open to the watcher too, for the same stream, with the same credit and,
  unless the stream has failed, the format asked for. -/
  live : ∀ x ∈ s.slots, ∀ ch, x.phase = .live ch → ∃ t, o.tenant ch.number = some t ∧
    t.key = x.key ∧ t.credit = ch.credit ∧ (x.forsaken = false → t.spec = wireSpec x.spec)
  /-- The session has a past in which the app asked what it asked, and in which it handed out
  first what was sent to the server and then what the silent device got. -/
  past : ∃ is : List Audio.Input,
    let h := Audio.Session.History.run { session := .empty lim } is
    h.session = s.session ∧ is.filterMap (fun | .request r => some r | .device _ => none) = asked ∧
      ∀ k, h.sent k = o.played k ++ hushed k
  /-- A lost device has no streams. -/
  ended : s.over = true → s.slots = []
  /-- The keys were given out by the session. -/
  given : ∀ x ∈ s.slots, x.key < s.session.nextKey
  /-- The silent device got nothing of a stream that is on the server, and its slot has the
  format of the session's frames. -/
  mine : ∀ x ∈ s.slots, x.forsaken = false → hushed x.key = [] ∧
    ∀ e ∈ s.session.entries, e.key = x.key → e.stream.deviceSpec = x.spec

namespace Good

variable {lim : Limits} {o : Observer} {hushed : StreamKey → List UInt8}
  {asked : List Audio.Request} {s : State lim}

/-- Only the session and the slots matter. -/
theorem congr {t : State lim} (g : Good o hushed asked s) (h1 : t.session = s.session)
    (h2 : t.slots = s.slots) (h3 : t.over = s.over) : Good o hushed asked t := by
  obtain ⟨a, b, c, d, e, f⟩ := g
  constructor <;> simp only [h1, h2, h3] <;> assumption

/-- The watcher learns something and the slots change: enough for the slots after it. -/
theorem change (g : Good o hushed asked s) {o' : Observer} {l : List Slot}
    (hp : o'.played = o.played) (hk : (l.map Slot.key).Nodup) (hn : s.slots = [] → l = [])
    (hl : ∀ x ∈ l, ∀ ch, x.phase = .live ch → ∃ t, o'.tenant ch.number = some t ∧
      t.key = x.key ∧ t.credit = ch.credit ∧ (x.forsaken = false → t.spec = wireSpec x.spec))
    (hs : ∀ y ∈ l, ∃ x ∈ s.slots, y.key = x.key ∧ y.spec = x.spec ∧
      (y.forsaken = false → x.forsaken = false)) :
    Good o' hushed asked { s with slots := l } where
  keys := hk
  live := hl
  past := by rw [hp]; exact g.past
  ended := fun h => hn (g.ended h)
  given := by
    intro y hy
    obtain ⟨x, hx, h1, -⟩ := hs y hy
    rw [h1]; exact g.given x hx
  mine := by
    intro y hy hf
    obtain ⟨x, hx, h1, h2, h3⟩ := hs y hy
    rw [h1, h2]; exact g.mine x hx (h3 hf)

/-- The watcher learns something that concerns no open channel. -/
theorem learn (g : Good o hushed asked s) {o' : Observer} (hp : o'.played = o.played)
    (hl : ∀ x ∈ s.slots, ∀ ch, x.phase = .live ch → o'.tenant ch.number = o.tenant ch.number) :
    Good o' hushed asked s :=
  g.change hp g.keys id (fun x hx ch h => by rw [hl x hx ch h]; exact g.live x hx ch h)
    fun x hx => ⟨x, hx, rfl, rfl, id⟩

/-- One slot is replaced; what the server knows about it is the same. -/
theorem put (g : Good o hushed asked s) {x y : Slot} (hx : x ∈ s.slots) (hk : y.key = x.key)
    (hs : y.spec = x.spec) (hf : y.forsaken = false → x.forsaken = false)
    (hl : ∀ ch, y.phase = .live ch → ∃ t, o.tenant ch.number = some t ∧
      t.key = y.key ∧ t.credit = ch.credit ∧ (y.forsaken = false → t.spec = wireSpec y.spec)) :
    Good o hushed asked { s with slots := Playback.put s.slots y } where
  keys := by show ((Playback.put _ _).map _).Nodup; rw [keys_put]; exact g.keys
  live := by
    intro z hz ch hp
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · exact hl ch hp
    · exact g.live z hz ch hp
  past := g.past
  ended := fun h => by show Playback.put s.slots y = []; rw [g.ended h]; rfl
  given := by
    intro z hz
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · rw [hk]; exact g.given x hx
    · exact g.given z hz
  mine := by
    intro z hz hzf
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · rw [hk, hs]; exact g.mine x hx (hf hzf)
    · exact g.mine z hz hzf

/-- One slot is replaced; its channel keeps number and credit. -/
theorem put_same (g : Good o hushed asked s) {x y : Slot} (hx : x ∈ s.slots) (hk : y.key = x.key)
    (hs : y.spec = x.spec) (hf : y.forsaken = false → x.forsaken = false)
    (hl : ∀ ch, y.phase = .live ch → ∃ ch', x.phase = .live ch' ∧ ch'.number = ch.number ∧
      ch'.credit = ch.credit) :
    Good o hushed asked { s with slots := Playback.put s.slots y } := by
  refine g.put hx hk hs hf fun ch hp => ?_
  obtain ⟨ch', h1, h2, h3⟩ := hl ch hp
  obtain ⟨t, h4, h5, h6, h7⟩ := g.live x hx ch' h1
  exact ⟨t, h2 ▸ h4, h5.trans hk.symm, h6.trans h3, fun h => by rw [hs]; exact h7 (hf h)⟩

/-- Fewer slots are no harm. -/
theorem fewer (g : Good o hushed asked s) {l : List Slot} (h : l.Sublist s.slots) :
    Good o hushed asked { s with slots := l } where
  keys := (h.map _).nodup g.keys
  live := fun x hx => g.live x (h.subset hx)
  past := g.past
  ended := fun e => List.sublist_nil.mp (g.ended e ▸ h)
  given := fun x hx => g.given x (h.subset hx)
  mine := fun x hx => g.mine x (h.subset hx)

/-- An event of the session that hands out nothing. -/
theorem event (g : Good o hushed asked s) {ev : Audio.Event} (h1 : ∀ k c, ev ≠ .take k c)
    (h2 : ∀ k n, ev ≠ .demand k n) :
    Good o hushed asked { s with session := (s.session.event ev).session } where
  keys := g.keys
  live := g.live
  past := by
    obtain ⟨is, h3, h4, h5⟩ := g.past
    refine ⟨is ++ [.device ev], ?_⟩
    dsimp only at h3 h5 ⊢
    unfold Audio.Session.History.run at h3 h5 ⊢
    rw [List.foldl_append]
    generalize is.foldl _ _ = h at h3 h5 ⊢
    refine ⟨by show (h.session.event ev).session = _; rw [h3], by simp [h4], fun k => ?_⟩
    show h.sent k ++ (if _ then Audio.Session.bytesOf (h.session.event ev).pcm else []) = _
    rw [event_pcm _ h1 h2, ite_self, List.append_nil]
    exact h5 k
  ended := g.ended
  given := fun x hx => Nat.lt_of_lt_of_le (g.given x hx) (s.session.step_nextKey (.device ev))
  mine := by
    intro x hx hf
    obtain ⟨h3, h4⟩ := g.mine x hx hf
    refine ⟨h3, fun e he hk => ?_⟩
    obtain ⟨e', he', hk', hs⟩ := event_spec _ _ he
    rw [hs]; exact h4 e' he' (hk'.trans hk)

/-- Two slots on one channel are one slot. -/
theorem same_channel (g : Good o hushed asked s) {x y : Slot} (hx : x ∈ s.slots)
    (hy : y ∈ s.slots) {a b : Channel} (ha : x.phase = .live a) (hb : y.phase = .live b)
    (h : a.number = b.number) : x.key = y.key := by
  obtain ⟨t, h1, h2, -⟩ := g.live x hx a ha
  obtain ⟨u, h3, h4, -⟩ := g.live y hy b hb
  rw [h, h3] at h1
  cases h1
  exact h2.symm.trans h4

end Good

namespace Step

variable {lim : Limits}

/-- What a part of a step leaves alone: the answer, the frames for the silent device, what was
heard and the handshake. -/
def Kept (w v : Step lim) : Prop :=
  v.answer = w.answer ∧ v.pcm = w.pcm ∧ v.heard = w.heard ∧ v.hello = w.hello

/-- A part of a step that sends nothing. -/
def Quiet (w v : Step lim) : Prop := Kept w v ∧ v.packets = w.packets ∧ v.send = w.send

/-- Nothing changed. -/
theorem Kept.refl (w : Step lim) : Kept w w := ⟨rfl, rfl, rfl, rfl⟩

/-- One after the other. -/
theorem Kept.trans {u v w : Step lim} (a : Kept u v) (b : Kept v w) : Kept u w :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

/-- Nothing changed. -/
theorem Quiet.refl (w : Step lim) : Quiet w w := ⟨.refl w, rfl, rfl⟩

/-- One after the other. -/
theorem Quiet.trans {u v w : Step lim} (a : Quiet u v) (b : Quiet v w) : Quiet u w :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

/-- A run of quiet steps is quiet. -/
theorem Quiet.fold {α : Type} {f : Step lim → α → Step lim} (h : ∀ w a, Quiet w (f w a))
    (l : List α) (w : Step lim) : Quiet w (l.foldl f w) := by
  induction l generalizing w with
  | nil => exact .refl w
  | cons a l ih => exact (h w a).trans (ih _)

/-- Sends nothing: another table. -/
theorem quiet_slots (w : Step lim) (l : List Slot) : Quiet w (w.withSlots l) :=
  ⟨.refl w, rfl, rfl⟩

/-- Sends nothing: one action of the session. -/
theorem quiet_pass (w : Step lim) (a : Action) : Quiet w (w.pass a) := by
  unfold pass
  split
  · split <;> exact ⟨.refl w, rfl, rfl⟩
  · exact ⟨.refl w, rfl, rfl⟩

/-- Sends nothing: one order of the session. -/
theorem quiet_order (w : Step lim) (a : Action) : Quiet w (w.order a) := by
  unfold order
  split
  · split <;> exact ⟨.refl w, rfl, rfl⟩
  · exact w.quiet_pass a

/-- Sends nothing: telling the session an event. -/
theorem quiet_tell (w : Step lim) (ev : Audio.Event) : Quiet w (w.tell ev) :=
  Quiet.trans (v := { w with
      state := { w.state with session := (w.state.session.event ev).session }
      log := w.log ++ (w.state.session.event ev).log.toList })
    ⟨.refl w, rfl, rfl⟩ (.fold quiet_pass _ _)

/-- Sends nothing: losing the device. -/
theorem quiet_lose (w : Step lim) (r : String) : Quiet w (w.lose r) := by
  unfold lose; split <;> exact ⟨.refl w, rfl, rfl⟩

/-- Sends nothing: the end of a stream. -/
theorem quiet_gone (w : Step lim) (s : Slot) (ev : Audio.Event) : Quiet w (w.gone s ev) := by
  unfold gone
  dsimp only
  split
  · exact w.quiet_slots _
  · exact (w.quiet_slots _).trans (quiet_tell _ _)

/-- Sends nothing: giving a stream up. -/
theorem quiet_forsake (w : Step lim) (s : Slot) (r : String) : Quiet w (w.forsake s r) := by
  unfold forsake
  split
  · exact .refl w
  · exact (w.quiet_slots _).trans (quiet_tell _ _)

/-- Sends nothing: a creation reply. -/
theorem quiet_created (w : Step lim) (k : StreamKey) (c : CreatedStream) :
    Quiet w (w.created k c) := by
  unfold created
  split
  · split
    · dsimp only
      split
      · split
        · exact w.quiet_slots _
        · exact (w.quiet_slots _).trans (quiet_tell _ _)
      · exact (w.quiet_slots _).trans (quiet_forsake _ _ _)
    · exact w.quiet_lose _
  · exact w.quiet_lose _

/-- Sends nothing: the answer to another request. -/
theorem quiet_done (w : Step lim) (k : StreamKey) (c : Request.Command) : Quiet w (w.done k c) := by
  unfold done
  repeat' split
  all_goals first | exact .refl w | exact w.quiet_slots _ | exact w.quiet_gone _ _

/-- Sends nothing: an error of the server. -/
theorem quiet_refused (w : Step lim) (k : StreamKey) (c : Request.Command) (code : UInt32) :
    Quiet w (w.refused k c code) := by
  unfold refused
  repeat' split
  all_goals first | exact .refl w | exact w.quiet_gone _ _ | exact w.quiet_forsake _ _

/-- Sends nothing: an unsolicited message. -/
theorem quiet_notice (w : Step lim) (m : ServerMessage) : Quiet w (w.notice m) := by
  unfold notice
  repeat' split
  all_goals first
    | exact .refl w | exact w.quiet_slots _ | exact w.quiet_gone _ _
    | exact (w.quiet_slots _).trans (quiet_tell _ _)
    | exact ⟨.refl w, rfl, rfl⟩

/-- Taking in what the client says sends nothing. -/
theorem quiet_hear (w : Step lim) (ev : Client.Event StreamKey) : Quiet w (w.hear ev) := by
  unfold hear
  split
  · exact .refl w
  · split
    · exact .refl w
    · exact .refl w
    · exact w.quiet_created _ _
    · exact Quiet.trans (w.quiet_done _ _) ⟨.refl _, rfl, rfl⟩
    · exact w.quiet_done _ _
    · exact w.quiet_refused _ _ _
    · exact w.quiet_notice _
    · split
      · exact ⟨.refl w, rfl, rfl⟩
      · exact w.quiet_lose _

variable {o : Observer} {hushed : StreamKey → List UInt8} {asked : List Audio.Request}
  {w : Step lim}

/-- What the machine knows stays right over one action of the session. -/
theorem good_pass (g : Good o hushed asked w.state) (a : Action) :
    Good o hushed asked (w.pass a).state := by
  unfold pass
  split
  · rename_i s h
    split
    · exact g
    · obtain ⟨h1, h2, h3, h4⟩ := wish_same s a
      exact g.put_same (find_some h).1 h1 h2 (fun h => h3 ▸ h) h4
  · exact g

/-- What the machine knows stays right over the actions of the session. -/
theorem good_passes (g : Good o hushed asked w.state) (l : List Action) :
    Good o hushed asked (l.foldl pass w).state := by
  induction l generalizing w with
  | nil => exact g
  | cons a l ih => exact ih (good_pass g a)

/-- What the machine knows stays right over telling the session an event. -/
theorem good_tell (g : Good o hushed asked w.state) {ev : Audio.Event}
    (h1 : ∀ k c, ev ≠ .take k c) (h2 : ∀ k n, ev ≠ .demand k n) :
    Good o hushed asked (w.tell ev).state := good_passes (g.event h1 h2) _

/-- After the loss nothing the watcher knows about channels matters. -/
theorem good_lose (g : Good o hushed asked w.state) {o' : Observer} (hp : o'.played = o.played)
    (r : String) : Good o' hushed asked (w.lose r).state := by
  unfold lose
  split
  · rename_i h
    refine g.learn hp fun x hx => ?_
    rw [g.ended h] at hx; cases hx
  · have h := (g.event (ev := .lost r) (fun _ _ => nofun) (fun _ _ => nofun)).change
      (o' := o') (l := []) hp List.nodup_nil (fun _ => rfl) (fun x hx => nomatch hx)
      fun x hx => nomatch hx
    exact ⟨h.keys, h.live, h.past, fun _ => rfl, h.given, h.mine⟩

/-- The slot that is taken out may be the one the watcher has just lost. -/
theorem good_gone (g : Good o hushed asked w.state) {o' : Observer} (hp : o'.played = o.played)
    {s : Slot} (hl : ∀ x ∈ w.state.slots, x.key ≠ s.key → ∀ ch, x.phase = .live ch →
      o'.tenant ch.number = o.tenant ch.number) {ev : Audio.Event}
    (h1 : ∀ k c, ev ≠ .take k c) (h2 : ∀ k n, ev ≠ .demand k n) :
    Good o' hushed asked (w.gone s ev).state := by
  have h : Good o' hushed asked (w.withSlots (drop w.state.slots s.key)).state := by
    refine (g.fewer (List.filter_sublist (p := fun x => x.key != s.key))).learn hp ?_
    intro x hx
    obtain ⟨a, b⟩ := mem_drop hx
    exact hl x a b
  unfold gone
  dsimp only
  split
  · exact h
  · exact good_tell h h1 h2

/-- What the machine knows stays right over giving a stream up. -/
theorem good_forsake (g : Good o hushed asked w.state) {s : Slot} (hs : s ∈ w.state.slots)
    (r : String) : Good o hushed asked (w.forsake s r).state := by
  unfold forsake
  split
  · exact g
  · exact good_tell (g.put_same (y := { s with forsaken := true, ending := .now }) hs rfl rfl
      (fun h => by cases h) fun ch h => ⟨ch, h, rfl, rfl⟩) (fun _ _ => nofun) (fun _ _ => nofun)

/-- The slot that was put in is there. -/
theorem mem_put_self {l : List Slot} {x y : Slot} (hx : x ∈ l) (h : y.key = x.key) :
    y ∈ put l y :=
  List.mem_map.mpr ⟨x, hx, by simp only [h, ↓reduceIte]⟩

/-- What the machine knows stays right over a creation reply. -/
theorem good_created (g : Good o hushed asked w.state) (k : StreamKey) (c : CreatedStream) :
    Good (o.set c.channel (some ⟨k, c.spec, c.credit.toNat⟩)) hushed asked
      (w.created k c).state := by
  unfold created
  split
  · rename_i s h1 h2
    obtain ⟨hs, rfl⟩ := find_some h2
    split
    · rename_i corked hp
      -- The channel is new, so the others keep theirs.
      have base : ∀ f : Bool, (s.forsaken = false → f = false → c.spec = wireSpec s.spec) →
          (f = false → s.forsaken = false) → ∀ e, 
          Good (o.set c.channel (some ⟨s.key, c.spec, c.credit.toNat⟩)) hushed asked
            { w.state with slots := put w.state.slots { s with
                forsaken := f, ending := e
                phase := .live { number := c.channel, credit := c.credit.toNat, corked } } } := by
        intro f hf hf' e
        refine g.change rfl (by rw [keys_put]; exact g.keys) (fun h => by rw [h]; rfl) ?_ ?_
        · intro x hx ch hc
          rcases mem_put hx with rfl | ⟨hx, _⟩
          · cases hc
            exact ⟨⟨s.key, c.spec, c.credit.toNat⟩, by simp [Observer.set], rfl, rfl,
              fun h => hf (hf' h) h⟩
          · have := onChannel_none h1 x hx ch hc
            simp only [Observer.set, this, ↓reduceIte]
            exact g.live x hx ch hc
        · intro x hx
          rcases mem_put hx with rfl | ⟨hx, _⟩
          · exact ⟨s, hs, rfl, rfl, hf'⟩
          · exact ⟨x, hx, rfl, rfl, id⟩
      dsimp only
      split
      · rename_i heq
        have b := base s.forsaken (fun _ _ => heq) id s.ending
        split
        · exact b
        · exact good_tell b (fun _ _ => nofun) (fun _ _ => nofun)
      · unfold forsake
        split
        · rename_i hf
          exact base s.forsaken (fun h => by rw [show s.forsaken = true from hf] at h; cases h)
            id s.ending
        · refine good_tell ?_ (fun _ _ => nofun) (fun _ _ => nofun)
          have b := base true (fun _ h => nomatch h) (fun h => nomatch h) .now
          refine b.congr rfl ?_ rfl
          simp only [withSlots, put, List.map_map]
          apply List.map_congr_left
          intro x _
          simp only [Function.comp]
          by_cases hx : x.key = s.key <;> simp [hx]
    · exact good_lose g (by rfl) _
  · exact good_lose g (by rfl) _

/-- What the machine knows stays right over the answer to another request. -/
theorem good_done (g : Good o hushed asked w.state) (k : StreamKey) (c : Request.Command) :
    Good o hushed asked (w.done k c).state := by
  unfold done
  split
  · exact g
  · rename_i s h
    split
    · rename_i ch hp
      exact g.put_same (find_some h).1 rfl rfl id
        fun ch' h => by cases h; exact ⟨ch, hp, rfl, rfl⟩
    · split
      · exact good_gone g rfl (fun _ _ _ _ _ => rfl) (fun _ _ => nofun) (fun _ _ => nofun)
      · exact g
    · exact g

/-- What the machine knows stays right over an error of the server. -/
theorem good_refused (g : Good o hushed asked w.state) (k : StreamKey) (c : Request.Command)
    (code : UInt32) :
    Good (if code = ServerError.noEntity then
        { o with tenant := fun c => (o.tenant c).filter fun t => t.key != k } else o)
      hushed asked (w.refused k c code).state := by
  -- Streams with other keys keep their channels.
  have other : ∀ x ∈ w.state.slots, x.key ≠ k → ∀ ch, x.phase = .live ch →
      (if code = ServerError.noEntity then
        { o with tenant := fun c => (o.tenant c).filter fun t => t.key != k } else o).tenant
          ch.number = o.tenant ch.number := by
    intro x hx hk ch hp
    split
    · obtain ⟨t, h1, h2, -⟩ := g.live x hx ch hp
      show (o.tenant ch.number).filter _ = _
      rw [h1]
      have : t.key ≠ k := h2 ▸ hk
      simp [Option.filter, this]
    · rfl
  have played : (if code = ServerError.noEntity then
      { o with tenant := fun c => (o.tenant c).filter fun t => t.key != k } else o).played =
        o.played := by split <;> rfl
  have same : code ≠ ServerError.noEntity → (if code = ServerError.noEntity then
      { o with tenant := fun c => (o.tenant c).filter fun t => t.key != k } else o) = o := by
    intro h; simp only [h, ↓reduceIte]
  generalize (if code = ServerError.noEntity then
      { o with tenant := fun c => (o.tenant c).filter fun t => t.key != k } else o) = o'
    at other played same ⊢
  have idle (h : ∀ x ∈ w.state.slots, x.key = k → ∀ ch, x.phase ≠ .live ch) :
      Good o' hushed asked w.state := g.learn played fun x hx ch hp =>
    other x hx (fun hk => h x hx hk ch hp) ch hp
  unfold refused
  split
  · rename_i h
    exact idle fun x hx hk => absurd hk (find_none h x hx)
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    have only : ∀ x ∈ w.state.slots, x.key = s.key → x = s := fun x hx hk => eq_of_key g.keys hx hs hk
    split
    · rename_i hp
      exact idle fun x hx hk ch hc => by rw [only x hx hk, hp] at hc; cases hc
    · exact good_gone g played other (fun _ _ => nofun) (fun _ _ => nofun)
    · split
      · exact good_gone g played other (fun _ _ => nofun) (fun _ _ => nofun)
      · rename_i h5
        rw [same h5]
        exact good_forsake g hs _
    · rename_i hp
      split
      · refine good_gone g played other ?_ ?_ <;> (intro _ _; split <;> nofun)
      · exact idle fun x hx hk ch hc => by rw [only x hx hk, hp] at hc; cases hc

/-- What the machine knows stays right over an unsolicited message. -/
theorem good_notice (g : Good o hushed asked w.state) (m : ServerMessage) :
    Good (o.see (.heard (.notice m))) hushed asked (w.notice m).state := by
  -- A channel that no slot is on may change hands.
  have idle (c : UInt32) (t : Option Tenant) (h : onChannel w.state.slots c = none) :
      Good (o.set c t) hushed asked w.state := g.learn rfl fun x hx ch hp => by
    simp [Observer.set, onChannel_none h x hx ch hp]
  have other {c : UInt32} {s : Slot} {ch : Channel} (h : onChannel w.state.slots c = some (s, ch))
      (t : Option Tenant) : ∀ x ∈ w.state.slots, x.key ≠ s.key → ∀ ch', x.phase = .live ch' →
        (o.set c t).tenant ch'.number = o.tenant ch'.number := by
    intro x hx hk ch' hp
    obtain ⟨h1, h2, h3⟩ := onChannel_some h
    have : ch'.number ≠ c := fun e => hk (g.same_channel hx h1 hp h2 (e.trans h3.symm))
    simp [Observer.set, this]
  cases m with
  | request c n =>
    simp only [notice, Observer.see]
    split
    · rename_i s ch h
      obtain ⟨h1, h2, h3⟩ := onChannel_some h
      refine g.change rfl (by rw [keys_put]; exact g.keys) (fun h => by rw [h]; rfl) ?_ ?_
      · intro x hx ch' hp
        rcases mem_put hx with rfl | ⟨hx, hk⟩
        · cases hp
          obtain ⟨t, h4, h5, h6, h7⟩ := g.live s h1 ch h2
          rw [h3] at h4
          exact ⟨{ t with credit := t.credit + n.toNat }, by simp [Observer.set, h3, h4], h5,
            by show t.credit + _ = _; rw [h6], h7⟩
        · rw [other h _ x hx hk ch' hp]; exact g.live x hx ch' hp
      · intro x hx
        rcases mem_put hx with rfl | ⟨hx, _⟩
        · exact ⟨s, h1, rfl, rfl, id⟩
        · exact ⟨x, hx, rfl, rfl, id⟩
    · exact idle c _ ‹_›
  | killed c =>
    simp only [notice, Observer.see]
    split
    · exact good_gone g (by rfl) (other ‹_› _) (fun _ _ => nofun) (fun _ _ => nofun)
    · exact idle c _ ‹_›
  | underflow c =>
    cases c with
    | none => exact g
    | some c =>
      simp only [notice]
      split
      · rename_i s ch h
        obtain ⟨h1, h2, h3⟩ := onChannel_some h
        split
        · exact g
        · exact good_tell
            (w := w.withSlots (put w.state.slots { s with phase := .live { ch with hold := true } }))
            (g.put_same h1 rfl rfl id fun ch' h => by cases h; exact ⟨ch, h2, rfl, rfl⟩)
            (fun _ _ => nofun) (fun _ _ => nofun)
      · exact g
  | overflow c =>
    simp only [notice]
    split
    · exact g.congr rfl rfl rfl
    · exact g
  | suspended c on =>
    simp only [notice]
    split
    · rename_i s ch h
      obtain ⟨h1, h2, h3⟩ := onChannel_some h
      exact g.put_same h1 rfl rfl id fun ch' h => by cases h; exact ⟨ch, h2, rfl, rfl⟩
    · exact g
  | _ => exact g

/-- What the client says does the same to the machine and to the watcher. -/
theorem good_hear (g : Good o hushed asked w.state) (ev : Client.Event StreamKey) :
    Good (o.see (.heard ev)) hushed asked (w.hear ev).state := by
  have played : (o.see (.heard ev)).played = o.played := by
    unfold Observer.see
    split <;> first | rfl | (split <;> rfl) | (rename_i h; cases h)
  unfold hear
  split
  · rename_i h
    refine g.learn played fun x hx => ?_
    rw [g.ended h] at hx; cases hx
  · cases ev with
    | authenticated v => exact g
    | ready i => exact g
    | reply e b =>
      cases b with
      | created c => exact good_created g _ _
      | _ => exact good_done g _ _
    | error e code => exact good_refused g _ _ _
    | notice m => exact good_notice g m
    | failed r =>
      dsimp only
      split
      · rename_i h
        refine g.learn rfl fun x hx ch hp => ?_
        have := List.all_eq_true.mp h.2 x hx
        rw [hp] at this
        simp at this
      · exact good_lose g (by rfl) _

end Step

/-! ## Sending -/

/-- Everything sent was allowed by what was known just before it. -/
def Legal (lim : Limits) (l : List Happened) : Prop :=
  ∀ before p after, l = before ++ .sent p :: after → (Observer.watch before).Allows lim p

/-- The empty record is legal. -/
theorem Legal.nil (lim : Limits) : Legal lim [] := by
  intro a p b h; cases a <;> cases h

/-- The watcher takes in one thing after another. -/
theorem watch_snoc (l : List Happened) (h : Happened) :
    Observer.watch (l ++ [h]) = (Observer.watch l).see h := by simp [Observer.watch]

/-- One more thing: hearing is always legal, sending when it is allowed. -/
theorem Legal.snoc {lim : Limits} {l : List Happened} (g : Legal lim l) {x : Happened}
    (h : ∀ p, x = .sent p → (Observer.watch l).Allows lim p) : Legal lim (l ++ [x]) := by
  intro a p b e
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' (s₁ := l) (t₁ := [x]) (s₂ := a) (t₂ := [.sent p]) e rfl
    rw [← h1]
    exact h p (List.cons.inj h2).1
  · have e : l ++ [x] = (a ++ .sent p :: b') ++ [y] := by simpa using e
    exact g a p b' (List.append_inj' e rfl).1

/-- Hearing is always legal. -/
theorem Legal.heard {lim : Limits} {l : List Happened} (g : Legal lim l)
    (evs : List (Client.Event StreamKey)) : Legal lim (l ++ evs.map .heard) := by
  induction evs generalizing l with
  | nil => simpa using g
  | cons e evs ih =>
    have := ih (g.snoc (x := .heard e) fun p h => nomatch h)
    simpa using this

/-- What holds while a step sends: everything so far was allowed, machine and watcher agree, and
the bytes are those of the packets. `past` is all that happened before the first packet. -/
structure Fine (past : List Happened) (hushed : StreamKey → List UInt8)
    (asked : List Audio.Request) {lim : Limits} (w : Step lim) : Prop where
  legal : Legal lim (past ++ w.packets.toList.map .sent)
  good : Good (Observer.watch (past ++ w.packets.toList.map .sent)) hushed asked w.state
  bytes : ∃ parts : List ByteArray,
    w.packets.toList.map (·.encode lim) = parts.map .ok ∧ w.send = parts.foldl (· ++ ·) w.hello

namespace Fine

variable {lim : Limits} {past : List Happened} {hushed : StreamKey → List UInt8}
  {asked : List Audio.Request} {w v : Step lim}

/-- A part that sends nothing. -/
theorem quiet (f : Fine past hushed asked w) (q : Step.Quiet w v)
    (g : ∀ o, Good o hushed asked w.state → Good o hushed asked v.state) :
    Fine past hushed asked v := by
  obtain ⟨⟨-, -, -, q1⟩, q2, q3⟩ := q
  exact ⟨by rw [q2]; exact f.legal, by rw [q2]; exact g _ f.good, by rw [q1, q2, q3]; exact f.bytes⟩

/-- One packet is sent. -/
theorem push (f : Fine past hushed asked w) {p : Packet} {b : ByteArray}
    (h1 : v.packets = w.packets.push p) (h2 : v.send = w.send ++ b) (h3 : v.hello = w.hello)
    (enc : p.encode lim = .ok b)
    (ok : (Observer.watch (past ++ w.packets.toList.map .sent)).Allows lim p)
    (g : Good ((Observer.watch (past ++ w.packets.toList.map .sent)).see (.sent p)) hushed asked
      v.state) : Fine past hushed asked v := by
  have e : past ++ v.packets.toList.map .sent =
      (past ++ w.packets.toList.map .sent) ++ [.sent p] := by rw [h1]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact f.legal.snoc fun q h => by cases h; exact ok
  · rw [e, watch_snoc]; exact g
  · obtain ⟨parts, h4, h5⟩ := f.bytes
    refine ⟨parts ++ [b], ?_, ?_⟩
    · rw [h1]; simp [h4, enc]
    · rw [h2, h3, h5]; simp

end Fine

namespace Step

variable {lim : Limits} {past : List Happened} {hushed : StreamKey → List UInt8}
  {asked : List Audio.Request} {w : Step lim}

/-- A request changes only what is sent and the table. -/
theorem kept_ask (w : Step lim) (k : StreamKey) (r : Request) (l : List Slot) :
    Kept w (w.ask k r l) := by
  unfold ask
  split
  · exact .refl w
  · exact (w.quiet_lose _).1

/-- What is sent stays legal over one request. -/
theorem fine_ask (f : Fine past hushed asked w) (k : StreamKey) {r : Request} {l : List Slot}
    (h1 : ∀ o, Good o hushed asked w.state → ∀ tag, o.Allows lim (.control tag r))
    (h2 : ∀ o, Good o hushed asked w.state → ∀ tag,
      Good (o.see (.sent (.control tag r))) hushed asked { w.state with slots := l }) :
    Fine past hushed asked (w.ask k r l) := by
  unfold ask
  split
  · rename_i sent ok
    have he := (Client.State.request_ok ok).2.2.2.2.2.2.2.1
    exact f.push (p := .control sent.entry.tag r) rfl rfl rfl he (h1 _ f.good _)
      ((h2 _ f.good _).congr rfl rfl rfl)
  · exact f.quiet (w.quiet_lose _) fun o g => good_lose g rfl _

/-- A request about an open channel is allowed. -/
theorem allows_live {o : Observer} {s : Slot} {ch : Channel} (g : Good o hushed asked w.state)
    (hs : s ∈ w.state.slots) (hp : s.phase = .live ch) {r : Request} (tag : UInt32)
    (h : r.channel? = some ch.number) : o.Allows lim (.control tag r) := by
  obtain ⟨t, h1, -⟩ := g.live s hs ch hp
  exact .inr ⟨_, t, h, h1⟩

/-- A request that leaves the channel open; the slot keeps its credit. -/
theorem fine_ask_live (f : Fine past hushed asked w) {s : Slot} (hs : s ∈ w.state.slots)
    {ch ch' : Channel} (hp : s.phase = .live ch) (hn : ch'.number = ch.number)
    (hc : ch'.credit = ch.credit) {r : Request} (h : r.channel? = some ch.number)
    (hd : ∀ c, r ≠ .delete c) :
    Fine past hushed asked
      (w.ask s.key r (put w.state.slots { s with phase := .live ch' })) := by
  refine fine_ask f _ (fun o g tag => allows_live g hs hp tag h) fun o g tag => ?_
  have e : o.see (.sent (.control tag r)) = o := by
    cases r with
    | delete c => exact absurd rfl (hd c)
    | _ => rfl
  rw [e]
  exact g.put_same hs rfl rfl id fun c h => by cases h; exact ⟨ch, hp, hn.symm, hc.symm⟩

/-- What is sent stays legal over the control requests. -/
theorem fine_control (f : Fine past hushed asked w) {s : Slot} (hs : s ∈ w.state.slots)
    {ch : Channel} (hp : s.phase = .live ch) : Fine past hushed asked (w.control s ch) := by
  unfold control
  dsimp only
  repeat' split
  · exact f
  · exact fine_ask_live f hs hp (by rfl) (by rfl) (r := .flush ch.number) rfl fun _ => nofun
  · exact fine_ask_live f hs hp (by rfl) (by rfl) (r := .cork ch.number s.paused) rfl fun _ => nofun
  · exact fine_ask_live f hs hp (by rfl) (by rfl) (r := .latency ch.number) rfl fun _ => nofun
  · exact f

/-- What was heard and reported does not change over the control requests. -/
theorem kept_control (w : Step lim) (s : Slot) (ch : Channel) : Kept w (w.control s ch) := by
  unfold control
  dsimp only
  repeat' split
  all_goals first | exact .refl w | exact w.kept_ask _ _ _

/-- What is sent stays legal over the deletion. -/
theorem fine_delete (f : Fine past hushed asked w) {s : Slot} (hs : s ∈ w.state.slots)
    {ch : Channel} (hp : s.phase = .live ch) : Fine past hushed asked (w.delete s ch) := by
  refine fine_ask f _ (fun o g tag => allows_live g hs hp tag rfl) fun o g tag => ?_
  have other : ∀ x ∈ w.state.slots, x.key ≠ s.key → ∀ ch', x.phase = .live ch' →
      (o.set ch.number none).tenant ch'.number = o.tenant ch'.number := by
    intro x hx hk ch' hc
    have : ch'.number ≠ ch.number := fun e => hk (g.same_channel hx hs hc hp e)
    simp [Observer.set, this]
  show Good (o.set ch.number none) _ _ _
  split
  · exact (g.fewer (List.filter_sublist (p := fun x => x.key != s.key))).learn
      (o' := o.set ch.number none) rfl fun x hx => other x (mem_drop hx).1 (mem_drop hx).2
  · refine g.change rfl (by rw [keys_put]; exact g.keys) (fun h => by rw [h]; rfl) ?_ ?_
    · intro x hx ch' hc
      rcases mem_put hx with rfl | ⟨hx, hk⟩
      · cases hc
      · rw [other x hx hk ch' hc]; exact g.live x hx ch' hc
    · intro x hx
      rcases mem_put hx with rfl | ⟨hx, _⟩
      · exact ⟨s, hs, rfl, rfl, id⟩
      · exact ⟨x, hx, rfl, rfl, id⟩

/-- What is sent stays legal over the end of a stream. -/
theorem fine_gone (f : Fine past hushed asked w) (s : Slot) {ev : Audio.Event}
    (h1 : ∀ k c, ev ≠ .take k c) (h2 : ∀ k n, ev ≠ .demand k n) :
    Fine past hushed asked (w.gone s ev) :=
  f.quiet (w.quiet_gone _ _) fun _ g => good_gone g rfl (fun _ _ _ _ _ => rfl) h1 h2

/-- What is sent stays legal over the creation request. -/
theorem fine_create (f : Fine past hushed asked w) {s : Slot} (hs : s ∈ w.state.slots) :
    Fine past hushed asked (w.create s) := by
  unfold create
  dsimp only
  split
  · rename_i sent ok
    have he := (Client.State.request_ok ok).2.2.2.2.2.2.2.1
    refine f.push (p := .control sent.entry.tag _) rfl rfl rfl he (.inl ⟨_, rfl⟩) ?_
    exact (f.good.put_same (y := { s with phase := .creating s.paused }) hs rfl rfl id
      fun ch h => nomatch h).congr rfl rfl rfl
  · exact fine_gone f s (fun _ _ => nofun) (fun _ _ => nofun)

/-- What was heard and reported does not change over the creation request. -/
theorem kept_create (w : Step lim) (s : Slot) : Kept w (w.create s) := by
  unfold create
  dsimp only
  split
  · exact .refl w
  · exact (w.quiet_gone _ _).1

/-- Sound that the session gave for a stream is sent. -/
theorem good_play {o : Observer} {st : State lim} (g : Good o hushed asked st) {s : Slot}
    (hs : s ∈ st.slots) {ch ch' : Channel} (hp : s.phase = .live ch) (hf : s.forsaken = false)
    {n : Nat} (hn : n ≤ ch.credit) {p : Audio.Pcm}
    (ht : (st.session.event (.take s.key n)).pcm = some p) {b : ByteArray}
    (hb : Frame.encodeAudio lim ch.number p.bytes = .ok b)
    (h1 : ch'.number = ch.number) (h2 : ch'.credit = ch.credit - p.bytes.size) :
    o.Allows lim (.audio ch.number p.bytes) ∧
      Good (o.see (.sent (.audio ch.number p.bytes))) hushed asked
        { st with
          session := (st.session.event (.take s.key n)).session
          slots := put st.slots { s with phase := .live ch' } } := by
  obtain ⟨t, t1, t2, t3, t4⟩ := g.live s hs ch hp
  obtain ⟨m1, m2⟩ := g.mine s hs hf
  obtain ⟨e, he, hk, hw, hc⟩ := take_pcm _ ht
  rw [m2 e he hk] at hw
  obtain ⟨-, v2, v3, v4⟩ := (Frame.encoded hb).1
  refine ⟨⟨t, s.spec, t1, t4 hf, hw, v2, v3, v4, by omega⟩, ?_⟩
  have see : o.see (.sent (.audio ch.number p.bytes)) =
      { tenant := (o.set ch.number (some { t with credit := t.credit - p.bytes.size })).tenant
        played := fun k => o.played k ++ if k = t.key then p.bytes.data.toList else [] } := by
    simp only [Observer.see, t1]
  rw [see]
  constructor
  · show ((put _ _).map _).Nodup; rw [keys_put]; exact g.keys
  · intro x hx c hxc
    rcases mem_put hx with hx | ⟨hx, hne⟩
    · subst hx; cases hxc
      exact ⟨{ t with credit := t.credit - p.bytes.size }, by simp [Observer.set, h1], t2,
        by show t.credit - _ = _; rw [h2, t3], t4⟩
    · have : c.number ≠ ch.number := fun e => hne (g.same_channel (y := s) hx hs hxc hp e)
      simp only [Observer.set, this, ↓reduceIte]
      exact g.live x hx c hxc
  · obtain ⟨is, h3, h4, h5⟩ := g.past
    refine ⟨is ++ [.device (.take s.key n)], ?_⟩
    dsimp only at h3 h5 ⊢
    unfold Audio.Session.History.run at h3 h5 ⊢
    rw [List.foldl_append]
    generalize is.foldl _ _ = h at h3 h5 ⊢
    refine ⟨by show (h.session.event _).session = _; rw [h3], by simp [h4], fun k => ?_⟩
    show h.sent k ++ (if some s.key = some k then
      Audio.Session.bytesOf (h.session.event (.take s.key n)).pcm else []) = _
    rw [h3, ht, h5 k, t2]
    by_cases hks : k = s.key
    · subst hks; simp [m1, Audio.Session.bytesOf]
    · have : ¬ s.key = k := fun e => hks e.symm
      simp [hks, this]
  · intro h; show put st.slots _ = []; rw [g.ended h]; rfl
  · intro x hx
    refine Nat.lt_of_lt_of_le ?_ (st.session.step_nextKey (.device (.take s.key n)))
    rcases mem_put hx with rfl | ⟨hx, _⟩
    · exact g.given s hs
    · exact g.given x hx
  · intro x hx hxf
    have : hushed x.key = [] ∧ ∀ e ∈ st.session.entries, e.key = x.key →
        e.stream.deviceSpec = x.spec := by
      rcases mem_put hx with rfl | ⟨hx, _⟩
      · exact ⟨m1, m2⟩
      · exact g.mine x hx hxf
    refine ⟨this.1, fun e he hk => ?_⟩
    obtain ⟨e', he', hk', hs'⟩ := event_spec _ _ he
    rw [hs']; exact this.2 e' he' (hk'.trans hk)

/-- What is sent stays legal over the sound of a stream. -/
theorem fine_pump (fuel : Nat) {w : Step lim} (f : Fine past hushed asked w) (k : StreamKey) :
    Fine past hushed asked (pump fuel w k) ∧ Kept w (pump fuel w k) := by
  induction fuel generalizing w with
  | zero => exact ⟨f, .refl w⟩
  | succ fuel ih =>
    unfold pump
    split
    · exact ⟨f, .refl w⟩
    · rename_i s h
      obtain ⟨hs, rfl⟩ := find_some h
      split
      · rename_i ch hp
        split
        · exact ⟨f, .refl w⟩
        · rename_i hc
          dsimp only
          split
          · exact ⟨f, .refl w⟩
          · rename_i p ht
            split
            · exact ⟨f, .refl w⟩
            · rename_i b hb
              have hb : Frame.encodeAudio lim ch.number p.bytes = .ok b := by
                unfold Client.State.audio at hb
                split at hb
                · exact hb
                · cases hb
              have hf : s.forsaken = false := by
                cases h : s.forsaken with
                | false => rfl
                | true => exact absurd (.inr (.inl h)) hc
              obtain ⟨g1, g2⟩ := good_play f.good hs
                (ch' := { ch with
                  credit := ch.credit - p.bytes.size, written := true, hold := false }) hp hf
                (Nat.min_le_left ..) ht hb rfl rfl
              let ch' : Channel :=
                { ch with credit := ch.credit - p.bytes.size, written := true, hold := false }
              let v : Step lim :=
                { w with
                  state :=
                    { w.state with
                      session := (w.state.session.event (.take s.key (budget lim ch))).session
                      slots := put w.state.slots { s with phase := .live ch' } }
                  packets := w.packets.push (.audio ch.number p.bytes)
                  send := w.send ++ b }
              have f1 : Fine past hushed asked v :=
                f.push (p := .audio ch.number p.bytes) rfl rfl rfl hb g1 g2
              have q := Quiet.fold quiet_pass
                (w.state.session.event (.take s.key (budget lim ch))).actions v
              obtain ⟨f2, k2⟩ := ih (f1.quiet q fun o g => good_passes g _)
              exact ⟨f2, Kept.trans (v := v) (.refl w) (q.1.trans k2)⟩
      · exact ⟨f, .refl w⟩

/-- What is sent stays legal over the end of a stream's sound. -/
theorem fine_finish (f : Fine past hushed asked w) (k : StreamKey) :
    Fine past hushed asked (w.finish k) ∧ Kept w (w.finish k) := by
  unfold finish
  split
  · exact ⟨f, .refl w⟩
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    split
    · rename_i ch hp
      split
      · split
        · exact ⟨fine_ask_live f hs hp (by rfl) (by rfl) (r := .drain ch.number) rfl
            (fun _ => nofun), w.kept_ask _ _ _⟩
        · exact ⟨fine_delete f hs hp, w.kept_ask _ _ _⟩
      · exact ⟨f, .refl w⟩
    · exact ⟨f, .refl w⟩

/-- What is sent stays legal over serving one stream. -/
theorem fine_serve (f : Fine past hushed asked w) (k : StreamKey) :
    Fine past hushed asked (w.serve k) ∧ Kept w (w.serve k) := by
  unfold serve
  split
  · exact ⟨f, .refl w⟩
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    split
    · split
      · exact ⟨fine_gone f s (fun _ _ => nofun) (fun _ _ => nofun), (w.quiet_gone _ _).1⟩
      · split
        · exact ⟨fine_create f hs, w.kept_create s⟩
        · exact ⟨f, .refl w⟩
    · rename_i ch hp
      split
      · exact ⟨fine_delete f hs hp, w.kept_ask _ _ _⟩
      · obtain ⟨f1, k1⟩ := fine_pump lim.audioQueue (fine_control f hs hp) s.key
        obtain ⟨f2, k2⟩ := fine_finish f1 s.key
        exact ⟨f2, (w.kept_control s ch).trans (k1.trans k2)⟩
    · exact ⟨f, .refl w⟩

/-- What is sent stays legal over serving the table. -/
theorem fine_settle (f : Fine past hushed asked w) :
    Fine past hushed asked w.settle ∧ Kept w w.settle := by
  unfold settle
  generalize w.state.slots.map Slot.key = l
  induction l generalizing w with
  | nil => exact ⟨f, .refl w⟩
  | cons k l ih =>
    obtain ⟨f1, k1⟩ := fine_serve f k
    obtain ⟨f2, k2⟩ := ih f1
    exact ⟨f2, k1.trans k2⟩

end Step

/-! ## Whole runs -/

namespace State

variable {lim : Limits} {past : List Happened} {hushed : StreamKey → List UInt8}
  {asked : List Audio.Request} {s : State lim}

/-- The client's events, one after the other. -/
theorem good_hears {w : Step lim} (g : Good (Observer.watch past) hushed asked w.state)
    (evs : List (Client.Event StreamKey)) :
    Good (Observer.watch (past ++ evs.map .heard)) hushed asked (evs.foldl Step.hear w).state ∧
      Step.Quiet w (evs.foldl Step.hear w) := by
  refine ⟨?_, .fold Step.quiet_hear _ _⟩
  induction evs generalizing w past with
  | nil => simpa using g
  | cons e evs ih =>
    have := ih (past := past ++ [.heard e]) (w := w.hear e)
      (by rw [watch_snoc]; exact Step.good_hear g e)
    simpa using this

/-- A request of the app. -/
theorem good_request {o : Observer} (g : Good o hushed asked s) (r : Audio.Request) :
    Good o hushed (asked ++ [r]) (s.takeIn (.request r)).state := by
  have hle := s.session.step_nextKey (.request r)
  replace hle : s.session.nextKey ≤ (s.session.handle r).session.nextKey := hle
  -- The session has moved, the slots have not.
  have g1 : Good o hushed (asked ++ [r]) { s with session := (s.session.handle r).session } := by
    refine ⟨g.keys, g.live, ?_, g.ended, fun x hx => Nat.lt_of_lt_of_le (g.given x hx) hle, ?_⟩
    · obtain ⟨is, h3, h4, h5⟩ := g.past
      refine ⟨is ++ [.request r], ?_⟩
      dsimp only at h3 h5 ⊢
      unfold Audio.Session.History.run at h3 h5 ⊢
      rw [List.foldl_append]
      generalize is.foldl _ _ = h at h3 h5 ⊢
      refine ⟨by show (h.session.handle r).session = _; rw [h3], by simp [h4], fun k => ?_⟩
      show h.sent k ++ (if none = some k then _ else []) = _
      simp only [reduceCtorEq, ↓reduceIte, List.append_nil]
      exact h5 k
    · intro x hx hf
      obtain ⟨m1, m2⟩ := g.mine x hx hf
      refine ⟨m1, fun e he hk => ?_⟩
      rcases s.session.step_entry (.request r) e he with ⟨e', he', _, hk', f⟩ |
        ⟨_, _, _, _, hn, _⟩
      · rw [follows_spec f]; exact m2 e' he' (hk'.trans hk)
      · exact absurd (g.given x hx) (by rw [← hk, hn]; exact Nat.lt_irrefl _)
  have order_pass (w : Step lim) (a : Action) (h : ∀ k i f l c, a ≠ .open k i f l c) :
      w.order a = w.pass a := by
    cases a with
    | «open» k i f l c => exact absurd rfl (h k i f l c)
    | _ => rfl
  have orders (l : List Action) (h : ∀ a ∈ l, ∀ k i f l c, a ≠ .open k i f l c) (w : Step lim)
      (gw : Good o hushed (asked ++ [r]) w.state) :
      Good o hushed (asked ++ [r]) (l.foldl Step.order w).state := by
    induction l generalizing w with
    | nil => exact gw
    | cons a l ih =>
      refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ ?_
      rw [order_pass w a (h a (List.mem_cons_self ..))]
      exact Step.good_pass gw a
  unfold takeIn
  dsimp only
  rcases handle_actions s.session r with h | ⟨e, h1, h2, h3, h4⟩
  · exact orders _ h _ g1
  · rw [h4]
    unfold Audio.Session.describe
    rw [List.foldl_cons]
    refine orders _ ?_ _ ?_
    · intro a ha k i f l c
      rcases List.mem_append.mp ha with ha | ha
      · split at ha
        · rw [List.mem_singleton.mp ha]; nofun
        · cases ha
      · unfold Audio.Session.readyFor at ha
        split at ha
        · rw [List.mem_singleton.mp ha]; nofun
        · cases ha
    · simp only [Step.order]
      split
      · exact g1
      · rename_i ho
        let y : Slot := { key := e.key, spec := e.stream.deviceSpec, latency := e.stream.latency }
        have mem : ∀ x ∈ s.slots ++ [y], x ∈ s.slots ∨ x = y := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact .inl hx
          · exact .inr (List.mem_singleton.mp hx)
        constructor
        · show ((s.slots ++ [_]).map _).Nodup
          rw [List.map_append, List.nodup_append]
          refine ⟨g.keys, by simp, ?_⟩
          intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          have hb : b = e.key := by simpa using hb
          exact absurd (g.given x hx) (by rw [hab, hb, h1]; exact Nat.lt_irrefl _)
        · intro x hx ch hp
          rcases mem x hx with hx | rfl
          · exact g.live x hx ch hp
          · cases hp
        · exact g1.past
        · exact fun h => absurd h ho
        · intro x hx
          rcases mem x hx with hx | rfl
          · exact g1.given x hx
          · show e.key < (s.session.handle r).session.nextKey
            rw [h3, h1]; exact Nat.lt_succ_self _
        · intro x hx hf
          rcases mem x hx with hx | rfl
          · exact g1.mine x hx hf
          · refine ⟨?_, fun e' he' hk => ?_⟩
            · obtain ⟨is, p1, -, p3⟩ := g.past
              have t := (Audio.Session.History.traced (lim := lim) none is).fresh s.session.nextKey
                (by rw [show (Audio.Session.History.run _ is).session = _ from p1]
                    exact Nat.le_refl _)
              have := p3 s.session.nextKey
              rw [show Audio.Session.History.sent _ _ = _ from t.2] at this
              show hushed e.key = []
              rw [h1]
              exact (List.append_eq_nil_iff.mp this.symm).2
            · rw [Audio.Session.eq_of_key (s.session.handle r).session.wf.keys he' h2 hk]

/-- One input keeps everything. -/
theorem fine_step (l : Legal lim past) (g : Good (Observer.watch past) hushed asked s)
    (i : Input) :
    Fine (past ++ (s.step i).heard.map .heard) (fun k => hushed k ++ match i with
        | .silent ev => if ev.key? = some k then Audio.Session.bytesOf (s.step i).pcm else []
        | _ => []) (asked ++ i.request?.toList) (s.step i) ∧
      Step.Kept (s.takeIn i) (s.step i) := by
  -- It is enough to look at the state before anything is sent.
  suffices h : (s.takeIn i).packets = #[] ∧ (s.takeIn i).send = (s.takeIn i).hello ∧
      Good (Observer.watch (past ++ (s.takeIn i).heard.map .heard)) (fun k => hushed k ++ match i with
        | .silent ev => if ev.key? = some k then Audio.Session.bytesOf (s.takeIn i).pcm else []
        | _ => []) (asked ++ i.request?.toList) (s.takeIn i).state by
    obtain ⟨h1, h2, h3⟩ := h
    have f : Fine (past ++ (s.takeIn i).heard.map .heard) _ _ (s.takeIn i) :=
      ⟨by rw [h1]; simpa using l.heard _, by rw [h1]; simpa using h3,
        [], by rw [h1]; rfl, h2⟩
    obtain ⟨f1, k⟩ := Step.fine_settle f
    have e1 : (s.step i).heard = (s.takeIn i).heard := k.2.2.1
    have e2 : (s.step i).pcm = (s.takeIn i).pcm := k.2.1
    rw [e1, e2]
    exact ⟨f1, k⟩
  cases i with
  | request r =>
    have q := Step.Quiet.fold Step.quiet_order (s.session.handle r).actions
      { state := { s with session := (s.session.handle r).session }
        answer := (s.session.handle r).answer, log := (s.session.handle r).log.toList }
    have e : (s.takeIn (.request r)).heard = [] := q.1.2.2.1
    refine ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, ?_⟩
    simp only [e, List.map_nil, List.append_nil]
    exact good_request g r
  | receive b =>
    cases ho : s.over with
    | true =>
      have e : s.takeIn (.receive b) = { state := s } := by
        simp only [State.takeIn, ho, ↓reduceIte]
      rw [e]
      exact ⟨rfl, rfl, by simpa [Input.request?] using g⟩
    | false =>
    have e : s.takeIn (.receive b) = (s.client.receive b).events.toList.foldl Step.hear
        { state := { s with client := (s.client.receive b).state }
          heard := (s.client.receive b).events.toList
          hello := (s.client.receive b).send, send := (s.client.receive b).send } := by
      simp only [State.takeIn, ho, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    obtain ⟨h, q⟩ := good_hears (w := { state := { s with client := (s.client.receive b).state }
                                        heard := (s.client.receive b).events.toList
                                        hello := (s.client.receive b).send
                                        send := (s.client.receive b).send })
      (g.congr rfl rfl rfl) (s.client.receive b).events.toList
    refine ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, ?_⟩
    simp only [q.1.2.2.1, Input.request?, Option.toList_none, List.append_nil]
    exact h
  | disconnect =>
    obtain ⟨h, q⟩ := good_hears (w := { state := { s with client := s.client.disconnect.state }
                                        heard := s.client.disconnect.events.toList })
      (g.congr rfl rfl rfl) s.client.disconnect.events.toList
    have e : (s.takeIn .disconnect).heard = s.client.disconnect.events.toList := q.1.2.2.1
    refine ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, ?_⟩
    simp only [e, Input.request?, Option.toList_none, List.append_nil]
    exact h
  | lose r =>
    have q := Step.quiet_lose { state := s } r
    have e : (s.takeIn (.lose r)).heard = [] := q.1.2.2.1
    refine ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, ?_⟩
    simp only [e, Input.request?, Option.toList_none, List.map_nil, List.append_nil]
    exact Step.good_lose (w := { state := s }) g rfl r
  | expire k r =>
    have q : Step.Quiet { state := s } (s.takeIn (.expire k r)) := by
      unfold takeIn
      dsimp only
      repeat' split
      all_goals first
        | exact .refl _ | exact Step.quiet_gone _ _ _ | exact Step.quiet_forsake _ _ _
    have e : (s.takeIn (.expire k r)).heard = [] := q.1.2.2.1
    refine ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, ?_⟩
    simp only [e, Input.request?, Option.toList_none, List.map_nil, List.append_nil]
    unfold takeIn
    dsimp only
    split
    · exact g
    · rename_i x h
      split
      · exact Step.good_gone (w := { state := s }) g rfl (fun _ _ _ _ _ => rfl)
          (fun _ _ => nofun) (fun _ _ => nofun)
      · exact Step.good_gone (w := { state := s }) g rfl (fun _ _ _ _ _ => rfl)
          (fun _ _ => nofun) (fun _ _ => nofun)
      · exact Step.good_forsake (w := { state := s }) g (find_some h).1 r
  | reconnect c =>
    have h : (s.takeIn (.reconnect c)).packets = #[] ∧
        (s.takeIn (.reconnect c)).send = (s.takeIn (.reconnect c)).hello ∧
        (s.takeIn (.reconnect c)).heard = [] ∧
        Good (Observer.watch past) hushed asked (s.takeIn (.reconnect c)).state := by
      unfold takeIn
      dsimp only
      split
      · split
        · exact ⟨rfl, rfl, rfl, g.congr rfl rfl rfl⟩
        · have q := Step.quiet_lose { state := s } (toString ‹Error›)
          exact ⟨q.2.1, q.2.2.trans q.1.2.2.2.symm, q.1.2.2.1,
            Step.good_lose (w := { state := s }) g rfl _⟩
      · exact ⟨rfl, rfl, rfl, g⟩
    refine ⟨h.1, h.2.1, ?_⟩
    simp only [h.2.2.1, Input.request?, Option.toList_none, List.map_nil, List.append_nil]
    exact h.2.2.2
  | silent ev =>
    simp only [Input.request?, Option.toList_none, List.append_nil]
    unfold takeIn
    dsimp only
    split
    · rename_i hk
      refine ⟨rfl, rfl, ?_⟩
      simpa [hk] using g
    · rename_i k hk
      split
      · refine ⟨rfl, rfl, ?_⟩
        simpa [Audio.Session.bytesOf] using g
      · rename_i hh
        refine ⟨rfl, rfl, ?_⟩
        simp only [List.map_nil, List.append_nil]
        -- No slot that has not failed has this key.
        have free : ∀ x ∈ s.slots, x.forsaken = false → x.key ≠ k := by
          intro x hx hf e
          apply hh
          unfold holds
          split
          · rename_i y hy
            obtain ⟨h1, h2⟩ := find_some hy
            rw [eq_of_key g.keys h1 hx (h2.trans e.symm), hf]; rfl
          · rename_i hn
            exact absurd e (find_none hn x hx)
        refine ⟨g.keys, g.live, ?_, g.ended, fun x hx =>
          Nat.lt_of_lt_of_le (g.given x hx) (s.session.step_nextKey (.device ev)), ?_⟩
        · obtain ⟨is, h3, h4, h5⟩ := g.past
          refine ⟨is ++ [.device ev], ?_⟩
          dsimp only at h3 h5 ⊢
          unfold Audio.Session.History.run at h3 h5 ⊢
          rw [List.foldl_append]
          generalize is.foldl _ _ = h at h3 h5 ⊢
          refine ⟨by show (h.session.event ev).session = _; rw [h3], by simp [h4], fun j => ?_⟩
          show h.sent j ++ (if ev.key? = some j then
            Audio.Session.bytesOf (h.session.event ev).pcm else []) = _
          rw [h3, h5 j, hk, List.append_assoc]
        · intro x hx hf
          obtain ⟨m1, m2⟩ := g.mine x hx hf
          have : ¬ k = x.key := fun e => free x hx hf e.symm
          refine ⟨by simp [m1, hk, this], fun e he hke => ?_⟩
          obtain ⟨e', he', hk', hs⟩ := event_spec _ _ he
          rw [hs]; exact m2 e' he' (hk'.trans hke)
  | measure k =>
    simp only [Input.request?, Option.toList_none, List.append_nil]
    unfold takeIn
    dsimp only
    split
    · exact ⟨rfl, rfl, by simpa using g⟩
    · rename_i x h
      split
      · rename_i ch hp
        refine ⟨rfl, rfl, ?_⟩
        simp only [List.map_nil, List.append_nil]
        exact g.put_same (find_some h).1 rfl rfl id
          fun ch' h => by cases h; exact ⟨ch, hp, rfl, rfl⟩
      · exact ⟨rfl, rfl, by simpa using g⟩
  | release k =>
    simp only [Input.request?, Option.toList_none, List.append_nil]
    unfold takeIn
    dsimp only
    split
    · exact ⟨rfl, rfl, by simpa using g⟩
    · rename_i x h
      split
      · rename_i ch hp
        refine ⟨rfl, rfl, ?_⟩
        simp only [List.map_nil, List.append_nil]
        exact g.put_same (find_some h).1 rfl rfl id
          fun ch' h => by cases h; exact ⟨ch, hp, rfl, rfl⟩
      · exact ⟨rfl, rfl, by simpa using g⟩

/-- A new device. -/
theorem good_start {config : Config} {cookie : Cookie} {bytes : ByteArray}
    (ok : start lim config cookie = .ok (s, bytes)) :
    Good {} (fun _ => []) [] s := by
  unfold start at ok
  split at ok
  · cases ok
    exact ⟨List.nodup_nil, (fun x hx => nomatch hx), ⟨[], rfl, rfl, fun _ => rfl⟩, fun _ => rfl,
      (fun x hx => nomatch hx), fun x hx => nomatch hx⟩
  · cases ok
  · cases ok

end State

/-- After any inputs everything sent was allowed, and machine and watcher agree. -/
theorem History.good {lim : Limits} {config : Config} {cookie : Cookie} {s : State lim}
    {bytes : ByteArray} (ok : State.start lim config cookie = .ok (s, bytes))
    (is : List Input) :
    let h := History.run { state := s } is
    Legal lim h.happened ∧
      Good (Observer.watch h.happened) h.hushed (is.filterMap Input.request?) h.state := by
  have key : ∀ (is : List Input) (h : History lim) (asked : List Audio.Request),
      Legal lim h.happened → Good (Observer.watch h.happened) h.hushed asked h.state →
      Legal lim (h.run is).happened ∧ Good (Observer.watch (h.run is).happened) (h.run is).hushed
        (asked ++ is.filterMap Input.request?) (h.run is).state := by
    intro is
    induction is with
    | nil => intro h asked l g; simpa [run] using ⟨l, g⟩
    | cons i is ih =>
      intro h asked l g
      obtain ⟨f, -⟩ := State.fine_step l g i
      have := ih (h.step i) (asked ++ i.request?.toList) f.legal f.good
      cases hr : i.request? <;> simpa [run, hr] using this
  simpa using key is { state := s } [] (.nil lim) (State.good_start ok)

/-! ## The pump, one packet at a time -/

namespace Step

variable {lim : Limits}

/-- One packet of sound is on its way: the channel has less credit and the session has given
the frames. What the session answers is still to be done. -/
def play (w : Step lim) (s : Slot) (ch : Channel) (p : Audio.Pcm) (bytes : ByteArray) : Step lim :=
  let r := w.state.session.event (.take s.key (budget lim ch))
  let ch' : Channel :=
    { ch with credit := ch.credit - p.bytes.size, written := true, hold := false }
  { w with
    state :=
      { w.state with session := r.session, slots := put w.state.slots { s with phase := .live ch' } }
    packets := w.packets.push (.audio ch.number p.bytes)
    send := w.send ++ bytes }

/-- The pump stops, for one of its reasons, or sends one packet and goes on. -/
theorem pump_succ (fuel : Nat) (w : Step lim) (k : StreamKey) :
    (pump (fuel + 1) w k = w ∧ ∀ s ch, find w.state.slots k = some s → s.phase = .live ch →
      ch.flush = true ∨ s.forsaken = true ∨ freed w.state.session k ch = false ∨
      (w.state.session.event (.take k (budget lim ch))).pcm = none ∨
      ∃ p e, (w.state.session.event (.take k (budget lim ch))).pcm = some p ∧
        w.state.client.audio ch.number p.bytes = .error e) ∨
    ∃ s ch p b, find w.state.slots k = some s ∧ s.phase = .live ch ∧ ch.flush = false ∧
      s.forsaken = false ∧ freed w.state.session s.key ch = true ∧
      (w.state.session.event (.take s.key (budget lim ch))).pcm = some p ∧
      w.state.client.audio ch.number p.bytes = .ok b ∧
      pump (fuel + 1) w k = pump fuel
        ((w.state.session.event (.take s.key (budget lim ch))).actions.foldl pass
          (w.play s ch p b)) k := by
  rw [pump]
  split
  · rename_i h; exact .inl ⟨rfl, fun _ _ h' => by rw [h] at h'; cases h'⟩
  · rename_i s h
    obtain ⟨-, rfl⟩ := find_some h
    split
    · rename_i ch hp
      have only : ∀ s' ch', find w.state.slots s.key = some s' → s'.phase = .live ch' →
          s' = s ∧ ch' = ch := by
        intro s' ch' h1 h2
        rw [h] at h1; cases h1; rw [hp] at h2; cases h2; exact ⟨rfl, rfl⟩
      split
      · rename_i hc
        refine .inl ⟨rfl, fun s' ch' h1 h2 => ?_⟩
        obtain ⟨rfl, rfl⟩ := only s' ch' h1 h2
        exact hc.imp_right (.imp_right .inl)
      · rename_i hc
        simp only [not_or, Bool.not_eq_true, Bool.not_eq_false] at hc
        dsimp only
        split
        · rename_i hn
          refine .inl ⟨rfl, fun s' ch' h1 h2 => ?_⟩
          obtain ⟨rfl, rfl⟩ := only s' ch' h1 h2
          exact .inr (.inr (.inr (.inl hn)))
        · rename_i p hs
          split
          · rename_i e he
            refine .inl ⟨rfl, fun s' ch' h1 h2 => ?_⟩
            obtain ⟨rfl, rfl⟩ := only s' ch' h1 h2
            exact .inr (.inr (.inr (.inr ⟨p, e, hs, he⟩)))
          · rename_i b hb
            exact .inr ⟨s, ch, p, b, h, hp, hc.1, hc.2.1, hc.2.2, hs, hb, rfl⟩
    · rename_i hn
      refine .inl ⟨rfl, fun s' ch' h1 h2 => ?_⟩
      rw [h] at h1; cases h1; exact absurd h2 (hn ch')

end Step

/-! ## The loss of the device -/

section Loss

variable {lim : Limits}

/-- The session remembers that the device was lost. -/
theorem lost_event (s : Audio.Session lim) (ev : Audio.Event) (h : s.lost.isSome = true) :
    (s.event ev).session.lost.isSome = true := by
  rcases s.event_cases ev with ⟨r, rfl, e⟩ | ⟨k, _, _, e⟩ | ⟨x, hx, _, hc, e⟩ <;> rw [e]
  · rfl
  · show (s.before ev).lost.isSome = true; rw [(s.before_eq ev).2.2.1]; exact h
  · show (s.before ev).lost.isSome = true; rw [(s.before_eq ev).2.2.1]; exact h

/-- So it does over the requests of the app. -/
theorem lost_handle (s : Audio.Session lim) (r : Audio.Request) (h : s.lost.isSome = true) :
    (s.handle r).session.lost.isSome = true := by
  rcases s.handle_cases r with ⟨_, h2, e⟩ | ⟨id, spec, cfg, rfl, _, e⟩ | ⟨x, hx, hr, e, _⟩ <;> rw [e]
  · rw [s.absent_session h2]; exact h
  · rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, _, _, _, h8, _⟩
    · rw [h4]; exact h
    · rw [h8]; exact h
  · exact h

namespace Step

/-- What a part of a step does to the device: it goes on, or it is lost in this part, with a
reason that the session gets too. A lost device stays lost and gets no streams. -/
def Onward (w v : Step lim) : Prop :=
  (v.state.over = w.state.over ∧ v.lost = w.lost ∧
    (w.state.over = true → w.state.slots = [] → v.state.slots = []) ∧
    (w.state.session.lost.isSome = true → v.state.session.lost.isSome = true)) ∨
  (w.state.over = false ∧ v.state.over = true ∧ v.state.slots = [] ∧
    v.state.session.lost.isSome = true ∧ ∃ reason, v.lost = some reason)

/-- Nothing changed. -/
theorem Onward.refl (w : Step lim) : Onward w w := .inl ⟨rfl, rfl, fun _ h => h, id⟩

/-- One after the other. -/
theorem Onward.trans {u v w : Step lim} (a : Onward u v) (b : Onward v w) : Onward u w := by
  rcases a with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, r, a5⟩
  · rcases b with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩
    · exact .inl ⟨b1.trans a1, b2.trans a2, fun h h' => b3 (a1.trans h) (a3 h h'), b4 ∘ a4⟩
    · exact .inr ⟨a1 ▸ b1, b2⟩
  · rcases b with ⟨b1, b2, b3, b4⟩ | ⟨b1, _⟩
    · exact .inr ⟨a1, b1.trans a2, b3 a2 a3, b4 a4, r, b2.trans a5⟩
    · rw [a2] at b1; cases b1

/-- A run of onward steps is onward. -/
theorem Onward.fold {α : Type} {f : Step lim → α → Step lim} (h : ∀ w a, Onward w (f w a))
    (l : List α) (w : Step lim) : Onward w (l.foldl f w) := by
  induction l generalizing w with
  | nil => exact .refl w
  | cons a l ih => exact (h w a).trans (ih _)

/-- A part that only changes slots. -/
theorem onward_slots (w : Step lim) (l : List Slot) (h : w.state.slots = [] → l = []) :
    Onward w (w.withSlots l) := .inl ⟨rfl, rfl, fun _ => h, id⟩

/-- The empty table stays empty. -/
theorem put_nil (l : List Slot) (x : Slot) (h : l = []) : put l x = [] := by rw [h]; rfl

/-- The empty table stays empty. -/
theorem drop_nil (l : List Slot) (k : StreamKey) (h : l = []) : drop l k = [] := by rw [h]; rfl

/-- The device stays as it is or is lost over one action of the session. -/
theorem onward_pass (w : Step lim) (a : Action) : Onward w (w.pass a) := by
  unfold pass
  split
  · split
    · exact .refl w
    · exact w.onward_slots _ (put_nil _ _)
  · exact .refl w

/-- The device stays as it is or is lost over one order of the session. -/
theorem onward_order (w : Step lim) (a : Action) : Onward w (w.order a) := by
  unfold order
  split
  · split
    · exact .refl w
    · rename_i h
      exact .inl ⟨rfl, rfl, fun h' => absurd h' h, id⟩
  · exact w.onward_pass a

/-- The device stays as it is or is lost over telling the session an event. -/
theorem onward_tell (w : Step lim) (ev : Audio.Event) : Onward w (w.tell ev) :=
  Onward.trans (v := { w with
      state := { w.state with session := (w.state.session.event ev).session }
      log := w.log ++ (w.state.session.event ev).log.toList })
    (.inl ⟨rfl, rfl, fun _ h => h, lost_event _ _⟩) (.fold onward_pass _ _)

/-- The device stays as it is or is lost over losing the device. -/
theorem onward_lose (w : Step lim) (r : String) : Onward w (w.lose r) := by
  unfold lose
  split
  · exact .refl w
  · rename_i h
    exact .inr ⟨by simpa using h, rfl, rfl, rfl, r, rfl⟩

/-- The device stays as it is or is lost over the end of a stream. -/
theorem onward_gone (w : Step lim) (s : Slot) (ev : Audio.Event) : Onward w (w.gone s ev) := by
  unfold gone
  dsimp only
  split
  · exact w.onward_slots _ (drop_nil _ _)
  · exact (w.onward_slots _ (drop_nil _ _)).trans (onward_tell _ _)

/-- The device stays as it is or is lost over giving a stream up. -/
theorem onward_forsake (w : Step lim) (s : Slot) (r : String) : Onward w (w.forsake s r) := by
  unfold forsake
  split
  · exact .refl w
  · exact (w.onward_slots _ (put_nil _ _)).trans (onward_tell _ _)

/-- The device stays as it is or is lost over a creation reply. -/
theorem onward_created (w : Step lim) (k : StreamKey) (c : CreatedStream) :
    Onward w (w.created k c) := by
  unfold created
  split
  · split
    · dsimp only
      split
      · split
        · exact w.onward_slots _ (put_nil _ _)
        · exact (w.onward_slots _ (put_nil _ _)).trans (onward_tell _ _)
      · exact (w.onward_slots _ (put_nil _ _)).trans (onward_forsake _ _ _)
    · exact w.onward_lose _
  · exact w.onward_lose _

/-- The device stays as it is or is lost over the answer to another request. -/
theorem onward_done (w : Step lim) (k : StreamKey) (c : Request.Command) :
    Onward w (w.done k c) := by
  unfold done
  repeat' split
  all_goals first
    | exact .refl w | exact w.onward_slots _ (put_nil _ _) | exact w.onward_gone _ _

/-- The device stays as it is or is lost over an error of the server. -/
theorem onward_refused (w : Step lim) (k : StreamKey) (c : Request.Command) (code : UInt32) :
    Onward w (w.refused k c code) := by
  unfold refused
  repeat' split
  all_goals first | exact .refl w | exact w.onward_gone _ _ | exact w.onward_forsake _ _

/-- The device stays as it is or is lost over an unsolicited message. -/
theorem onward_notice (w : Step lim) (m : ServerMessage) : Onward w (w.notice m) := by
  unfold notice
  repeat' split
  all_goals first
    | exact .refl w | exact w.onward_slots _ (put_nil _ _) | exact w.onward_gone _ _
    | exact (w.onward_slots _ (put_nil _ _)).trans (onward_tell _ _)

/-- The device stays as it is or is lost over what the client says. -/
theorem onward_hear (w : Step lim) (ev : Client.Event StreamKey) : Onward w (w.hear ev) := by
  unfold hear
  split
  · exact .refl w
  · split
    · exact .refl w
    · exact .refl w
    · exact w.onward_created _ _
    · exact w.onward_done _ _
    · exact w.onward_done _ _
    · exact w.onward_refused _ _ _
    · exact w.onward_notice _
    · split
      · exact .refl w
      · exact w.onward_lose _

/-- The device stays as it is or is lost over one request. -/
theorem onward_ask (w : Step lim) (k : StreamKey) (r : Request) (l : List Slot)
    (h : w.state.slots = [] → l = []) : Onward w (w.ask k r l) := by
  unfold ask
  split
  · exact .inl ⟨rfl, rfl, fun _ => h, id⟩
  · exact w.onward_lose _

/-- The device stays as it is or is lost over the creation request. -/
theorem onward_create (w : Step lim) (s : Slot) : Onward w (w.create s) := by
  unfold create
  dsimp only
  split
  · exact .inl ⟨rfl, rfl, fun _ => put_nil _ _, id⟩
  · exact w.onward_gone _ _

/-- The device stays as it is or is lost over the deletion. -/
theorem onward_delete (w : Step lim) (s : Slot) (ch : Channel) : Onward w (w.delete s ch) := by
  unfold delete
  exact w.onward_ask _ _ _ fun h => by split <;> (rw [h]; rfl)

/-- The device stays as it is or is lost over the control requests. -/
theorem onward_control (w : Step lim) (s : Slot) (ch : Channel) : Onward w (w.control s ch) := by
  unfold control
  dsimp only
  repeat' split
  all_goals first | exact .refl w | exact w.onward_ask _ _ _ (put_nil _ _)

/-- The device stays as it is or is lost over the sound of a stream. -/
theorem onward_pump (fuel : Nat) (w : Step lim) (k : StreamKey) : Onward w (pump fuel w k) := by
  induction fuel generalizing w with
  | zero => exact .refl w
  | succ fuel ih =>
    rcases pump_succ fuel w k with ⟨e, _⟩ | ⟨s, ch, p, b, _, _, _, _, _, _, _, e⟩ <;> rw [e]
    · exact .refl w
    · refine Onward.trans ?_ ((Onward.fold onward_pass _ _).trans (ih _))
      exact .inl ⟨rfl, rfl, fun _ => put_nil _ _, lost_event _ _⟩

/-- The device stays as it is or is lost over the end of a stream's sound. -/
theorem onward_finish (w : Step lim) (k : StreamKey) : Onward w (w.finish k) := by
  unfold finish
  repeat' split
  all_goals first
    | exact .refl w | exact w.onward_ask _ _ _ (put_nil _ _) | exact w.onward_delete _ _

/-- The device stays as it is or is lost over serving one stream. -/
theorem onward_serve (w : Step lim) (k : StreamKey) : Onward w (w.serve k) := by
  unfold serve
  repeat' split
  all_goals first
    | exact .refl w | exact w.onward_gone _ _ | exact w.onward_create _ | exact w.onward_delete _ _
    | exact (w.onward_control _ _).trans ((onward_pump _ _ _).trans (onward_finish _ _))

/-- The device stays as it is or is lost over serving the table. -/
theorem onward_settle (w : Step lim) : Onward w w.settle := .fold onward_serve _ _

end Step

/-- One input keeps the device or loses it with a reason. -/
theorem State.onward_step (s : State lim) (i : Input) : Step.Onward { state := s } (s.step i) := by
  refine Step.Onward.trans ?_ (s.takeIn i).onward_settle
  cases i with
  | request r =>
    exact Step.Onward.trans (v := { state := { s with session := (s.session.handle r).session }
                                    answer := (s.session.handle r).answer
                                    log := (s.session.handle r).log.toList })
      (.inl ⟨rfl, rfl, fun _ h => h, lost_handle _ _⟩) (.fold Step.onward_order _ _)
  | receive b =>
    simp only [takeIn]
    split
    · exact .refl _
    · exact Step.Onward.trans (v := { state := { s with client := (s.client.receive b).state }
                                      heard := (s.client.receive b).events.toList
                                      hello := (s.client.receive b).send
                                      send := (s.client.receive b).send })
        (.inl ⟨rfl, rfl, fun _ h => h, id⟩) (.fold Step.onward_hear _ _)
  | disconnect =>
    exact Step.Onward.trans (v := { state := { s with client := s.client.disconnect.state }
                                    heard := s.client.disconnect.events.toList })
      (.inl ⟨rfl, rfl, fun _ h => h, id⟩) (.fold Step.onward_hear _ _)
  | lose r => exact Step.onward_lose _ _
  | expire k r =>
    simp only [takeIn]
    repeat' split
    all_goals first
      | exact .refl _ | exact Step.onward_gone _ _ _ | exact Step.onward_forsake _ _ _
  | reconnect c =>
    unfold takeIn
    dsimp only
    split
    · split
      · exact .inl ⟨rfl, rfl, fun _ h => h, id⟩
      · exact Step.onward_lose _ _
    · exact .refl _
  | silent ev =>
    unfold takeIn
    dsimp only
    split
    · exact .refl _
    · split
      · exact .refl _
      · exact .inl ⟨rfl, rfl, fun _ h => h, lost_event _ _⟩
  | measure k =>
    simp only [takeIn]
    repeat' split
    all_goals first | exact .refl _ | exact .inl ⟨rfl, rfl, fun _ => Step.put_nil _ _, id⟩
  | release k =>
    simp only [takeIn]
    repeat' split
    all_goals first | exact .refl _ | exact .inl ⟨rfl, rfl, fun _ => Step.put_nil _ _, id⟩

/-- Without slots nothing is sent. -/
theorem Step.settle_nil (w : Step lim) (h : w.state.slots = []) : w.settle = w := by
  unfold settle; rw [h]; rfl

/-- What the app orders of a lost device goes to the silent one. -/
theorem Step.over_orders (l : List Action) (w : Step lim) (h : w.state.over = true)
    (hs : w.state.slots = []) : l.foldl order w = { w with silent := w.silent ++ l } := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    have e : w.order a = { w with silent := w.silent ++ [a] } := by
      unfold order
      split
      · simp only [h, ↓reduceIte]
      · unfold pass; rw [hs]; rfl
    rw [List.foldl_cons, e]
    exact (ih { w with silent := w.silent ++ [a] } h hs).trans (by simp)

/-- A lost device sends nothing, whatever the input. -/
theorem State.step_over (s : State lim) (i : Input) (h : s.over = true) (hs : s.slots = []) :
    (s.step i).packets = #[] ∧ (s.step i).send = .empty ∧ (s.step i).state.over = true ∧
      (s.step i).lost = none := by
  have fin (w : Step lim) (e : s.takeIn i = w) (h1 : w.state.slots = [])
      (h2 : w.packets = #[] ∧ w.send = .empty ∧ w.state.over = true ∧ w.lost = none) :
      (s.step i).packets = #[] ∧ (s.step i).send = .empty ∧ (s.step i).state.over = true ∧
        (s.step i).lost = none := by
    unfold step; rw [e, w.settle_nil h1]; exact h2
  cases i with
  | request r => exact fin _ (Step.over_orders _ _ h hs) hs ⟨rfl, rfl, h, rfl⟩
  | receive b => exact fin { state := s } (by simp only [takeIn, h, ↓reduceIte]) hs ⟨rfl, rfl, h, rfl⟩
  | disconnect =>
    refine fin { state := { s with client := s.client.disconnect.state }
                 heard := s.client.disconnect.events.toList } ?_ hs ⟨rfl, rfl, h, rfl⟩
    simp only [takeIn]
    generalize s.client.disconnect.events.toList = l
    suffices H : ∀ (l : List _) (w : Step lim), w.state.over = true → l.foldl Step.hear w = w from
      H l _ h
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih =>
      intro w hw
      have e : w.hear a = w := by unfold Step.hear; simp only [hw, ↓reduceIte]
      rw [List.foldl_cons, e, ih w hw]
  | lose r =>
    exact fin { state := s } (by simp only [takeIn, Step.lose, h, ↓reduceIte]) hs ⟨rfl, rfl, h, rfl⟩
  | expire k r =>
    exact fin { state := s } (by simp only [takeIn, hs]; rfl) hs ⟨rfl, rfl, h, rfl⟩
  | reconnect c =>
    exact fin { state := s } (by simp [takeIn, h]) hs ⟨rfl, rfl, h, rfl⟩
  | silent ev =>
    simp only [step, takeIn]
    split
    · rw [Step.settle_nil _ hs]; exact ⟨rfl, rfl, h, rfl⟩
    · split <;> (rw [Step.settle_nil _ hs]; exact ⟨rfl, rfl, h, rfl⟩)
  | measure k => exact fin { state := s } (by simp only [takeIn, hs]; rfl) hs ⟨rfl, rfl, h, rfl⟩
  | release k => exact fin { state := s } (by simp only [takeIn, hs]; rfl) hs ⟨rfl, rfl, h, rfl⟩

end Loss

/-! ## Unsolicited messages -/

section Notices

variable {lim : Limits}

/-- Every action an event causes is about the stream of the event. -/
theorem event_own (s : Audio.Session lim) {ev : Audio.Event} {k : StreamKey}
    (hk : ev.key? = some k) : ∀ a ∈ (s.event ev).actions, a.key = k := by
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, e⟩ | ⟨x, hx, hkx, hc, e⟩
  · cases hk
  · rw [e]; exact fun a ha => nomatch ha
  · rw [e]
    intro a ha
    have := (Audio.Session.tells_device x ev).own a ha
    rw [hk] at hkx
    exact this.trans (Option.some.inj hkx).symm

/-- After a removal the key has no slot. -/
theorem find_drop (l : List Slot) (k : StreamKey) : find (drop l k) k = none := by
  unfold find drop
  rw [List.find?_eq_none]
  intro x hx
  simpa using (List.mem_filter.mp hx).2

namespace Step

/-- Actions about streams that are not on the server go to the silent device. -/
theorem pass_absent (l : List Action) (w : Step lim)
    (h : ∀ a ∈ l, find w.state.slots a.key = none) :
    l.foldl pass w = { w with silent := w.silent ++ l } := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    have e : w.pass a = { w with silent := w.silent ++ [a] } := by
      unfold pass; rw [h a (List.mem_cons_self ..)]
    rw [List.foldl_cons, e]
    exact (ih { w with silent := w.silent ++ [a] } fun a ha => h a (List.mem_cons_of_mem _ ha)).trans
      (by simp)

/-- What it does when a stream is gone from the server: the slot goes, and the session hears of
it and describes the stream for the silent device. -/
theorem gone_eq (w : Step lim) (s : Slot) {ev : Audio.Event} (hk : ev.key? = some s.key) :
    w.gone s ev = if s.forsaken then w.withSlots (drop w.state.slots s.key) else
      { w with
        state :=
          { w.state with
            session := (w.state.session.event ev).session, slots := drop w.state.slots s.key }
        silent := w.silent ++ (w.state.session.event ev).actions
        log := w.log ++ (w.state.session.event ev).log.toList } := by
  unfold gone
  dsimp only
  split
  · rfl
  · unfold tell
    refine pass_absent _ _ fun a ha => ?_
    rw [event_own _ hk a ha]
    exact find_drop _ _

/-- An underflow gives the device nothing to do. -/
theorem underflow_actions (s : Audio.Session lim) (k : StreamKey) :
    (s.event (.underflow k)).actions = [] := by
  rcases s.event_cases (.underflow k) with ⟨r, h, _⟩ | ⟨_, _, _, e⟩ | ⟨x, hx, hkx, hc, e⟩
  · cases h
  · rw [e]
  · rw [e]; rfl

/-- So telling the session of one changes the session only. -/
theorem tell_underflow (w : Step lim) (k : StreamKey) : w.tell (.underflow k) =
    { w with
      state := { w.state with session := (w.state.session.event (.underflow k)).session }
      log := w.log ++ (w.state.session.event (.underflow k)).log.toList } := by
  unfold tell
  dsimp only
  rw [underflow_actions]
  rfl

end Step

/-- What receiving one notice does before anything is sent. -/
theorem State.takeIn_notice (s : State lim) (b : ByteArray) (m : ServerMessage)
    (h : s.over = false) (hm : (s.client.receive b).events = #[.notice m]) :
    s.takeIn (.receive b) = Step.notice
      { state := { s with client := (s.client.receive b).state }, heard := [.notice m]
        hello := (s.client.receive b).send, send := (s.client.receive b).send } m := by
  simp only [takeIn, h, hm, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil,
    Step.hear]

end Notices

/-! ## The bytes of the handshake -/

/-- What goes before the packets of a step is what the client sends of itself. -/
theorem State.hello_step {lim : Limits} (s : State lim) (i : Input)
    (k : Step.Kept (s.takeIn i) (s.step i)) : (s.step i).hello = .empty ∨
      (∃ b, i = .receive b ∧ s.over = false ∧ (s.step i).hello = (s.client.receive b).send) ∨
      ∃ (cookie : Cookie) (c : Client.State lim StreamKey), i = .reconnect cookie ∧
        Client.start lim s.config.client cookie = .ok (c, (s.step i).hello) := by
  rw [show (s.step i).hello = (s.takeIn i).hello from k.2.2.2]
  cases i with
  | request r => exact .inl (Step.Quiet.fold Step.quiet_order _ _).1.2.2.2
  | receive b =>
    simp only [takeIn]
    split
    · exact .inl rfl
    · rename_i h
      exact .inr (.inl ⟨b, rfl, by simpa using h, (Step.Quiet.fold Step.quiet_hear _ _).1.2.2.2⟩)
  | disconnect => exact .inl (Step.Quiet.fold Step.quiet_hear _ _).1.2.2.2
  | lose r => exact .inl (Step.quiet_lose _ _).1.2.2.2
  | expire k r =>
    left
    simp only [takeIn]
    repeat' split
    all_goals first
      | rfl | exact (Step.quiet_gone _ _ _).1.2.2.2 | exact (Step.quiet_forsake _ _ _).1.2.2.2
  | reconnect c =>
    simp only [takeIn]
    split
    · split
      · rename_i h; exact .inr (.inr ⟨c, _, rfl, h⟩)
      · exact .inl (Step.quiet_lose _ _).1.2.2.2
    · exact .inl rfl
  | silent ev =>
    left
    simp only [takeIn]
    repeat' split
    all_goals rfl
  | measure k =>
    left
    simp only [takeIn]
    repeat' split
    all_goals rfl
  | release k =>
    left
    simp only [takeIn]
    repeat' split
    all_goals rfl

/-! ## What the client may say -/

section Answers

variable {lim : Limits} {κ : Type}

/-- A reply has the body its request calls for: a creation reply answers a creation, and its
channel is not the one of the control packets. -/
def FineEvent : Client.Event κ → Prop
  | .reply e body => ((∃ c, body = .created c) ↔ e.command = .create) ∧
      ∀ c, body = .created c → c.channel ≠ Frame.controlChannel
  | _ => True

/-- A failure is a fine event. -/
theorem fine_fail (r : Client.Failure) :
    ∀ ev ∈ (Client.Out.fail r : Client.Out κ).events, FineEvent ev := by
  intro ev h
  rw [Array.mem_singleton.mp h]
  trivial

/-- What one frame does: fine events, and a ready client stays ready or fails. -/
theorem fine_handle (p : Client.Phase κ) (f : Frame) :
    (∀ ev ∈ (Client.handle lim p f).events, FineEvent ev) ∧
      (p.isReady = true → (Client.handle lim p f).phase.isReady = true ∨
        (Client.handle lim p f).phase.isFailed = true) := by
  have none_ (q : Client.Phase κ) : ∀ ev ∈ ({ phase := q } : Client.Out κ).events, FineEvent ev :=
    fun _ h => absurd h (Array.not_mem_empty _)
  have failing (r : Client.Failure) : (∀ ev ∈ (Client.Out.fail r : Client.Out κ).events, FineEvent ev) ∧
      (p.isReady = true → (Client.Out.fail r : Client.Out κ).phase.isReady = true ∨
        (Client.Out.fail r : Client.Out κ).phase.isFailed = true) := ⟨fine_fail r, fun _ => .inr rfl⟩
  have single (q : Client.Phase κ) (ev : Client.Event κ) (b : ByteArray) (h : FineEvent ev) :
      ∀ ev' ∈ (Client.Out.mk q #[ev] b).events, FineEvent ev' :=
    fun _ h' => by rw [Array.mem_singleton.mp h']; exact h
  unfold Client.handle
  split
  · exact ⟨none_ p, .inl⟩
  · split
    · exact failing _
    · exact ⟨none_ p, .inl⟩
    · unfold Client.onReply
      split
      · repeat' split
        all_goals first | exact failing _ | exact ⟨single _ _ _ trivial, nofun⟩
      · repeat' split
        all_goals first | exact failing _ | exact ⟨single _ _ _ trivial, nofun⟩
      · split
        · exact failing _
        · split
          · rename_i e _ _ body hb
            refine ⟨single _ _ _ ?_, fun _ => .inl rfl⟩
            have hs := (decodeReply_iff.mp hb).1
            have hv := decodeReply_valid hb
            constructor
            · constructor
              · rintro ⟨c, rfl⟩
                cases hc : e.command <;> rw [hc] at hs <;> first | rfl | cases hs
              · intro hc
                rw [hc] at hs
                cases body <;> first | exact ⟨_, rfl⟩ | cases hs
            · rintro c rfl
              exact hv.1
          · exact failing _
      · exact ⟨none_ _, nofun⟩
    · unfold Client.onError
      repeat' split
      all_goals first
        | exact failing _ | exact ⟨single _ _ _ trivial, fun _ => .inl rfl⟩ | exact ⟨none_ _, nofun⟩
    · exact ⟨single _ _ _ trivial, .inl⟩

/-- What any input does: fine events, and a ready client stays ready or fails. -/
theorem fine_receive (s : Client.State lim κ) (b : ByteArray) :
    (∀ ev ∈ (s.receive b).events, FineEvent ev) ∧
      (s.phase.isReady = true → (s.receive b).state.phase.isReady = true ∨
        (s.receive b).state.phase.isFailed = true) := by
  obtain ⟨h1, -, h3, -⟩ := s.receive_eq b
  rw [h1, h3]
  have runs (fs : List Frame) (p : Client.Phase κ) :
      (∀ ev ∈ (Client.run lim p fs).events, FineEvent ev) ∧
        (p.isReady = true → (Client.run lim p fs).phase.isReady = true ∨
          (Client.run lim p fs).phase.isFailed = true) := by
    induction fs generalizing p with
    | nil => exact ⟨fun _ h => absurd h (Array.not_mem_empty _), .inl⟩
    | cons f fs ih =>
      obtain ⟨a1, a2⟩ := fine_handle (lim := lim) p f
      obtain ⟨b1, b2⟩ := ih (Client.handle lim p f).phase
      rw [Client.run_cons]
      refine ⟨fun ev h => (Array.mem_append.mp h).elim (a1 ev) (b1 ev), fun h => ?_⟩
      rcases a2 h with h | h
      · exact b2 h
      · obtain ⟨r, hr⟩ := Client.Phase.isFailed_iff.mp h
        show (Client.run lim (Client.handle lim p f).phase fs).phase.isReady = true ∨
          (Client.run lim (Client.handle lim p f).phase fs).phase.isFailed = true
        rw [hr, Client.run_failed]; exact .inr rfl
  obtain ⟨a1, a2⟩ := runs (Client.frames lim (s.buffer ++ b)).1 s.phase
  unfold Client.finish
  split
  · exact ⟨a1, a2⟩
  · split
    · exact ⟨a1, a2⟩
    · refine ⟨fun ev h => ?_, fun _ => .inr rfl⟩
      rcases Array.mem_append.mp h with h | h
      · exact a1 ev h
      · exact fine_fail _ ev h

/-- A client that becomes ready says so. -/
theorem ready_event (s : Client.State lim κ) (b : ByteArray) (h : s.phase.isReady = false)
    (h' : (s.receive b).state.phase.isReady = true) :
    ∃ i, .ready i ∈ (s.receive b).events := by
  obtain ⟨h1, -, h3, -⟩ := s.receive_eq b
  rw [h1] at h'
  rw [h3]
  have one (p : Client.Phase κ) (f : Frame) (h : p.isReady = false)
      (h' : (Client.handle lim p f).phase.isReady = true) :
      ∃ i, .ready i ∈ (Client.handle lim p f).events := by
    unfold Client.handle at h' ⊢
    split at h'
    · rw [h] at h'; cases h'
    · split at h'
      · cases h'
      · rw [h] at h'; cases h'
      · unfold Client.onReply at h' ⊢
        cases p with
        | authenticating z b =>
          dsimp only at h'
          repeat' split at h'
          all_goals cases h'
        | naming =>
          dsimp only at h' ⊢
          split at h'
          · split at h'
            · rename_i i hi
              simp_all
            · cases h'
            · cases h'
          · cases h'
        | ready n l => cases h
        | failed r => cases h'
      · unfold Client.onError at h'
        cases p with
        | ready n l => cases h
        | failed r => cases h'
        | _ => dsimp only at h'; split at h' <;> cases h'
      · rw [h] at h'; cases h'
  have runs (fs : List Frame) (p : Client.Phase κ) (h : p.isReady = false)
      (h' : (Client.run lim p fs).phase.isReady = true) :
      ∃ i, .ready i ∈ (Client.run lim p fs).events := by
    induction fs generalizing p with
    | nil => rw [show (Client.run lim p []).phase = p from rfl, h] at h'; cases h'
    | cons f fs ih =>
      rw [Client.run_cons] at h' ⊢
      cases hr : (Client.handle lim p f).phase.isReady with
      | true => exact (one p f h hr).imp fun _ h => Array.mem_append_left _ h
      | false => exact (ih _ hr h').imp fun _ h => Array.mem_append_right _ h
  unfold Client.finish at h' ⊢
  revert h'
  split
  · exact runs _ _ h
  · split
    · exact runs _ _ h
    · exact nofun

/-- A client that is not ready has no request of the caller outstanding. -/
theorem pending_nil {p : Client.Phase κ} (h : p.isReady = false) : p.pending = [] := by
  cases p <;> first | rfl | cases h

end Answers

/-! ## What the server owes an answer to -/

section Owing

variable {lim : Limits}

/-- An outstanding request about a stream. -/
abbrev Pending := Client.Entry StreamKey

/-- How many requests about a stream are among these. -/
def owed (l : List Pending) (k : StreamKey) : Nat := l.countP fun e => e.key == k

/-- The order does not matter. -/
theorem owed_perm {l m : List Pending} (h : l.Perm m) (k : StreamKey) : owed l k = owed m k :=
  h.countP_eq _

/-- One request more. -/
theorem owed_cons (e : Pending) (l : List Pending) (k : StreamKey) :
    owed (e :: l) k = owed l k + if e.key = k then 1 else 0 := by
  unfold owed
  rw [List.countP_cons]
  by_cases h : e.key = k <;> simp [h]

/-- A request in the list is counted. -/
theorem owed_pos {l : List Pending} {e : Pending} (h : e ∈ l) : 0 < owed l e.key :=
  List.countP_pos_iff.mpr ⟨e, h, by simp⟩

/-- What is counted is in the list. -/
theorem mem_of_owed {l : List Pending} {k : StreamKey} (h : 0 < owed l k) : ∃ e ∈ l, e.key = k := by
  obtain ⟨e, he, hk⟩ := List.countP_pos_iff.mp h
  exact ⟨e, he, by simpa using hk⟩

/-- The requests outstanding for a slot, by its phase. A live stream whose request was refused is
only waiting for its deletion, so there the count may be lower. -/
def Slot.Owes (l : List Pending) (x : Slot) : Prop :=
  match x.phase with
  | .wanted => owed l x.key = 0
  | .creating _ => owed l x.key = 1 ∧ ∀ e ∈ l, e.key = x.key → e.command = .create
  | .live ch => ch.number ≠ Frame.controlChannel ∧
      (∀ e ∈ l, e.key = x.key → e.command ≠ .create ∧ e.command ≠ .delete) ∧
      if ch.busy then owed l x.key = 1 ∨ (x.ending = .now ∧ owed l x.key = 0) else owed l x.key = 0
  | .deleting => ∃ e ∈ l, e.key = x.key ∧ e.command = .delete

/-- What holds between the table, the session and the requests that wait for an answer. `acts` are
actions of the session that are still to be done. -/
structure Owed (acts : List Action) (l : List Pending) (st : State lim) : Prop where
  /-- Each key has at most one slot. -/
  keys : (st.slots.map Slot.key).Nodup
  /-- The keys were given out by the session. -/
  given : ∀ x ∈ st.slots, x.key < st.session.nextKey
  /-- So were those of the requests. -/
  known : ∀ e ∈ l, e.key < st.session.nextKey
  /-- What is outstanding for each slot. -/
  slots : ∀ x ∈ st.slots, x.Owes l
  /-- At most two requests are outstanding for a stream. -/
  most : ∀ k, owed l k ≤ 2
  /-- A stream that has ended in the session is ending on the server. -/
  ends : ∀ x ∈ st.slots, x.forsaken = false → x.key ∈ st.session.leaving →
    x.ending ≠ .no ∨ .drain x.key ∈ acts ∨ .close x.key ∈ acts
  /-- A stream that has failed only waits for its deletion. -/
  gone : ∀ x ∈ st.slots, x.forsaken = true → x.ending = .now
  /-- A lost device has no streams. -/
  ended : st.over = true → st.slots = []

/-- Slots with the same key and the same outstanding requests. -/
theorem Slot.Owes.same {l : List Pending} {x y : Slot} (h : x.Owes l) (hk : y.key = x.key)
    (hn : x.ending = .now → y.ending = .now)
    (hp : y.phase = x.phase ∨ ∃ a b, x.phase = .live a ∧ y.phase = .live b ∧ b.number = a.number ∧
      b.busy = a.busy) : y.Owes l := by
  unfold Slot.Owes at h ⊢
  rcases hp with hp | ⟨a, b, h1, h2, h3, h4⟩
  · rw [hp, hk]
    split <;> rename_i he <;> rw [he] at h
    · exact h
    · exact h
    · refine ⟨h.1, h.2.1, ?_⟩
      have := h.2.2
      split at this <;> rename_i hb
      · rw [ite_eq_left hb]; exact this.imp_right (And.imp_left hn)
      · rw [ite_eq_right hb]; exact this
    · exact h
  · rw [h1] at h
    rw [h2, hk]
    refine ⟨by rw [h3]; exact h.1, h.2.1, ?_⟩
    have := h.2.2
    show if b.busy then _ else _
    rw [h4]
    split at this <;> rename_i hb
    · rw [ite_eq_left hb]; exact this.imp_right (And.imp_left hn)
    · rw [ite_eq_right hb]; exact this

/-- An answer for another stream changes nothing for this one. -/
theorem Slot.Owes.other {l m : List Pending} {x : Slot} (h : x.Owes l)
    (hc : owed m x.key = owed l x.key) (h1 : ∀ e ∈ m, e.key = x.key → e ∈ l)
    (h2 : ∀ e ∈ l, e.key = x.key → e.command = .delete → e ∈ m) : x.Owes m := by
  unfold Slot.Owes at h ⊢
  rw [hc]
  split <;> rename_i he <;> rw [he] at h
  · exact h
  · exact ⟨h.1, fun e he hk => h.2 e (h1 e he hk) hk⟩
  · exact ⟨h.1, fun e he hk => h.2.1 e (h1 e he hk) hk, h.2.2⟩
  · obtain ⟨e, he, hk, hd⟩ := h; exact ⟨e, h2 e he hk hd, hk, hd⟩

/-- Wishes keep the phase, the number and whether a request is outstanding. -/
theorem wish_phase (s : Slot) (a : Action) : (s.ending = .now → (s.wish a).ending = .now) ∧
    ((s.wish a).phase = s.phase ∨ ∃ x y, s.phase = .live x ∧ (s.wish a).phase = .live y ∧
      y.number = x.number ∧ y.busy = x.busy) := by
  cases a with
  | flush k =>
    simp only [Slot.wish]
    split
    · rename_i h; exact ⟨id, .inr ⟨_, _, h, rfl, rfl, rfl⟩⟩
    · exact ⟨id, .inl rfl⟩
  | drain k =>
    simp only [Slot.wish]
    split
    · exact ⟨id, .inl rfl⟩
    · rename_i h; exact ⟨fun h' => absurd h' h, .inl rfl⟩
  | close k => exact ⟨fun _ => rfl, .inl rfl⟩
  | _ => exact ⟨id, .inl rfl⟩

namespace Owed

variable {acts : List Action} {l m : List Pending} {st : State lim}

/-- Only the session, the slots and the loss matter. -/
theorem congr {t : State lim} (g : Owed acts l st) (h1 : t.session = st.session)
    (h2 : t.slots = st.slots) (h3 : t.over = st.over) : Owed acts l t := by
  obtain ⟨a, b, c, d, e, f, j, i⟩ := g
  exact ⟨h2 ▸ a, by rw [h1, h2]; exact b, by rw [h1]; exact c, h2 ▸ d, e, by rw [h1, h2]; exact f,
    h2 ▸ j, by rw [h2, h3]; exact i⟩

/-- Fewer slots are no harm. -/
theorem fewer (g : Owed acts l st) {xs : List Slot} (h : xs.Sublist st.slots) :
    Owed acts l { st with slots := xs } where
  keys := (h.map _).nodup g.keys
  given := fun x hx => g.given x (h.subset hx)
  known := g.known
  slots := fun x hx => g.slots x (h.subset hx)
  most := g.most
  ends := fun x hx => g.ends x (h.subset hx)
  gone := fun x hx => g.gone x (h.subset hx)
  ended := fun e => List.sublist_nil.mp (g.ended e ▸ h)

/-- One slot is replaced and the requests change: enough for the new slot and the others. -/
theorem put (g : Owed acts l st) {x y : Slot} (hx : x ∈ st.slots) (hk : y.key = x.key)
    (hm : ∀ e ∈ m, e ∈ l ∨ e.key = x.key) (most : ∀ k, owed m k ≤ 2)
    (others : ∀ z ∈ st.slots, z.key ≠ x.key → z.Owes l → z.Owes m) (own : y.Owes m)
    (he : y.forsaken = false → x.key ∈ st.session.leaving → y.ending ≠ .no ∨
      .drain x.key ∈ acts ∨ .close x.key ∈ acts)
    (hg : y.forsaken = true → y.ending = .now) :
    Owed acts m { st with slots := Playback.put st.slots y } where
  keys := by show ((Playback.put _ _).map _).Nodup; rw [keys_put]; exact g.keys
  given := by
    intro z hz
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · rw [hk]; exact g.given x hx
    · exact g.given z hz
  known := fun e h => (hm e h).elim (g.known e) fun h => h ▸ g.given x hx
  slots := by
    intro z hz
    rcases mem_put hz with rfl | ⟨hz, hn⟩
    · exact own
    · exact others z hz (hk ▸ hn) (g.slots z hz)
  most := most
  ends := by
    intro z hz hf hl
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · rw [hk] at hl ⊢; exact he hf hl
    · exact g.ends z hz hf hl
  gone := by
    intro z hz hf
    rcases mem_put hz with rfl | ⟨hz, _⟩
    · exact hg hf
    · exact g.gone z hz hf
  ended := fun h => by show Playback.put st.slots y = []; rw [g.ended h]; rfl

/-- One slot is replaced; the requests stay. -/
theorem put_same (g : Owed acts l st) {x y : Slot} (hx : x ∈ st.slots) (hk : y.key = x.key)
    (hf : y.forsaken = false → x.forsaken = false) (hn : x.ending ≠ .no → y.ending ≠ .no)
    (own : y.Owes l) (hg : y.forsaken = true → y.ending = .now) :
    Owed acts l { st with slots := Playback.put st.slots y } :=
  g.put hx hk (fun _ h => .inl h) g.most (fun _ _ _ h => h) own (fun h h' =>
    (g.ends x hx (hf h) h').imp_left hn) hg

/-- The session answers an event: what it asks for is still to be done. -/
theorem event (g : Owed [] l st) (ev : Audio.Event) :
    Owed (st.session.event ev).actions l { st with session := (st.session.event ev).session } where
  keys := g.keys
  given := fun x hx => Nat.lt_of_lt_of_le (g.given x hx) (st.session.step_nextKey (.device ev))
  known := fun e he => Nat.lt_of_lt_of_le (g.known e he) (st.session.step_nextKey (.device ev))
  slots := g.slots
  most := g.most
  ends := by
    intro x hx hf hl
    by_cases ho : x.key ∈ st.session.leaving
    · rcases g.ends x hx hf ho with h | h | h
      · exact .inl h
      · cases h
      · cases h
    · exact .inr ((st.session.told_step (.device ev) x.key).1 hl ho)
  gone := g.gone
  ended := g.ended

/-- An answer to a request about a stream that has no slot, or an idle one. -/
theorem answer (g : Owed [] l st) {e : Pending} (hp : l.Perm (e :: m))
    (hs : ∀ x ∈ st.slots, x.key = e.key → x.Owes m) : Owed [] m st where
  keys := g.keys
  given := g.given
  known := fun a ha => g.known a (hp.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  slots := fun x hx => by
    by_cases hk : x.key = e.key
    · exact hs x hx hk
    · refine (g.slots x hx).other ?_ ?_ ?_
      · rw [owed_perm hp, owed_cons, ite_eq_right (Ne.symm hk)]; rfl
      · exact fun a ha _ => hp.mem_iff.mpr (List.mem_cons_of_mem _ ha)
      · intro a ha hk' _
        rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl | h
        · exact absurd hk'.symm hk
        · exact h
  most := fun k => Nat.le_trans (by rw [owed_perm hp, owed_cons]; omega) (g.most k)
  ends := g.ends
  gone := g.gone
  ended := g.ended

end Owed

/-- An answer changes nothing for the streams it is not about. -/
theorem Slot.Owes.others {l m : List Pending} {e : Pending} (hp : l.Perm (e :: m)) {s z : Slot}
    (hk : s.key = e.key) (hn : z.key ≠ s.key) (h : z.Owes l) : z.Owes m := by
  have hn' : ¬ e.key = z.key := fun h => hn (h.symm.trans hk.symm)
  refine h.other ?_ (fun a ha _ => hp.mem_iff.mpr (List.mem_cons_of_mem _ ha)) ?_
  · rw [owed_perm hp, owed_cons, ite_eq_right hn']; rfl
  · intro a ha h' _
    rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl | h
    · exact absurd h' hn'
    · exact h

/-- What an answer leaves outstanding for its own stream. -/
theorem Slot.Owes.answered {l m : List Pending} {e : Pending} {x : Slot} (h : x.Owes l)
    (hp : l.Perm (e :: m)) (hk : x.key = e.key) :
    owed l x.key = owed m x.key + 1 ∧
    match x.phase with
    | .wanted => False
    | .creating _ => e.command = .create ∧ owed m x.key = 0
    | .live _ => e.command ≠ .create ∧ owed m x.key = 0
    | .deleting => e.command = .delete ∨ x.Owes m := by
  have hc : owed l x.key = owed m x.key + 1 := by
    rw [owed_perm hp, owed_cons, ite_eq_left hk.symm]
  have he : e ∈ l := hp.mem_iff.mpr (List.mem_cons_self ..)
  refine ⟨hc, ?_⟩
  unfold Slot.Owes at h ⊢
  split <;> rename_i hq <;> rw [hq] at h
  · dsimp only at h; omega
  · exact ⟨h.2 e he hk.symm, by have := h.1; omega⟩
  · refine ⟨(h.2.1 e he hk.symm).1, ?_⟩
    have := h.2.2
    split at this <;> omega
  · obtain ⟨a, ha, h1, h2⟩ := h
    rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl | h
    · exact .inl h2
    · exact .inr ⟨a, h, h1, h2⟩

namespace Step

variable {acts : List Action} {l m : List Pending} {w : Step lim}

/-- What is outstanding stays accounted for over one action of the session. -/
theorem owed_pass {a : Action} (g : Owed (a :: acts) l w.state) :
    Owed acts l (w.pass a).state := by
  -- The action is not one that ends the stream of `x`.
  have rest {x : Slot} (h : x.key ≠ a.key) (h' : x.ending ≠ .no ∨ .drain x.key ∈ a :: acts ∨
      .close x.key ∈ a :: acts) : x.ending ≠ .no ∨ .drain x.key ∈ acts ∨ .close x.key ∈ acts := by
    refine h'.imp_right (.imp ?_ ?_) <;>
      (intro h1; rcases List.mem_cons.mp h1 with h1 | h1; (exact absurd (by rw [← h1]; rfl) h); exact h1)
  unfold pass
  split
  · rename_i s hs
    obtain ⟨hs, hk⟩ := find_some hs
    split
    · rename_i hf
      refine { g with ends := fun x hx hxf hl => rest (fun h => ?_) (g.ends x hx hxf hl) }
      rw [eq_of_key g.keys hx hs (h.trans hk.symm), hf] at hxf; cases hxf
    · obtain ⟨h1, -, h3, -⟩ := wish_same s a
      obtain ⟨h5, h6⟩ := wish_phase s a
      constructor
      · show ((put _ _).map _).Nodup; rw [keys_put]; exact g.keys
      · intro x hx
        rcases mem_put hx with rfl | ⟨hx, _⟩
        · rw [h1]; exact g.given s hs
        · exact g.given x hx
      · exact g.known
      · intro x hx
        rcases mem_put hx with rfl | ⟨hx, _⟩
        · exact (g.slots s hs).same h1 h5 h6
        · exact g.slots x hx
      · exact g.most
      · intro x hx hxf hl
        rcases mem_put hx with rfl | ⟨hx, hn⟩
        · rw [h1] at hl ⊢
          rcases g.ends s hs (h3 ▸ hxf) hl with h | h | h
          · left
            cases a with
            | drain k => simp only [Slot.wish]; split <;> first | exact h | nofun
            | flush k => simp only [Slot.wish]; split <;> exact h
            | close k => nofun
            | _ => exact h
          · rcases List.mem_cons.mp h with h | h
            · left; rw [← h]; simp only [Slot.wish]; split
              · rename_i h'; rw [h']; nofun
              · nofun
            · exact .inr (.inl h)
          · rcases List.mem_cons.mp h with h | h
            · left; rw [← h]; nofun
            · exact .inr (.inr h)
        · exact rest (by rw [← hk, ← h1]; exact hn) (g.ends x hx hxf hl)
      · intro x hx hxf
        rcases mem_put hx with rfl | ⟨hx, _⟩
        · exact absurd (h3 ▸ hxf) ‹¬ s.forsaken = true›
        · exact g.gone x hx hxf
      · intro h; show put _ _ = []; rw [g.ended h]; rfl
  · rename_i hn
    exact { g with ends := fun x hx hxf hl => rest (find_none hn x hx) (g.ends x hx hxf hl) }

/-- What is outstanding stays accounted for over the actions of the session. -/
theorem owed_passes (as : List Action) {w : Step lim} (g : Owed as l w.state) :
    Owed [] l (as.foldl pass w).state := by
  induction as generalizing w with
  | nil => exact g
  | cons a as ih => exact ih (owed_pass g)

/-- What is outstanding stays accounted for over telling the session an event. -/
theorem owed_tell (g : Owed [] l w.state) (ev : Audio.Event) : Owed [] l (w.tell ev).state :=
  owed_passes _ (g.event ev)

/-- What is outstanding stays accounted for over losing the device. -/
theorem owed_lose (g : Owed [] l w.state) (hm : ∀ e ∈ m, e ∈ l) (hc : ∀ k, owed m k ≤ 2)
    (r : String) : Owed [] m (w.lose r).state := by
  unfold lose
  split
  · rename_i h
    have h0 := g.ended h
    refine ⟨g.keys, g.given, fun e he => g.known e (hm e he), ?_, hc, g.ends, g.gone, g.ended⟩
    intro x hx; rw [h0] at hx; cases hx
  · have h := g.event (.lost r)
    exact ⟨List.nodup_nil, (fun _ h => nomatch h), fun e he => h.known e (hm e he),
      (fun _ h => nomatch h), hc, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ => rfl⟩

/-- What is outstanding stays accounted for over the end of a stream. -/
theorem owed_gone (g : Owed [] l w.state) {e : Pending} (s : Slot)
    (hp : l = m ∨ l.Perm (e :: m) ∧ s.key = e.key) (ev : Audio.Event) :
    Owed [] m (w.gone s ev).state := by
  have h : Owed [] m (w.withSlots (drop w.state.slots s.key)).state := by
    have g' := g.fewer (List.filter_sublist (p := fun x => x.key != s.key))
    rcases hp with rfl | ⟨hp, hk⟩
    · exact g'
    · exact g'.answer hp fun x hx h => absurd (h.trans hk.symm) (mem_drop hx).2
  unfold gone
  dsimp only
  split
  · exact h
  · exact owed_tell h ev

/-- What is outstanding stays accounted for over giving a stream up. -/
theorem owed_forsake (g : Owed [] l w.state) {s : Slot} (hs : s ∈ w.state.slots) (r : String) :
    Owed [] l (w.forsake s r).state := by
  unfold forsake
  split
  · exact g
  · exact owed_tell (g.put_same (y := { s with forsaken := true, ending := .now }) hs rfl
      (fun h => by cases h) (fun _ => nofun) ((g.slots s hs).same rfl (fun _ => rfl) (.inl rfl)) (fun _ => rfl)) _

/-- The requests that are left after an answer. -/
theorem less {e : Pending} (hp : l.Perm (e :: m)) (g : Owed [] l w.state) :
    (∀ a ∈ m, a ∈ l) ∧ ∀ k, owed m k ≤ 2 :=
  ⟨fun _ ha => hp.mem_iff.mpr (List.mem_cons_of_mem _ ha), fun k =>
    Nat.le_trans (by rw [owed_perm hp, owed_cons]; omega) (g.most k)⟩

/-- What is outstanding stays accounted for over a creation reply. -/
theorem owed_created (g : Owed [] l w.state) {e : Pending} (hp : l.Perm (e :: m))
    (c : CreatedStream) (hc : c.channel ≠ Frame.controlChannel) :
    Owed [] m (w.created e.key c).state := by
  have lost := owed_lose g (less hp g).1 (less hp g).2 confused
  unfold created
  split
  · rename_i s h1 h2
    obtain ⟨hs, hk⟩ := find_some h2
    split
    · rename_i corked hq
      have h0 := ((g.slots s hs).answered hp hk).2
      rw [hq] at h0
      let ch : Channel := { number := c.channel, credit := c.credit.toNat, corked }
      have g' : Owed [] m (w.withSlots (put w.state.slots { s with phase := .live ch })).state := by
        refine g.put hs rfl (fun a ha => .inl ((less hp g).1 a ha)) (less hp g).2 ?_ ?_
          (g.ends s hs) (g.gone s hs)
        · exact fun z _ hn ho => ho.others hp hk hn
        · refine ⟨hc, fun a ha h => ?_, h0.2⟩
          have := owed_pos ha
          rw [h] at this
          exact absurd h0.2 (Nat.ne_of_gt this)
      dsimp only
      split
      · split
        · exact g'
        · exact owed_tell g' _
      · exact owed_forsake g' (mem_put_self hs rfl) _
    · exact lost
  · exact lost

/-- What is outstanding stays accounted for over the answer to another request. -/
theorem owed_done (g : Owed [] l w.state) {e : Pending} (hp : l.Perm (e :: m))
    (hc : e.command ≠ .create) : Owed [] m (w.done e.key e.command).state := by
  have idle (h : ∀ x ∈ w.state.slots, x.key = e.key → x.Owes m) : Owed [] m w.state := g.answer hp h
  unfold done
  split
  · rename_i h; exact idle fun x hx hk => absurd hk (find_none h x hx)
  · rename_i s h
    obtain ⟨hs, hk⟩ := find_some h
    have h0 := ((g.slots s hs).answered hp hk).2
    have only : ∀ x ∈ w.state.slots, x.key = e.key → x = s := fun x hx h =>
      eq_of_key g.keys hx hs (h.trans hk.symm)
    split
    · rename_i ch hq
      rw [hq] at h0
      refine g.put hs rfl (fun a ha => .inl ((less hp g).1 a ha)) (less hp g).2 ?_ ?_ ?_ ?_
      · exact fun z _ hn ho => ho.others hp hk hn
      · have := g.slots s hs
        unfold Slot.Owes at this
        rw [hq] at this
        refine ⟨this.1, fun a ha h => ?_, h0.2⟩
        have := owed_pos ha
        rw [h] at this
        exact absurd h0.2 (Nat.ne_of_gt this)
      · intro hf hl
        refine (g.ends s hs hf hl).imp_left fun h => ?_
        show (if _ then _ else _) ≠ _
        split
        · nofun
        · exact h
      · intro hf
        show (if _ then _ else _) = _
        split
        · rfl
        · exact g.gone s hs hf
    · rename_i hq
      rw [hq] at h0
      split
      · exact owed_gone g s (.inr ⟨hp, hk⟩) _
      · rename_i hd
        exact idle fun x hx h => by rw [only x hx h]; exact h0.resolve_left hd
    · rename_i h1 h2
      cases hq : s.phase with
      | wanted => rw [hq] at h0; exact h0.elim
      | creating b => rw [hq] at h0; exact absurd h0.1 hc
      | live ch => exact absurd hq (h1 ch)
      | deleting => exact absurd hq h2

/-- What is outstanding stays accounted for over an error of the server. -/
theorem owed_refused (g : Owed [] l w.state) {e : Pending} (hp : l.Perm (e :: m))
    (code : UInt32) : Owed [] m (w.refused e.key e.command code).state := by
  have idle (h : ∀ x ∈ w.state.slots, x.key = e.key → x.Owes m) : Owed [] m w.state := g.answer hp h
  unfold refused
  split
  · rename_i h; exact idle fun x hx hk => absurd hk (find_none h x hx)
  · rename_i s h
    obtain ⟨hs, hk⟩ := find_some h
    have h0 := ((g.slots s hs).answered hp hk).2
    have only : ∀ x ∈ w.state.slots, x.key = e.key → x = s := fun x hx h =>
      eq_of_key g.keys hx hs (h.trans hk.symm)
    split
    · rename_i hq; rw [hq] at h0; exact h0.elim
    · exact owed_gone g s (.inr ⟨hp, hk⟩) _
    · rename_i ch hq
      rw [hq] at h0
      split
      · exact owed_gone g s (.inr ⟨hp, hk⟩) _
      · have own : ∀ y : Slot, y.key = s.key → y.phase = s.phase → y.ending = .now → y.Owes m := by
          intro y h1 h2 h3
          have := g.slots s hs
          unfold Slot.Owes at this ⊢
          rw [hq] at this
          rw [h2, hq, h1]
          refine ⟨this.1, fun a ha h => ?_, ?_⟩
          · have := owed_pos ha
            rw [h] at this
            exact absurd h0.2 (Nat.ne_of_gt this)
          · split
            · exact .inr ⟨h3, h0.2⟩
            · exact h0.2
        unfold forsake
        split
        · rename_i hf
          -- A failed stream is about to be deleted.
          exact idle fun x hx h => by
            rw [only x hx h]; exact own s rfl rfl (g.gone s hs hf)
        · refine owed_tell ?_ _
          refine g.put hs rfl (fun a ha => .inl ((less hp g).1 a ha)) (less hp g).2 ?_
            (own _ rfl rfl rfl) (fun h => by cases h) (fun _ => rfl)
          exact fun z _ hn ho => ho.others hp hk hn
    · rename_i hq
      rw [hq] at h0
      split
      · exact owed_gone g s (.inr ⟨hp, hk⟩) _
      · rename_i hd
        exact idle fun x hx h => by rw [only x hx h]; exact h0.resolve_left hd

/-- What is outstanding stays accounted for over an unsolicited message. -/
theorem owed_notice (g : Owed [] l w.state) (n : ServerMessage) :
    Owed [] l (w.notice n).state := by
  have keep {s : Slot} {ch ch' : Channel} {c : UInt32}
      (h : onChannel w.state.slots c = some (s, ch)) (h1 : ch'.number = ch.number)
      (h2 : ch'.busy = ch.busy) :
      Owed [] l (w.withSlots (put w.state.slots { s with phase := .live ch' })).state := by
    obtain ⟨hs, hp, -⟩ := onChannel_some h
    exact g.put_same hs rfl id id ((g.slots s hs).same rfl id (.inr ⟨ch, ch', hp, rfl, h1, h2⟩))
      (g.gone s hs)
  unfold notice
  repeat' split
  all_goals first
    | exact g | exact keep ‹_› (by rfl) (by rfl) | exact owed_gone (e := ⟨0, .create, 0⟩) g _ (.inl rfl) _
    | exact owed_tell (keep ‹_› (by rfl) (by rfl)) _ | exact g.congr rfl rfl rfl

/-- The requests that one event answers are not outstanding after it. -/
theorem owed_hear {ev : Client.Event StreamKey} (fine : FineEvent ev)
    (hp : l = (ev.answers).toList ++ m) (g : Owed [] l w.state) : Owed [] m (w.hear ev).state := by
  subst hp
  unfold hear
  split
  · rename_i h
    have h0 := g.ended h
    refine ⟨g.keys, g.given, fun e he => g.known e (List.mem_append_right _ he), ?_, fun k =>
      Nat.le_trans ?_ (g.most k), g.ends, g.gone, g.ended⟩
    · intro x hx; rw [h0] at hx; cases hx
    · unfold owed; rw [List.countP_append]; omega
  · cases ev with
    | authenticated v => exact g
    | ready i => exact g
    | reply e b =>
      cases b with
      | created c => exact owed_created g (.refl _) c (fine.2 c rfl)
      | _ =>
        exact owed_done (m := m) g (.refl _) fun h => by obtain ⟨c, h⟩ := fine.1.mpr h; cases h
    | error e code => exact owed_refused g (.refl _) code
    | notice n => exact owed_notice g n
    | failed r =>
      dsimp only
      split
      · exact g
      · exact owed_lose g (fun _ h => h) g.most _

end Step

end Owing

/-! ## What is due -/

section Due
open Step (budget)

variable {lim : Limits}

/-- The session has sound for the stream that the credit of the channel lets through: the stream
has frames queued and may play, and a whole frame fits the credit and one packet. -/
def HasSound (s : Audio.Session lim) (key : StreamKey) (ch : Channel) : Prop :=
  ∃ e ∈ s.entries, e.key = key ∧ e.stream.hasFrames = true ∧
    e.stream.deviceSpec.frameBytes ≤ budget lim ch

/-- That sound may go now: the server still has some of the stream (`hold` is false), or enough is
queued to begin (`ample`). -/
def Sendable (s : Audio.Session lim) (key : StreamKey) (ch : Channel) : Prop :=
  ∃ e ∈ s.entries, e.key = key ∧ e.stream.hasFrames = true ∧
    e.stream.deviceSpec.frameBytes ≤ budget lim ch ∧ (ch.hold = false ∨ ample e.stream = true)

/-- Sound that is not held back may go. -/
theorem HasSound.sendable {s : Audio.Session lim} {key : StreamKey} {ch : Channel}
    (h : HasSound s key ch) (hf : freed s key ch = true) : Sendable s key ch := by
  obtain ⟨e, he, rfl, h1, h2⟩ := h
  refine ⟨e, he, rfl, h1, h2, ?_⟩
  unfold freed at hf
  rw [Audio.Session.findKey_of_mem he] at hf
  cases hh : ch.hold with
  | false => exact .inl rfl
  | true => exact .inr (by simpa [hh] using hf)

/-- And only sound that is not held back. -/
theorem Sendable.freed {s : Audio.Session lim} {key : StreamKey} {ch : Channel}
    (h : Sendable s key ch) : freed s key ch = true := by
  obtain ⟨e, he, rfl, _, _, h3⟩ := h
  unfold Playback.freed
  rw [Audio.Session.findKey_of_mem he]
  rcases h3 with h | h <;> simp [h]

/-- Something can be done for the stream of a slot now:
* it waits for its creation, and it has ended or the client is ready;
* it is open and is to be deleted now;
* it is open, no cork, flush, latency or drain request is outstanding for it, and one of these is
  wanted: a flush, another cork state, its position, or the drain at its end;
* it is open and has not failed, no flush is wanted, and there is sound for its credit that is not
  held back. -/
def State.Due (st : State lim) (x : Slot) : Prop :=
  match x.phase with
  | .wanted => x.ending ≠ .no ∨ st.client.phase.isReady = true
  | .creating _ | .deleting => False
  | .live ch => x.ending = .now ∨
      (ch.busy = false ∧ (ch.flush = true ∨ ch.corked ≠ x.paused ∨ ch.measure = true ∨
        x.ending = .drain)) ∨
      (ch.flush = false ∧ x.forsaken = false ∧ Sendable st.session x.key ch)

/-- What a take gives when there is an entry. -/
theorem take_entry (s : Audio.Session lim) {e : Audio.Session.Entry lim} (he : e ∈ s.entries)
    (c : Nat) : (s.event (.take e.key c)).pcm = some (e.stream.take c).1 ∧
      (s.event (.take e.key c)).actions = Audio.Session.drained e (e.stream.take c).2 ∧
      ∀ x ∈ (s.event (.take e.key c)).session.entries, x.key = e.key →
        x.stream = (e.stream.take c).2 := by
  obtain ⟨he', hc, h⟩ := Audio.Session.event_of_mem he (ev := .take e.key c) rfl
  rw [h]
  refine ⟨rfl, rfl, fun x hx hk => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Audio.Session.mem_setEntry hx
  split
  · rfl
  · rename_i hn
    rw [ite_eq_right hn] at hk
    exact absurd hk hn

/-- Without sound for the credit a take gives no bytes. -/
theorem take_nothing {s : Audio.Session lim} {k : StreamKey} {ch : Channel}
    (h : ¬ HasSound s k ch) {p : Audio.Pcm}
    (hp : (s.event (.take k (budget lim ch))).pcm = some p) : p.bytes.size = 0 := by
  obtain ⟨e, he, rfl, hw, hc⟩ := take_pcm s hp
  rw [(take_entry s he _).1] at hp
  cases hp
  cases hf : e.stream.hasFrames with
  | false => rw [Audio.Stream.take_of_not_hasFrames hf]; rfl
  | true =>
    have : ¬ e.stream.deviceSpec.frameBytes ≤ budget lim ch := fun h' => h ⟨e, he, rfl, hf, h'⟩
    unfold Audio.Spec.WholeFrames at hw
    rwa [Nat.mod_eq_of_lt (by omega)] at hw

/-- With sound for the credit a take gives bytes, and fewer frames are left. -/
theorem take_something {e : Audio.Session.Entry lim}
    {ch : Channel} (hf : e.stream.hasFrames = true)
    (hb : e.stream.deviceSpec.frameBytes ≤ budget lim ch) :
    0 < (e.stream.take (budget lim ch)).1.bytes.size ∧
      (e.stream.take (budget lim ch)).2.contents.length < e.stream.contents.length := by
  obtain ⟨h1, h2, h3, h4⟩ := (Audio.Session.hasFrames_iff _).mp hf
  have hs : e.stream.serving = true := by simp [Audio.Stream.serving, h1, h2, h3]
  have hn : 0 < e.stream.deviceSpec.framesOfBytes (budget lim ch) :=
    Nat.div_pos hb (Audio.Spec.frameBytes_pos _)
  have hm : 0 < (e.stream.moved (e.stream.deviceSpec.framesOfBytes (budget lim ch))).length := by
    unfold Audio.Stream.moved
    rw [ite_eq_left hs, List.length_take]
    have := List.length_pos_iff.mpr h4
    omega
  constructor
  · rw [Audio.Pcm.size_eq, Audio.Stream.spec_take, ← Audio.length_framesOf,
      Audio.Stream.framesOf_take, List.length_map]
    exact Nat.mul_pos hm (Audio.Spec.frameBytes_pos _)
  · have := congrArg List.length (e.stream.handed_take (budget lim ch)).contents
    rw [List.length_append] at this
    omega

/-- An event for one stream leaves the entries of the others. -/
theorem event_others (s : Audio.Session lim) {ev : Audio.Event} {k : StreamKey}
    (hk : ev.key? = some k) {x : Audio.Session.Entry lim}
    (hx : x ∈ (s.event ev).session.entries) (hn : x.key ≠ k) : x ∈ s.entries := by
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, h⟩ | ⟨e, he, hke, _, h⟩
  · cases hk
  · rw [h] at hx; rw [← (s.before_eq ev).1]; exact hx
  · rw [h] at hx
    obtain ⟨y, hy, rfl⟩ := Audio.Session.mem_setEntry hx
    rw [hk] at hke
    cases hke
    split at hn
    · exact absurd ‹_› hn
    · rw [ite_eq_right ‹_›]; rw [← (s.before_eq ev).1]; exact hy

end Due

/-- One more request for a stream. -/
theorem Slot.Owes.more {l : List Pending} {e : Pending} {x : Slot} (hn : x.key ≠ e.key)
    (h : x.Owes l) : x.Owes (e :: l) := by
  refine h.other ?_ (fun a ha hk => ?_) (fun a ha _ _ => List.mem_cons_of_mem _ ha)
  · rw [owed_cons, ite_eq_right (Ne.symm hn)]; rfl
  · rcases List.mem_cons.mp ha with rfl | h
    · exact absurd hk.symm hn
    · exact h

/-! ## Nothing due, nothing sent -/

namespace Step

variable {lim : Limits} {w : Step lim}

/-- Nothing is due for any stream. -/
def Rests (w : Step lim) : Prop := ∀ x ∈ w.state.slots, ¬ w.state.Due x

/-- With nothing due the pump does nothing. -/
theorem pump_rest (fuel : Nat) (k : StreamKey)
    (h : ∀ s ch, find w.state.slots k = some s → s.phase = .live ch →
      ¬ (ch.flush = false ∧ s.forsaken = false ∧ Sendable w.state.session s.key ch)) :
    pump fuel w k = w := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rcases pump_succ fuel w k with ⟨e, _⟩ | ⟨s, ch, p, b, h1, h2, h3, h4, hy, h5, h6, _⟩
    · exact e
    · exfalso
      have h0 := take_nothing (fun h' => by
        obtain ⟨_, rfl⟩ := find_some h1; exact h s ch h1 h2 ⟨h3, h4, h'.sendable hy⟩) h5
      unfold Client.State.audio at h6
      split at h6
      · have : 0 < p.bytes.size := (Frame.encoded h6).1.2.1
        omega
      · cases h6

/-- With nothing due serving a stream does nothing. -/
theorem serve_rest (h : w.Rests) (k : StreamKey) : w.serve k = w := by
  unfold serve
  split
  · rfl
  · rename_i s hs
    obtain ⟨hm, rfl⟩ := find_some hs
    have hd := h s hm
    unfold State.Due at hd
    split
    · rename_i hp
      rw [hp] at hd
      simp only [not_or] at hd
      rw [ite_eq_right hd.1, ite_eq_right hd.2]
    · rename_i ch hp
      rw [hp] at hd
      simp only [not_or] at hd
      obtain ⟨d1, d2, d3⟩ := hd
      rw [ite_eq_right d1]
      have only : ∀ s' ch', find w.state.slots s.key = some s' → s'.phase = .live ch' →
          s' = s ∧ ch' = ch := by
        intro s' ch' h1 h2
        rw [hs] at h1; cases h1; rw [hp] at h2; cases h2; exact ⟨rfl, rfl⟩
      have e1 : w.control s ch = w := by
        unfold control
        dsimp only
        cases hb : ch.busy with
        | true => rfl
        | false =>
          have d2 : ¬ (ch.flush = true ∨ ch.corked ≠ s.paused ∨ ch.measure = true ∨
            s.ending = .drain) := fun h => d2 ⟨hb, h⟩
          simp only [not_or] at d2
          rw [ite_eq_right nofun, ite_eq_right d2.1, ite_eq_right d2.2.1, ite_eq_right d2.2.2.1]
      have e2 : pump lim.audioQueue w s.key = w := pump_rest _ _ fun s' ch' h1 h2 => by
        obtain ⟨rfl, rfl⟩ := only s' ch' h1 h2; exact d3
      rw [e1, e2]
      unfold finish
      rw [hs]
      dsimp only
      rw [hp]
      dsimp only
      rw [ite_eq_right fun h => d2 ⟨h.2.1, .inr (.inr (.inr h.1))⟩]
    · rfl

/-- **Quiescence (M-10).** With nothing due nothing is sent and nothing changes. -/
theorem settle_rest (h : w.Rests) : w.settle = w := by
  unfold settle
  generalize w.state.slots.map Slot.key = l
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.foldl_cons, serve_rest h]; exact ih

/-! ## What can be sent is sent -/

/-- The table and the requests outstanding at the client fit together, and streams get past
`wanted` only when the client is ready. -/
structure Sound (w : Step lim) : Prop where
  owed : Owed [] w.state.client.phase.pending w.state
  ready : w.state.client.phase.isReady = true ∨ ∀ x ∈ w.state.slots, x.phase = .wanted

/-- What serving one stream does to the others: nothing. Or the device is lost. -/
def Apart (k : StreamKey) (w v : Step lim) : Prop :=
  v.state.slots = [] ∨
    ((v.state.client.phase.isReady = true → w.state.client.phase.isReady = true) ∧
      (∀ x ∈ v.state.slots, x.key ≠ k → x ∈ w.state.slots) ∧
      ∀ x ∈ v.state.session.entries, x.key ≠ k → x ∈ w.state.session.entries)

/-- Nothing changed. -/
theorem Apart.refl (k : StreamKey) (w : Step lim) : Apart k w w :=
  .inr ⟨id, fun _ h _ => h, fun _ h _ => h⟩

/-- Nothing was due for another stream, and nothing is. -/
theorem Apart.rest {k : StreamKey} {w v : Step lim} (a : Apart k w v) {x : Slot}
    (hx : x ∈ v.state.slots) (hk : x.key ≠ k) :
    x ∈ w.state.slots ∧ (v.state.Due x → w.state.Due x) := by
  rcases a with a | ⟨a1, a2, a3⟩
  · rw [a] at hx; cases hx
  · refine ⟨a2 x hx hk, fun h => ?_⟩
    unfold State.Due at h ⊢
    split <;> rename_i hp <;> rw [hp] at h
    · exact h.imp_right a1
    · exact h
    · exact h
    · refine h.imp_right (.imp_right ?_)
      rintro ⟨h1, h2, e, he, h3, h4⟩
      exact ⟨h1, h2, e, a3 e he (h3 ▸ hk), h3, h4⟩

/-- One after the other. -/
theorem Apart.trans {k : StreamKey} {u v w : Step lim} (a : Apart k u v) (b : Apart k v w)
    (h : v.state.slots = [] → w.state.slots = []) : Apart k u w := by
  rcases a with a | ⟨a1, a2, a3⟩
  · exact .inl (h a)
  · rcases b with b | ⟨b1, b2, b3⟩
    · exact .inl b
    · exact .inr ⟨a1 ∘ b1, fun x hx hk => a2 x (b2 x hx hk) hk,
        fun x hx hk => a3 x (b3 x hx hk) hk⟩

/-- Touches one stream only: a changed slot. -/
theorem apart_put (w : Step lim) (s : Slot) : Apart s.key w (w.withSlots (put w.state.slots s)) :=
  .inr ⟨id, fun _ hx hk => (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left,
    fun _ h _ => h⟩

/-- Touches one stream only: the actions of the session. -/
theorem apart_passes {k : StreamKey} (l : List Action) (h : ∀ a ∈ l, a.key = k) (w : Step lim) :
    Apart k w (l.foldl pass w) ∧ (w.state.slots = [] → (l.foldl pass w).state.slots = []) := by
  induction l generalizing w with
  | nil => exact ⟨.refl k w, id⟩
  | cons a l ih =>
    have one : Apart k w (w.pass a) ∧ (w.state.slots = [] → (w.pass a).state.slots = []) := by
      unfold pass
      split
      · rename_i s hs
        split
        · exact ⟨.refl k w, id⟩
        · obtain ⟨_, hk⟩ := find_some hs
          have hk' : (s.wish a).key = k :=
            (wish_same s a).1.trans (hk.trans (h a (List.mem_cons_self ..)))
          exact ⟨hk' ▸ w.apart_put (s.wish a), put_nil _ _⟩
      · exact ⟨.refl k w, id⟩
    obtain ⟨i1, i2⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (w.pass a)
    exact ⟨one.1.trans i1 i2, i2 ∘ one.2⟩

/-- Touches one stream only: an event for the session. -/
theorem apart_event (w : Step lim) {ev : Audio.Event} {k : StreamKey} (hk : ev.key? = some k)
    (l : List Error) : Apart k w { w with
      state := { w.state with session := (w.state.session.event ev).session }, log := l } :=
  .inr ⟨id, fun _ h _ => h, fun _ hx hn => event_others _ hk hx hn⟩

/-- Touches one stream only: the end of a stream. -/
theorem apart_gone (w : Step lim) (s : Slot) {ev : Audio.Event} (hk : ev.key? = some s.key) :
    Apart s.key w (w.gone s ev) ∧ ∀ x ∈ (w.gone s ev).state.slots, x.key ≠ s.key := by
  rw [gone_eq _ _ hk]
  split
  · exact ⟨.inr ⟨id, fun x hx _ => (mem_drop hx).1, fun _ h _ => h⟩, fun x hx => (mem_drop hx).2⟩
  · exact ⟨.inr ⟨id, fun x hx _ => (mem_drop hx).1, fun _ hx hn => event_others _ hk hx hn⟩,
      fun x hx => (mem_drop hx).2⟩

/-- A lost device has no streams. -/
theorem slots_lose (w : Step lim) (r : String) (h : w.state.over = true → w.state.slots = []) :
    (w.lose r).state.slots = [] := by
  unfold lose
  split
  · exact h ‹_›
  · rfl

/-- What asking gives: the device is lost, or the request is outstanding. -/
theorem ask_cases (w : Step lim) (k : StreamKey) (r : Request) (l : List Slot)
    (h : w.state.over = true → w.state.slots = []) :
    (w.ask k r l).state.slots = [] ∨
      ∃ e : Pending, e.key = k ∧ e.command = r.command ∧
        (w.ask k r l).state.client.phase.isReady = true ∧ w.state.client.phase.isReady = true ∧
        (w.ask k r l).state.client.phase.pending = e :: w.state.client.phase.pending ∧
        (w.ask k r l).state.slots = l ∧ (w.ask k r l).state.session = w.state.session ∧
        (w.ask k r l).state.over = w.state.over := by
  unfold ask
  split
  · rename_i sent ok
    obtain ⟨h1, _, _, h2, h3, _, _, _, h4, h5, _⟩ := Client.State.request_ok ok
    exact .inr ⟨sent.entry, h2, h3, h4, h1, h5, rfl, rfl, rfl⟩
  · exact .inl (w.slots_lose _ h)

/-- With no slot at all everything fits. -/
theorem Sound.lose (g : w.Sound) (r : String) : (w.lose r).Sound := by
  have e : (w.lose r).state.client = w.state.client := by unfold Step.lose; split <;> rfl
  refine ⟨?_, .inr fun x hx => ?_⟩
  · rw [e]; exact owed_lose g.owed (fun _ h => h) g.owed.most r
  · rw [w.slots_lose r g.owed.ended] at hx; cases hx

/-- The state stays sound over one request. -/
theorem Sound.ask (g : w.Sound) {k : StreamKey} {r : Request} {l : List Slot}
    (h : ∀ e : Pending, e.key = k → e.command = r.command →
      Owed [] (e :: w.state.client.phase.pending) { w.state with slots := l }) :
    (w.ask k r l).Sound := by
  unfold Step.ask
  split
  · rename_i sent ok
    obtain ⟨h1, _, _, h2, h3, _, _, _, h4, h5, _⟩ := Client.State.request_ok ok
    refine ⟨?_, .inl h4⟩
    show Owed [] sent.state.phase.pending _
    rw [h5]
    exact (h sent.entry h2 h3).congr rfl rfl rfl
  · exact g.lose _

/-- One slot is replaced while one more request goes out for it. -/
theorem owed_more {l : List Pending} {st : State lim} (g : Owed [] l st) {x y : Slot}
    (hx : x ∈ st.slots) {e : Pending} (he : e.key = x.key) (hk : y.key = x.key)
    (hf : y.forsaken = x.forsaken) (hn : y.ending = x.ending) (h1 : owed l x.key ≤ 1)
    (own : y.Owes (e :: l)) : Owed [] (e :: l) { st with slots := put st.slots y } := by
  refine g.put hx hk (fun a ha => (List.mem_cons.mp ha).elim (fun h => .inr (h ▸ he)) .inl) ?_
    (fun z _ hz ho => ho.more (he ▸ hz)) own (fun h h' => ?_) fun h => ?_
  · intro k
    rw [owed_cons]
    split
    · rename_i h; rw [← h, he]; omega
    · exact g.most k
  · rw [hn]; exact g.ends x hx (hf ▸ h) h'
  · rw [hn]; exact g.gone x hx (hf ▸ h)

/-- What a slot that is live owes. -/
theorem live_owes (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch : Channel}
    (hp : s.phase = .live ch) : ch.number ≠ Frame.controlChannel ∧
      (∀ e ∈ w.state.client.phase.pending, e.key = s.key →
        e.command ≠ .create ∧ e.command ≠ .delete) ∧
      owed w.state.client.phase.pending s.key ≤ 1 ∧
      (ch.busy = false → owed w.state.client.phase.pending s.key = 0) := by
  have h := g.owed.slots s hs
  unfold Slot.Owes at h
  rw [hp] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2
  split at this
  · rename_i hb; exact ⟨by omega, fun h => by rw [h] at hb; cases hb⟩
  · exact ⟨by omega, fun _ => this⟩

/-- A cork, flush, latency or drain request. -/
theorem Sound.ask_live (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch ch' : Channel}
    (hp : s.phase = .live ch) (hb : ch.busy = false) (hn : ch'.number = ch.number)
    (hb' : ch'.busy = true) {r : Request} (hr : r.command ≠ .create ∧ r.command ≠ .delete) :
    (w.ask s.key r (put w.state.slots { s with phase := .live ch' })).Sound := by
  obtain ⟨o1, o2, _, o4⟩ := live_owes g hs hp
  refine g.ask fun e he hc => owed_more g.owed hs he rfl rfl rfl (by rw [o4 hb]; omega) ?_
  refine ⟨hn ▸ o1, fun a ha hk => ?_, ?_⟩
  · rcases List.mem_cons.mp ha with rfl | h
    · rw [hc]; exact hr
    · exact o2 a h hk
  · rw [ite_eq_left hb']
    left
    show Playback.owed _ s.key = 1
    rw [owed_cons, ite_eq_left he, o4 hb]

/-- The state stays sound over the deletion. -/
theorem Sound.delete (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch : Channel}
    (hp : s.phase = .live ch) : (w.delete s ch).Sound := by
  obtain ⟨_, _, o3, _⟩ := live_owes g hs hp
  refine g.ask fun e he hc => ?_
  have g' := owed_more g.owed hs (y := { s with phase := .deleting }) he rfl rfl rfl o3
    ⟨e, List.mem_cons_self .., he, hc⟩
  split
  · -- The same slots without this one.
    refine ⟨(List.filter_sublist.map _).nodup g.owed.keys, fun x hx => g.owed.given x (mem_drop hx).1,
      g'.known, fun x hx => ?_, g'.most, fun x hx => g.owed.ends x (mem_drop hx).1,
      fun x hx => g.owed.gone x (mem_drop hx).1, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_drop hx
      exact (g.owed.slots x h1).more (he ▸ h2)
    · show drop w.state.slots _ = []; rw [g.owed.ended h]; rfl
  · exact g'

/-- The state stays sound over the end of a stream. -/
theorem Sound.gone (g : w.Sound) (s : Slot) {ev : Audio.Event} (hk : ev.key? = some s.key) :
    (w.gone s ev).Sound := by
  have e : (w.gone s ev).state.client = w.state.client := by rw [gone_eq _ _ hk]; split <;> rfl
  refine ⟨by rw [e]; exact owed_gone (e := ⟨0, .create, 0⟩) g.owed s (.inl rfl) ev, ?_⟩
  rw [e]
  refine g.ready.imp_right fun h x hx => h x ?_
  rw [gone_eq _ _ hk] at hx
  split at hx <;> exact (mem_drop hx).1

/-- The state stays sound over the creation request. -/
theorem Sound.create (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) (hp : s.phase = .wanted) :
    (w.create s).Sound := by
  have h0 := g.owed.slots s hs
  unfold Slot.Owes at h0
  rw [hp] at h0
  dsimp only at h0
  unfold Step.create
  dsimp only
  split
  · rename_i sent ok
    obtain ⟨h1, _, _, h2, h3, _, _, _, h4, h5, _⟩ := Client.State.request_ok ok
    refine ⟨?_, .inl h4⟩
    show Owed [] sent.state.phase.pending _
    rw [h5]
    refine (owed_more (y := { s with phase := .creating s.paused }) g.owed hs h2 rfl rfl rfl
      (by omega) ⟨?_, fun a ha hk => ?_⟩).congr rfl rfl rfl
    · show Playback.owed _ s.key = 1; rw [owed_cons, ite_eq_left h2, h0]
    · rcases List.mem_cons.mp ha with rfl | h
      · exact h3
      · have := owed_pos h
        rw [show a.key = s.key from hk, h0] at this
        cases this
  · exact g.gone s rfl

/-- What is needed of the stream while its sound is sent: its requests are out, or one of them is
outstanding, and it is not to be deleted yet. -/
def Asked (w : Step lim) (k : StreamKey) : Prop :=
  ∀ s ∈ w.state.slots, s.key = k → ∃ ch, s.phase = .live ch ∧ s.ending ≠ .now ∧
    (ch.busy = false → ch.flush = false ∧ ch.corked = s.paused ∧ ch.measure = false)

/-- No sound is left that could be sent. -/
def Silent (w : Step lim) (k : StreamKey) : Prop :=
  ∀ s ∈ w.state.slots, s.key = k → ∀ ch, s.phase = .live ch →
    ¬ (ch.flush = false ∧ s.forsaken = false ∧ Sendable w.state.session s.key ch)

/-- The state stays sound over one packet of sound. -/
theorem Sound.play (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch : Channel}
    (hp : s.phase = .live ch) (p : Audio.Pcm) (b : ByteArray) :
    Owed (w.state.session.event (.take s.key (budget lim ch))).actions
      w.state.client.phase.pending (w.play s ch p b).state := by
  have g' := g.owed.event (.take s.key (budget lim ch))
  let ch' : Channel :=
    { ch with credit := ch.credit - p.bytes.size, written := true, hold := false }
  refine (g'.put_same (x := s) (y := { s with phase := .live ch' }) hs rfl id id ?_
    (g.owed.gone s hs)).congr rfl rfl rfl
  exact (g.owed.slots s hs).same rfl id (.inr ⟨ch, _, hp, rfl, rfl, rfl⟩)

/-- Without slots the pump does nothing. -/
theorem pump_nil (fuel : Nat) (w : Step lim) (k : StreamKey) (h : w.state.slots = []) :
    pump fuel w k = w := pump_rest _ _ fun s ch hs _ => by rw [h] at hs; cases hs

/-- The pump leaves no sound that could be sent. -/
theorem pump_good (fuel : Nat) (k : StreamKey) {w : Step lim} (g : w.Sound) (a : w.Asked k)
    (hf : ∀ e ∈ w.state.session.entries, e.key = k → e.stream.contents.length ≤ fuel) :
    (pump fuel w k).Sound ∧ (pump fuel w k).Asked k ∧ (pump fuel w k).Silent k ∧
      Apart k w (pump fuel w k) := by
  induction fuel generalizing w with
  | zero =>
    refine ⟨g, a, ?_, .refl k w⟩
    rintro s hs rfl ch hp ⟨_, _, e, he, hk, h1, _⟩
    have := hf e he hk
    exact ((Audio.Session.hasFrames_iff _).mp h1).2.2.2 (List.length_eq_zero_iff.mp (by omega))
  | succ fuel ih =>
    rcases pump_succ fuel w k with ⟨h, why⟩ | ⟨s, ch, p, b, h1, h2, h3, h4, hy, h5, h6, h⟩ <;> rw [h]
    · refine ⟨g, a, ?_, .refl k w⟩
      rintro s hs rfl ch hp ⟨n1, n2, n0⟩
      have n5 := n0.freed
      obtain ⟨e, he, hk, n3, n4, _⟩ := n0
      have hfind : find w.state.slots s.key = some s := by
        cases hx : find w.state.slots s.key with
        | none => exact absurd rfl (find_none hx s hs)
        | some y =>
          obtain ⟨y1, y2⟩ := find_some hx
          rw [eq_of_key g.owed.keys y1 hs y2]
      have hpos := (take_something (ch := ch) n3 n4).1
      have ht := (take_entry w.state.session he (budget lim ch)).1
      rw [hk] at ht
      rcases why s ch hfind hp with h | h | h | h | ⟨p, err, h, h'⟩
      · rw [n1] at h; cases h
      · rw [n2] at h; cases h
      · rw [n5] at h; cases h
      · rw [ht] at h; cases h
      · -- The packet could have been encoded.
        rw [ht] at h; cases h
        have hr : w.state.client.phase.isReady = true := g.ready.resolve_right fun h => by
          rw [h s hs] at hp; cases hp
        have hle := e.stream.size_take_le (budget lim ch)
        have fits : (Frame.audio ch.number 0 .relative
            (e.stream.take (budget lim ch)).1.bytes).Valid lim := by
          have : budget lim ch ≤ Frame.maxSend ∧ budget lim ch ≤ lim.audioReply := by
            unfold budget; omega
          exact ⟨(live_owes g hs hp).1, hpos, Nat.le_trans hle this.1, Nat.le_trans hle this.2⟩
        unfold Client.State.audio at h'
        split at h'
        · rw [Frame.encodeAudio_eq] at h'
          unfold Frame.encode at h'
          rw [(Frame.check_iff _ _).mpr fits] at h'
          cases h'
        · rename_i hn
          cases hq : w.state.client.phase with
          | ready a b => exact hn a b hq
          | _ => rw [hq] at hr; cases hr
    · obtain ⟨hs, rfl⟩ := find_some h1
      obtain ⟨e, he, hk, _⟩ := take_pcm _ h5
      have hbytes : 0 < p.bytes.size := by
        unfold Client.State.audio at h6
        split at h6
        · exact (Frame.encoded h6).1.2.1
        · cases h6
      have acts : ∀ a ∈ (w.state.session.event (.take s.key (budget lim ch))).actions,
          a = .drain s.key := by
        rw [← hk, (take_entry _ he _).2.1]
        unfold Audio.Session.drained
        split
        · exact fun a ha => List.mem_singleton.mp ha
        · exact fun a ha => nomatch ha
      have client (l : List Action) (v : Step lim) :
          (l.foldl pass v).state.client = v.state.client := by
        induction l generalizing v with
        | nil => rfl
        | cons a l ih =>
          rw [List.foldl_cons, ih]
          unfold pass
          repeat' split
          all_goals rfl
      have session (l : List Action) (v : Step lim) :
          (l.foldl pass v).state.session = v.state.session := by
        induction l generalizing v with
        | nil => rfl
        | cons a l ih =>
          rw [List.foldl_cons, ih]
          unfold pass
          repeat' split
          all_goals rfl
      have g1 := g.play hs h2 p b
      have g2 : Step.Sound ((w.state.session.event (.take s.key (budget lim ch))).actions.foldl pass
          (w.play s ch p b)) := by
        refine ⟨by rw [client]; exact owed_passes _ g1, .inl ?_⟩
        rw [client]
        exact g.ready.resolve_right fun h => by rw [h s hs] at h2; cases h2
      have a1 : (w.play s ch p b).Asked s.key := by
        intro x hx hxk
        rcases mem_put hx with rfl | ⟨_, h⟩
        · obtain ⟨c, hc1, hc2, hc3⟩ := a s hs rfl
          rw [h2] at hc1; cases hc1
          exact ⟨_, rfl, hc2, hc3⟩
        · exact absurd hxk h
      have a2 : ∀ (l : List Action) (v : Step lim), (∀ a ∈ l, a = .drain s.key) →
          v.Asked s.key → (l.foldl pass v).Asked s.key := by
        intro l
        induction l with
        | nil => exact fun _ _ h => h
        | cons a l ih =>
          intro v hl hv
          refine ih _ (fun a ha => hl a (List.mem_cons_of_mem _ ha)) ?_
          rw [hl a (List.mem_cons_self ..)]
          unfold pass
          split
          · rename_i y hy
            split
            · exact hv
            · obtain ⟨y1, y2⟩ := find_some hy
              intro x hx hxk
              rcases mem_put hx with rfl | ⟨hx, _⟩
              · obtain ⟨c, hc1, hc2, hc3⟩ := hv y y1 y2
                simp only [Slot.wish, hc2, ↓reduceIte]
                exact ⟨c, hc1, nofun, hc3⟩
              · exact hv x hx hxk
          · exact hv
      have ap : Apart s.key w ((w.state.session.event (.take s.key (budget lim ch))).actions.foldl
          pass (w.play s ch p b)) := by
        have h0 : Apart s.key w (w.play s ch p b) :=
          .inr ⟨id, fun x hx hk => (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left,
            fun _ hx hn => event_others _ rfl hx hn⟩
        obtain ⟨q1, q2⟩ := apart_passes _ (fun a ha => by rw [acts a ha, Action.key]) (w.play s ch p b)
        exact h0.trans q1 q2
      have less : ∀ x ∈ ((w.state.session.event (.take s.key (budget lim ch))).actions.foldl
          pass (w.play s ch p b)).state.session.entries, x.key = s.key →
            x.stream.contents.length ≤ fuel := by
        intro x hx hxk
        rw [session] at hx
        replace hx : x ∈ (w.state.session.event (.take s.key (budget lim ch))).session.entries := hx
        rw [← hk] at hx hxk h5
        rw [(take_entry _ he _).2.2 x hx hxk]
        have hs' : HasSound w.state.session e.key ch := Classical.byContradiction fun hn => by
          have := take_nothing hn h5; omega
        obtain ⟨e', he', hk', q1, q2⟩ := hs'
        rw [Audio.Session.eq_of_key w.state.session.wf.keys he' he hk'] at q1 q2
        have := (take_something q1 q2).2
        have := hf e he hk
        omega
      obtain ⟨r1, r2, r3, r4⟩ := ih g2 (a2 _ _ acts a1) less
      refine ⟨r1, r2, r3, ap.trans r4 fun h => ?_⟩
      rw [pump_nil _ _ _ h]; exact h

end Step

namespace Step

variable {lim : Limits} {w : Step lim}

/-- An open slot of a sound step is due for nothing when its requests and its sound are out and
it does not wait for its drain. -/
theorem not_due {k : StreamKey} (a : w.Asked k) (q : w.Silent k)
    (h : ∀ s ∈ w.state.slots, s.key = k → ∀ ch, s.phase = .live ch →
      ¬ (s.ending = .drain ∧ ch.busy = false ∧ ch.flush = false)) :
    ∀ s ∈ w.state.slots, s.key = k → ¬ w.state.Due s := by
  intro s hs hk hd
  obtain ⟨ch, hp, h1, h2⟩ := a s hs hk
  unfold State.Due at hd
  rw [hp] at hd
  rcases hd with hd | ⟨hb, hd⟩ | hd
  · exact h1 hd
  · obtain ⟨f1, f2, f3⟩ := h2 hb
    rcases hd with hd | hd | hd | hd
    · rw [f1] at hd; cases hd
    · exact hd f2
    · rw [f3] at hd; cases hd
    · exact h s hs hk ch hp ⟨hd, hb, f1⟩
  · exact q s hs hk ch hp hd

/-- Asking touches one stream only. -/
theorem apart_ask (w : Step lim) {k : StreamKey} (r : Request) {l : List Slot}
    (h : w.state.over = true → w.state.slots = []) (hl : ∀ x ∈ l, x.key ≠ k → x ∈ w.state.slots) :
    Apart k w (w.ask k r l) := by
  rcases w.ask_cases k r l h with h | ⟨_, _, _, h1, h2, _, h3, h4, _⟩
  · exact .inl h
  · exact .inr ⟨fun _ => h2, by rw [h3]; exact hl, by rw [h4]; exact fun _ h _ => h⟩

/-- After the deletion the stream has nothing due. -/
theorem delete_good (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch : Channel}
    (hp : s.phase = .live ch) : (w.delete s ch).Sound ∧ Apart s.key w (w.delete s ch) ∧
      ∀ x ∈ (w.delete s ch).state.slots, x.key = s.key → ¬ (w.delete s ch).state.Due x := by
  refine ⟨g.delete hs hp, w.apart_ask _ g.owed.ended ?_, ?_⟩
  · intro x hx hk
    split at hx
    · exact (mem_drop hx).1
    · exact (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left
  · intro x hx hk hd
    unfold Step.delete at hx
    rcases w.ask_cases s.key (.delete ch.number) (if s.forsaken then drop w.state.slots s.key else
      put w.state.slots { s with phase := .deleting }) g.owed.ended with h | ⟨_, _, _, _, _, _, h, _⟩
    · rw [h] at hx; cases hx
    · rw [h] at hx
      split at hx
      · exact (mem_drop hx).2 hk
      · rcases mem_put hx with rfl | ⟨_, h⟩
        · exact hd
        · exact h hk

/-- After the control requests no other request is wanted, and only this stream changed. -/
theorem control_good (g : w.Sound) {s : Slot} (hs : s ∈ w.state.slots) {ch : Channel}
    (hp : s.phase = .live ch) (hn : s.ending ≠ .now) : (w.control s ch).Sound ∧
      Apart s.key w (w.control s ch) ∧ (w.control s ch).Asked s.key := by
  -- One request goes out and is outstanding.
  have go {r : Request} {ch' : Channel} (hb : ch.busy = false) (h1 : ch'.number = ch.number)
      (h2 : ch'.busy = true) (hr : r.command ≠ .create ∧ r.command ≠ .delete) :
      (w.ask s.key r (put w.state.slots { s with phase := .live ch' })).Sound ∧
      Apart s.key w (w.ask s.key r (put w.state.slots { s with phase := .live ch' })) ∧
      (w.ask s.key r (put w.state.slots { s with phase := .live ch' })).Asked s.key := by
    refine ⟨g.ask_live hs hp hb h1 h2 hr, w.apart_ask _ g.owed.ended fun x hx hk =>
      (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left, ?_⟩
    intro x hx hk
    rcases w.ask_cases s.key r (put w.state.slots { s with phase := .live ch' }) g.owed.ended with
      h | ⟨_, _, _, _, _, _, h, _⟩
    · rw [h] at hx; cases hx
    · rw [h] at hx
      rcases mem_put hx with rfl | ⟨_, h⟩
      · exact ⟨ch', rfl, hn, fun h => by rw [h2] at h; cases h⟩
      · exact absurd hk h
  have stay (h : ch.busy = false → ch.flush = false ∧ ch.corked = s.paused ∧ ch.measure = false) :
      w.Asked s.key := by
    intro x hx hk
    rw [eq_of_key g.owed.keys hx hs hk]
    exact ⟨ch, hp, hn, h⟩
  unfold control
  dsimp only
  split
  · rename_i hb
    exact ⟨g, .refl _ w, stay fun h => by rw [h] at hb; cases hb⟩
  · rename_i hb
    have hb : ch.busy = false := by simpa using hb
    split
    · exact go hb rfl rfl ⟨nofun, nofun⟩
    · rename_i h1
      split
      · exact go hb rfl rfl ⟨nofun, nofun⟩
      · rename_i h2
        split
        · exact go hb rfl rfl ⟨nofun, nofun⟩
        · rename_i h3
          exact ⟨g, .refl _ w, stay fun _ => ⟨by simpa using h1, Decidable.not_not.mp h2,
            by simpa using h3⟩⟩

/-- After the end of its sound nothing is due for the stream, and only this stream changed. -/
theorem finish_good (g : w.Sound) {k : StreamKey} (a : w.Asked k) (q : w.Silent k) :
    (w.finish k).Sound ∧ Apart k w (w.finish k) ∧
      ∀ x ∈ (w.finish k).state.slots, x.key = k → ¬ (w.finish k).state.Due x := by
  unfold finish
  split
  · rename_i h
    exact ⟨g, .refl k w, fun x hx hk => absurd hk (find_none h x hx)⟩
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    have only : ∀ x ∈ w.state.slots, x.key = s.key → x = s := fun x hx h => eq_of_key g.owed.keys hx hs h
    split
    · rename_i ch hp
      split
      · rename_i hc
        split
        · let ch' : Channel := { ch with busy := true }
          refine ⟨g.ask_live (ch' := ch') (r := .drain ch.number) hs hp hc.2.1 rfl rfl
            ⟨nofun, nofun⟩, w.apart_ask _ g.owed.ended
            fun x hx hk => (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left, ?_⟩
          intro x hx hk hd
          rcases w.ask_cases s.key (.drain ch.number)
            (put w.state.slots { s with phase := .live ch' }) g.owed.ended with
            h | ⟨_, _, _, _, _, _, h, h', _⟩
          · rw [h] at hx; cases hx
          · rw [h] at hx
            rcases mem_put hx with rfl | ⟨_, h⟩
            · rcases hd with hd | ⟨hd, _⟩ | hd
              · rw [show s.ending = _ from hc.1] at hd; cases hd
              · cases hd
              · rw [h'] at hd
                exact q s hs rfl ch hp hd
            · exact h hk
        · exact delete_good g hs hp
      · rename_i hc
        refine ⟨g, .refl _ w, not_due a q fun x hx hk ch' hp' => ?_⟩
        rw [only x hx hk] at hp' ⊢
        rw [hp] at hp'; cases hp'
        exact hc
    · rename_i hp
      refine ⟨g, .refl _ w, fun x hx hk => ?_⟩
      obtain ⟨ch, h1, _⟩ := a s hs rfl
      exact absurd h1 (hp ch)

/-- Serving a stream leaves nothing due for it and touches no other. -/
theorem serve_good (g : w.Sound) (k : StreamKey) : (w.serve k).Sound ∧ Apart k w (w.serve k) ∧
    ∀ x ∈ (w.serve k).state.slots, x.key = k → ¬ (w.serve k).state.Due x := by
  unfold serve
  split
  · rename_i h
    exact ⟨g, .refl k w, fun x hx hk => absurd hk (find_none h x hx)⟩
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    have only : ∀ x ∈ w.state.slots, x.key = s.key → x = s := fun x hx h => eq_of_key g.owed.keys hx hs h
    split
    · rename_i hp
      split
      · obtain ⟨h1, h2⟩ := w.apart_gone s (ev := .closed s.key) rfl
        exact ⟨g.gone s rfl, h1, fun x hx hk => absurd hk (h2 x hx)⟩
      · rename_i hn
        split
        · refine ⟨g.create hs hp, ?_⟩
          unfold Step.create
          dsimp only
          split
          · rename_i sent ok
            refine ⟨.inr ⟨fun _ => (Client.State.request_ok ok).1, fun x hx hk =>
              (mem_put hx).elim (fun h => absurd (h ▸ rfl) hk) And.left, fun _ h _ => h⟩, ?_⟩
            intro x hx hk hd
            rcases mem_put hx with rfl | ⟨_, h⟩
            · exact hd
            · exact h hk
          · obtain ⟨h1, h2⟩ := w.apart_gone s (ev := .failed s.key (toString ‹Error›)) rfl
            exact ⟨h1, fun x hx hk => absurd hk (h2 x hx)⟩
        · rename_i hr
          refine ⟨g, .refl _ w, fun x hx hk hd => ?_⟩
          rw [only x hx hk] at hd
          unfold State.Due at hd
          rw [hp] at hd
          exact hd.elim hn hr
    · rename_i ch hp
      split
      · exact delete_good g hs hp
      · rename_i hn
        obtain ⟨g1, a1, q1⟩ := control_good g hs hp hn
        have room : ∀ e ∈ (w.control s ch).state.session.entries, e.key = s.key →
            e.stream.contents.length ≤ lim.audioQueue := fun e _ _ => by
          have h1 : e.stream.contents.length = e.stream.queue.queued := e.stream.queue.length_contents
          rw [h1]
          exact Nat.le_trans e.stream.queue.queued_le_cap e.stream.queue.cap_le
        obtain ⟨g2, a2, q2, r2⟩ := pump_good lim.audioQueue s.key g1 q1 room
        obtain ⟨g3, r3, n3⟩ := finish_good g2 a2 q2
        refine ⟨g3, ?_, n3⟩
        have e2 : (w.control s ch).state.slots = [] →
            (pump lim.audioQueue (w.control s ch) s.key).state.slots = [] := fun h => by
          rw [pump_nil _ _ _ h]; exact h
        refine (a1.trans r2 e2).trans r3 fun h => ?_
        unfold finish
        rw [h]
        exact h
    · rename_i h1 h2
      refine ⟨g, .refl _ w, fun x hx hk hd => ?_⟩
      rw [only x hx hk] at hd
      unfold State.Due at hd
      split at hd
      · exact h1 ‹_›
      · exact hd
      · exact hd
      · exact h2 _ ‹_›

/-- **Progress.** After the table has been served nothing is due any more: what could be sent has
been sent. -/
theorem settle_good (g : w.Sound) : w.settle.Sound ∧ w.settle.Rests := by
  unfold settle
  suffices h : ∀ (l : List StreamKey) (w : Step lim), w.Sound →
      (∀ x ∈ w.state.slots, x.key ∉ l → ¬ w.state.Due x) →
      (l.foldl serve w).Sound ∧ (l.foldl serve w).Rests from
    h _ w g fun x hx hn => absurd (List.mem_map_of_mem hx) hn
  intro l
  induction l with
  | nil => exact fun w g h => ⟨g, fun x hx => h x hx (List.not_mem_nil)⟩
  | cons k l ih =>
    intro w g h
    obtain ⟨g1, a1, n1⟩ := serve_good g k
    refine ih _ g1 fun x hx hn => ?_
    by_cases hk : x.key = k
    · exact n1 x hx hk
    · obtain ⟨h1, h2⟩ := a1.rest hx hk
      exact fun hd => h x h1 (fun hm => (List.mem_cons.mp hm).elim hk hn) (h2 hd)

end Step

/-! ## Taking in an input -/

namespace State

variable {lim : Limits} {s : State lim}

/-- The state of the device fits together: `Step.Sound` for a state. -/
def Sound (s : State lim) : Prop := Step.Sound { state := s }

/-- Without open streams only an answer to a creation could open one. -/
theorem hear_wanted {w : Step lim} {ev : Client.Event StreamKey} (ha : ev.answers = none)
    (h : ∀ x ∈ w.state.slots, x.phase = .wanted) : ∀ x ∈ (w.hear ev).state.slots, x.phase = .wanted := by
  have none_ (c : UInt32) : onChannel w.state.slots c = none := by
    unfold onChannel
    rw [List.findSome?_eq_none_iff]
    intro x hx
    rw [h x hx]
  unfold Step.hear
  split
  · exact h
  · cases ev with
    | reply e b => cases ha
    | error e c => cases ha
    | notice m =>
      have e : w.notice m = w := by
        cases m with
        | underflow c => cases c <;> simp only [Step.notice, none_]
        | _ => simp only [Step.notice, none_]
      dsimp only; rw [e]; exact h
    | failed r =>
      dsimp only
      split
      · exact h
      · unfold Step.lose
        split
        · exact h
        · exact fun x hx => nomatch hx
    | _ => exact h

/-- With all streams waiting, events that answer nothing leave them waiting. -/
theorem hears_wanted (evs : List (Client.Event StreamKey)) {w : Step lim}
    (ha : evs.filterMap Client.Event.answers = []) (h : ∀ x ∈ w.state.slots, x.phase = .wanted) :
    ∀ x ∈ (evs.foldl Step.hear w).state.slots, x.phase = .wanted := by
  induction evs generalizing w with
  | nil => exact h
  | cons ev evs ih =>
    rw [List.filterMap_cons] at ha
    split at ha
    · exact ih ha (hear_wanted ‹_› h)
    · cases ha

/-- After the end of the connection the device is lost or all its streams wait. -/
theorem hear_failed (w : Step lim) (r : Client.Failure) : (w.hear (.failed r)).state.over = true ∨
    ∀ x ∈ (w.hear (.failed r)).state.slots, x.phase = .wanted := by
  unfold Step.hear
  split
  · exact .inl ‹_›
  · dsimp only
    split
    · rename_i h
      exact .inr fun x hx => by simpa using List.all_eq_true.mp h.2 x hx
    · unfold Step.lose
      split
      · exact .inl ‹_›
      · exact .inl rfl

/-- What the client says does not change the client. -/
theorem client_pass (w : Step lim) (a : Action) : (w.pass a).state.client = w.state.client := by
  unfold Step.pass; repeat' split
  all_goals rfl

/-- The client does not change over telling the session an event. -/
theorem client_tell (w : Step lim) (ev : Audio.Event) :
    (w.tell ev).state.client = w.state.client := by
  have h (l : List Action) (v : Step lim) : (l.foldl Step.pass v).state.client = v.state.client
      := by
    induction l generalizing v with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih, client_pass]
  exact h _ _

/-- The client does not change over losing the device. -/
theorem client_lose (w : Step lim) (r : String) : (w.lose r).state.client = w.state.client := by
  unfold Step.lose; split <;> rfl

/-- The client does not change over the end of a stream. -/
theorem client_gone (w : Step lim) (s : Slot) (ev : Audio.Event) :
    (w.gone s ev).state.client = w.state.client := by
  unfold Step.gone; dsimp only; split
  · rfl
  · rw [client_tell]; rfl

/-- The client does not change over giving a stream up. -/
theorem client_forsake (w : Step lim) (s : Slot) (r : String) :
    (w.forsake s r).state.client = w.state.client := by
  unfold Step.forsake; split
  · rfl
  · rw [client_tell]; rfl

/-- The client does not change over what the client says. -/
theorem client_hear (w : Step lim) (ev : Client.Event StreamKey) :
    (w.hear ev).state.client = w.state.client := by
  have done (k : StreamKey) (c : Request.Command) : (w.done k c).state.client = w.state.client := by
    unfold Step.done; repeat' split
    all_goals first | rfl | exact client_gone _ _ _
  unfold Step.hear
  split
  · rfl
  · cases ev with
    | authenticated v => rfl
    | ready i => rfl
    | reply e b =>
      cases b with
      | created c =>
        show (w.created e.key c).state.client = _
        unfold Step.created; dsimp only; repeat' split
        all_goals first
          | rfl | exact client_lose _ _ | (rw [client_tell]; rfl) | (rw [client_forsake]; rfl)
      | _ => exact done _ _
    | error e c =>
      show (w.refused e.key e.command c).state.client = _
      unfold Step.refused; repeat' split
      all_goals first | rfl | exact client_gone _ _ _ | exact client_forsake _ _ _
    | notice m =>
      show (w.notice m).state.client = _
      unfold Step.notice; repeat' split
      all_goals first | rfl | exact client_gone _ _ _ | exact client_tell _ _
    | failed r =>
      dsimp only; split
      · rfl
      · exact client_lose _ _

/-- What the client says does not change the client. -/
theorem client_hears (evs : List (Client.Event StreamKey)) (w : Step lim) :
    (evs.foldl Step.hear w).state.client = w.state.client := by
  induction evs generalizing w with
  | nil => rfl
  | cons ev evs ih => rw [List.foldl_cons, ih, client_hear]

/-- The answers in the events are not outstanding after them. -/
theorem owed_hears {evs : List (Client.Event StreamKey)} (fine : ∀ ev ∈ evs, FineEvent ev)
    {tail : List Pending} {w : Step lim}
    (g : Owed [] (evs.filterMap Client.Event.answers ++ tail) w.state) :
    Owed [] tail (evs.foldl Step.hear w).state := by
  induction evs generalizing w with
  | nil => exact g
  | cons ev evs ih =>
    refine ih (fun e he => fine e (List.mem_cons_of_mem _ he))
      (Step.owed_hear (fine ev (List.mem_cons_self ..)) ?_ g)
    rw [List.filterMap_cons]
    cases ev.answers <;> rfl

/-- The order of the requests does not matter. -/
theorem _root_.LeanGtk.Pulse.Playback.Owed.perm {l m : List Pending} (g : Owed [] l s)
    (h : l.Perm m) : Owed [] m s :=
  ⟨g.keys, g.given, fun e he => g.known e (h.mem_iff.mpr he), fun x hx =>
    (g.slots x hx).other (owed_perm h.symm _) (fun _ ha _ => h.mem_iff.mpr ha)
      fun _ ha _ _ => h.mem_iff.mp ha,
    fun k => owed_perm h k ▸ g.most k, g.ends, g.gone, g.ended⟩

/-- When the connection has ended, nothing is outstanding and no stream is open. -/
theorem sound_end {l : List Pending} {w : Step lim} (g : Owed [] l w.state) (r : Client.Failure)
    (hf : w.state.client.phase.isFailed = true) : (w.hear (.failed r)).Sound := by
  have g' : Owed [] l (w.hear (.failed r)).state := Step.owed_hear trivial rfl g
  have all : ∀ x ∈ (w.hear (.failed r)).state.slots, x.phase = .wanted := by
    rcases hear_failed w r with h | h
    · intro x hx; rw [g'.ended h] at hx; cases hx
    · exact h
  refine ⟨?_, .inr all⟩
  have e : (w.hear (.failed r)).state.client.phase.pending = [] := by
    rw [client_hear]
    obtain ⟨_, h⟩ := Client.Phase.isFailed_iff.mp hf
    rw [h]; rfl
  rw [e]
  exact ⟨g'.keys, g'.given, (fun _ h => nomatch h), (fun x hx => by
    unfold Slot.Owes; rw [all x hx]; rfl), fun _ => Nat.zero_le _, g'.ends, g'.gone, g'.ended⟩

/-- Bytes of the server keep the state sound. -/
theorem sound_receive (g : Sound s) (b : ByteArray) {w : Step lim}
    (hw : w.state = { s with client := (s.client.receive b).state }) :
    Step.Sound ((s.client.receive b).events.toList.foldl Step.hear w) := by
  obtain ⟨lost, hp, hl⟩ := s.client.receive_answers b
  obtain ⟨fine, stay⟩ := fine_receive s.client b
  have fine : ∀ ev ∈ (s.client.receive b).events.toList, FineEvent ev :=
    fun ev h => fine ev (by simpa using h)
  have g0 : Owed [] ((s.client.receive b).events.toList.filterMap Client.Event.answers ++
      ((s.client.receive b).state.phase.pending ++ lost)) w.state := by
    rw [hw]; exact (g.owed.perm hp).congr rfl rfl rfl
  have hc : w.state.client = (s.client.receive b).state := by rw [hw]
  cases hf : (s.client.receive b).state.phase.isFailed with
  | false =>
    rw [hl hf, List.append_nil] at g0 hp
    refine ⟨by rw [client_hears, hc]; exact owed_hears fine g0, ?_⟩
    rw [client_hears, hc]
    cases hs : s.client.phase.isReady with
    | true => exact .inl ((stay hs).resolve_right (by rw [hf]; nofun))
    | false =>
      right
      have h0 : s.client.phase.pending = [] := pending_nil hs
      rw [h0] at hp
      refine hears_wanted _ (List.append_eq_nil_iff.mp hp.nil_eq.symm).1 ?_
      rw [hw]
      exact g.ready.resolve_left (by show ¬ s.client.phase.isReady = true; rw [hs]; nofun)
  | true =>
    cases hs : s.client.phase.isFailed with
    | true =>
      have e := s.client.receive_failed b hs
      rw [e] at hw ⊢
      have hw : w.state = s := hw
      exact ⟨by rw [show ([].foldl Step.hear w) = w from rfl, hw]; exact g.owed,
        by rw [show ([].foldl Step.hear w) = w from rfl, hw]; exact g.ready⟩
    | false =>
      rcases s.client.receive_outcome b hs with ⟨h, _⟩ | ⟨r, before, _, he, _⟩
      · rw [hf] at h; cases h
      · rw [he, Array.toList_push] at g0 fine ⊢
        rw [List.foldl_append]
        rw [List.filterMap_append, List.append_assoc] at g0
        refine sound_end (owed_hears (fun ev h => fine ev (List.mem_append_left _ h)) g0) r ?_
        rw [client_hears, hc]; exact hf

/-- The end of the connection keeps the state sound. -/
theorem sound_disconnect (g : Sound s) {w : Step lim}
    (hw : w.state = { s with client := s.client.disconnect.state }) :
    Step.Sound (s.client.disconnect.events.toList.foldl Step.hear w) := by
  unfold Client.State.disconnect at hw ⊢
  split at hw
  · rename_i hf
    rw [ite_eq_left hf]
    have hw : w.state = s := hw
    exact ⟨by rw [show ([].foldl Step.hear w) = w from rfl, hw]; exact g.owed,
      by rw [show ([].foldl Step.hear w) = w from rfl, hw]; exact g.ready⟩
  · rename_i hf
    rw [ite_eq_right hf]
    refine sound_end (l := s.client.phase.pending) ?_ .closed (by rw [hw]; rfl)
    rw [hw]; exact g.owed.congr rfl rfl rfl

/-- Actions change neither the client nor which streams wait. -/
theorem wanted_pass {w : Step lim} (a : Action) (h : ∀ x ∈ w.state.slots, x.phase = .wanted) :
    ∀ x ∈ (w.pass a).state.slots, x.phase = .wanted := by
  unfold Step.pass
  split
  · rename_i y hy
    split
    · exact h
    · intro x hx
      rcases mem_put hx with rfl | ⟨hx, _⟩
      · rcases (wish_phase y a).2 with e | ⟨_, _, e, _⟩
        · rw [e]; exact h y (find_some hy).1
        · rw [h y (find_some hy).1] at e; cases e
      · exact h x hx
  · exact h

/-- Every action but an opening is passed on. -/
theorem order_pass (w : Step lim) (a : Action) (h : ∀ k i f l c, a ≠ .open k i f l c) :
    w.order a = w.pass a := by
  cases a with
  | «open» k i f l c => exact absurd rfl (h k i f l c)
  | _ => rfl

/-- Doing what the session tells keeps the state sound. -/
theorem sound_orders (l : List Action) (h : ∀ a ∈ l, ∀ k i f l c, a ≠ .open k i f l c)
    {w : Step lim} (g : Owed l w.state.client.phase.pending w.state)
    (hr : w.state.client.phase.isReady = true ∨ ∀ x ∈ w.state.slots, x.phase = .wanted) :
    (l.foldl Step.order w).Sound := by
  induction l generalizing w with
  | nil => exact ⟨g, hr⟩
  | cons a l ih =>
    rw [List.foldl_cons, order_pass w a (h a (List.mem_cons_self ..))]
    refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) ?_ ?_
    · rw [client_pass]; exact Step.owed_pass g
    · rw [client_pass]; exact hr.imp_right (wanted_pass a)

/-- What `describe` asks after the opening opens nothing. -/
theorem describe_rest (e : Audio.Session.Entry lim) :
    ∀ a ∈ (if e.stream.paused then [Action.cork e.key true] else []) ++
      Audio.Session.readyFor e.key e.stream, ∀ k i f l c, a ≠ .open k i f l c := by
  intro a ha k i f l c
  rcases List.mem_append.mp ha with ha | ha
  · split at ha
    · rw [List.mem_singleton.mp ha]; nofun
    · cases ha
  · unfold Audio.Session.readyFor at ha
    split at ha
    · rw [List.mem_singleton.mp ha]; nofun
    · cases ha

/-- A request of the app keeps the state sound. -/
theorem sound_request (g : Sound s) (r : Audio.Request) : (s.takeIn (.request r)).Sound := by
  have hle : s.session.nextKey ≤ (s.session.handle r).session.nextKey :=
    s.session.step_nextKey (.request r)
  have told : ∀ k, k ∈ (s.session.handle r).session.leaving → k ∉ s.session.leaving →
      .drain k ∈ (s.session.handle r).actions ∨ .close k ∈ (s.session.handle r).actions :=
    fun k => (s.session.told_step (.request r) k).1
  have g1 : Owed (s.session.handle r).actions s.client.phase.pending
      { s with session := (s.session.handle r).session } :=
    ⟨g.owed.keys, fun x hx => Nat.lt_of_lt_of_le (g.owed.given x hx) hle,
      fun e he => Nat.lt_of_lt_of_le (g.owed.known e he) hle, g.owed.slots, g.owed.most,
      fun x hx hf hl => by
        by_cases ho : x.key ∈ s.session.leaving
        · exact (g.owed.ends x hx hf ho).imp_right fun h => h.elim nofun nofun
        · exact .inr (told x.key hl ho),
      g.owed.gone, g.owed.ended⟩
  simp only [takeIn]
  rcases handle_actions s.session r with h | ⟨e, h1, h2, h3, h4⟩
  · exact sound_orders _ h g1 g.ready
  · rw [h4] at g1 told ⊢
    unfold Audio.Session.describe at g1 told ⊢
    rw [List.foldl_cons]
    have tail {k j : StreamKey} {i : Audio.StreamId} {f : Audio.Spec} {n c : Nat} {a : Action}
        {l : List Action} (h : a = .drain k ∨ a = .close k) (hm : a ∈ .open j i f n c :: l) :
        a ∈ l :=
      (List.mem_cons.mp hm).resolve_left fun e => by rcases h with h | h <;> rw [h] at e <;> cases e
    refine sound_orders _ (describe_rest e) ?_ ?_
    · simp only [Step.order]
      by_cases ho : s.over = true
      · rw [ite_eq_left ho]
        refine { g1 with ends := fun x hx hf hl => (g1.ends x hx hf hl).imp_right (.imp ?_ ?_) }
        · exact tail (.inl rfl)
        · exact tail (.inr rfl)
      · rw [ite_eq_right ho]
        let y : Slot := { key := e.key, spec := e.stream.deviceSpec, latency := e.stream.latency }
        have mem : ∀ x ∈ s.slots ++ [y], x ∈ s.slots ∨ x = y := fun x hx =>
          (List.mem_append.mp hx).imp_right List.mem_singleton.mp
        constructor
        · show ((s.slots ++ [y]).map _).Nodup
          rw [List.map_append, List.nodup_append]
          refine ⟨g.owed.keys, by simp, ?_⟩
          intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          have hb : b = e.key := by simpa using hb
          exact absurd (g.owed.given x hx) (by rw [hab, hb, h1]; exact Nat.lt_irrefl _)
        · intro x hx
          rcases mem x hx with hx | rfl
          · exact g1.given x hx
          · show e.key < (s.session.handle r).session.nextKey
            rw [h3, h1]; exact Nat.lt_succ_self _
        · exact g1.known
        · intro x hx
          rcases mem x hx with hx | rfl
          · exact g1.slots x hx
          · show owed s.client.phase.pending e.key = 0
            refine Nat.eq_zero_of_not_pos fun h => ?_
            obtain ⟨a, ha, hk⟩ := mem_of_owed h
            exact absurd (g.owed.known a ha) (by rw [hk, h1]; exact Nat.lt_irrefl _)
        · exact g1.most
        · intro x hx hf hl
          rcases mem x hx with hx | rfl
          · exact (g1.ends x hx hf hl).imp_right (.imp (tail (.inl rfl))
              (tail (.inr rfl)))
          · have := told e.key hl fun h =>
              absurd (s.session.wf.leaving_lt _ h) (by rw [h1]; exact Nat.lt_irrefl _)
            exact .inr (this.imp (tail (.inl rfl))
              (tail (.inr rfl)))
        · intro x hx hf
          rcases mem x hx with hx | rfl
          · exact g1.gone x hx hf
          · cases hf
        · exact fun h => absurd h ho
    · simp only [Step.order]
      split
      · exact g.ready
      · refine g.ready.imp_right fun h x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact h x hx
        · rw [List.mem_singleton.mp hx]

/-- Any input keeps the state sound. -/
theorem sound_takeIn (g : Sound s) (i : Input) : (s.takeIn i).Sound := by
  have still : Step.Sound { state := s } := g
  cases i with
  | request r => exact sound_request g r
  | receive b =>
    simp only [takeIn]
    split
    · exact still
    · exact sound_receive g b rfl
  | disconnect => exact sound_disconnect g rfl
  | lose r => exact Step.Sound.lose still r
  | expire k r =>
    simp only [takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, rfl⟩ := find_some h
      split
      · exact Step.Sound.gone still x rfl
      · exact Step.Sound.gone still x rfl
      · rename_i h1 h2
        refine ⟨by rw [client_forsake]; exact Step.owed_forsake g.owed hx r, .inl ?_⟩
        rw [client_forsake]
        exact g.ready.resolve_right fun h => h1 (h x hx)
  | reconnect c =>
    simp only [takeIn]
    split
    · rename_i hc
      split
      · rename_i cl b hs
        have p0 : s.client.phase.pending = [] := by
          obtain ⟨_, h⟩ := Client.Phase.isFailed_iff.mp hc.2
          rw [h]; rfl
        have p1 : cl.phase.pending = [] := by
          unfold Client.start at hs
          split at hs
          · cases hs; rfl
          · cases hs
          · cases hs
        refine ⟨?_, .inr (g.ready.resolve_left ?_)⟩
        · show Owed [] cl.phase.pending _
          rw [p1, ← p0]; exact g.owed.congr rfl rfl rfl
        · obtain ⟨_, h⟩ := Client.Phase.isFailed_iff.mp hc.2
          show ¬ s.client.phase.isReady = true
          rw [h]; nofun
      · exact Step.Sound.lose still _
    · exact still
  | silent ev =>
    simp only [takeIn]
    split
    · exact still
    · rename_i k hk
      split
      · exact still
      · rename_i hh
        have g' := g.owed.event ev
        refine ⟨{ g' with ends := fun x hx hf hl => (g'.ends x hx hf hl).imp_right fun h => ?_ },
          g.ready⟩
        have hx' : x.key = k := by
          rcases h with h | h <;> exact event_own _ hk _ h
        exfalso
        apply hh
        unfold holds
        split
        · rename_i y hy
          obtain ⟨h1, h2⟩ := find_some hy
          rw [eq_of_key g.owed.keys h1 hx (h2.trans hx'.symm), hf]; rfl
        · rename_i hn
          exact absurd hx' (find_none hn x hx)
  | measure k =>
    simp only [takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, _⟩ := find_some h
      split
      · rename_i ch hp
        refine ⟨g.owed.put_same hx rfl id id
          ((g.owed.slots x hx).same rfl id (.inr ⟨ch, _, hp, rfl, rfl, rfl⟩)) (g.owed.gone x hx),
          .inl (g.ready.resolve_right fun h => ?_)⟩
        rw [h x hx] at hp; cases hp
      · exact still
  | release k =>
    simp only [takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, _⟩ := find_some h
      split
      · rename_i ch hp
        refine ⟨g.owed.put_same hx rfl id id
          ((g.owed.slots x hx).same rfl id (.inr ⟨ch, _, hp, rfl, rfl, rfl⟩)) (g.owed.gone x hx),
          .inl (g.ready.resolve_right fun h => ?_)⟩
        rw [h x hx] at hp; cases hp
      · exact still

/-- A new device is sound. -/
theorem sound_start {config : Config} {cookie : Cookie} {bytes : ByteArray}
    (ok : start lim config cookie = .ok (s, bytes)) : Sound s := by
  unfold start at ok
  split at ok
  · rename_i cl b _ hs
    cases ok
    refine ⟨⟨List.nodup_nil, (fun _ h => nomatch h), fun e he => ?_, (fun _ h => nomatch h),
      fun k => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ => rfl⟩,
      .inr fun _ h => nomatch h⟩
    all_goals
      have p1 : cl.phase.pending = [] := by
        unfold Client.start at hs
        split at hs
        · cases hs; rfl
        · cases hs
        · cases hs
    · replace he : e ∈ cl.phase.pending := he
      rw [p1] at he; cases he
    · show owed cl.phase.pending k ≤ 2
      rw [p1]; exact Nat.zero_le _
  · cases ok
  · cases ok

/-- One input: the state stays sound, and nothing is left that could be sent. -/
theorem sound_step (g : Sound s) (i : Input) : Sound (s.step i).state ∧ (s.step i).Rests := by
  obtain ⟨h1, h2⟩ := Step.settle_good (sound_takeIn g i)
  exact ⟨⟨h1.owed, h1.ready⟩, h2⟩

end State

/-- After any inputs the state is sound and nothing is due. -/
theorem History.sound {lim : Limits} {config : Config} {cookie : Cookie} {s : State lim}
    {bytes : ByteArray} (ok : State.start lim config cookie = .ok (s, bytes)) (is : List Input) :
    let h := History.run { state := s } is
    State.Sound h.state ∧ ∀ x ∈ h.state.slots, ¬ h.state.Due x := by
  have key : ∀ (is : List Input) (h : History lim), State.Sound h.state →
      (∀ x ∈ h.state.slots, ¬ h.state.Due x) →
      State.Sound (h.run is).state ∧ ∀ x ∈ (h.run is).state.slots, ¬ (h.run is).state.Due x := by
    intro is
    induction is with
    | nil => exact fun h g r => ⟨g, r⟩
    | cons i is ih =>
      intro h g r
      obtain ⟨h1, h2⟩ := State.sound_step g i
      exact ih (h.step i) h1 h2
  refine key is { state := s } (State.sound_start ok) fun x hx => ?_
  unfold State.start at ok
  split at ok
  · cases ok; cases hx
  · cases ok
  · cases ok

/-! ## The end of a stream is always reported -/

section Reports

variable {lim : Limits} {k : StreamKey}

/-- The stream is on the server and has not failed. -/
def Held (k : StreamKey) (l : List Slot) : Prop := ∃ x ∈ l, x.key = k ∧ x.forsaken = false

/-- The stream is on the server, or the session waits for no end of it. -/
def Settled (k : StreamKey) (st : State lim) : Prop :=
  Held k st.slots ∨ k ∉ st.session.leaving

/-- `State.holds` in terms of the table. -/
theorem held_iff {st : State lim} (hn : (st.slots.map Slot.key).Nodup) :
    st.holds k = true ↔ Held k st.slots := by
  unfold State.holds
  constructor
  · intro h
    split at h
    · rename_i x hx
      exact ⟨x, (find_some hx).1, (find_some hx).2, by simpa using h⟩
    · cases h
  · rintro ⟨x, hx, hk, hf⟩
    split
    · rename_i y hy
      rw [eq_of_key hn (find_some hy).1 hx ((find_some hy).2.trans hk.symm), hf]; rfl
    · rename_i h; exact absurd hk (find_none h x hx)

/-- Changing a slot takes no stream off the table. -/
theorem held_put {l : List Slot} (hn : (l.map Slot.key).Nodup) {x y : Slot} (hx : x ∈ l)
    (hk : y.key = x.key) (hf : y.forsaken = x.forsaken) (h : Held k l) : Held k (put l y) := by
  obtain ⟨z, hz, hzk, hzf⟩ := h
  by_cases he : z.key = y.key
  · refine ⟨y, Step.mem_put_self hx hk, he ▸ hzk, ?_⟩
    rw [hf, ← eq_of_key hn hz hx (he.trans hk)]; exact hzf
  · exact ⟨z, List.mem_map.mpr ⟨z, hz, ite_eq_right he⟩, hzk, hzf⟩

/-- Dropping a slot leaves the other streams. -/
theorem held_drop {l : List Slot} {j : StreamKey} (hj : k ≠ j) (h : Held k l) :
    Held k (drop l j) := by
  obtain ⟨z, hz, hzk, hzf⟩ := h
  exact ⟨z, List.mem_filter.mpr ⟨hz, by simp [hzk, hj]⟩, hzk, hzf⟩

/-- After a failure or an end that the device reports, the session waits for nothing more. -/
theorem ended_event (s : Audio.Session lim) {ev : Audio.Event}
    (h : (∃ r, ev = .failed k r) ∨ ev = .closed k) : k ∉ (s.event ev).session.leaving := by
  have hb : k ∉ (s.before ev).leaving := by
    rcases h with ⟨r, rfl⟩ | rfl <;> exact fun h => by simpa using (List.mem_filter.mp h).2
  rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨_, _, _, e⟩ | ⟨x, hx, hkx, hc, e⟩
  · rcases h with ⟨_, h⟩ | h <;> cases h
  · rw [e]; exact hb
  · rw [e]
    show k ∉ Audio.Session.leavingAfter _ _ _
    have : (x.device ev).stream.isClosed = x.stream.isClosed := by
      rcases h with ⟨r, rfl⟩ | rfl <;> exact Audio.Session.isClosed_fail _ _
    unfold Audio.Session.leavingAfter
    rw [this, ite_eq_right fun h => by rw [h.2] at h; exact absurd h.1 nofun]
    exact hb

/-- An event makes no other stream wait for its end. -/
theorem leaving_event (s : Audio.Session lim) {ev : Audio.Event} {j : StreamKey}
    (hj : ev.key? = some j) (hk : k ≠ j) (h : k ∈ (s.event ev).session.leaving) :
    k ∈ s.leaving := by
  refine Classical.byContradiction fun hn => ?_
  rcases (s.told_step (.device ev) k).1 h hn with h | h <;> exact hk (event_own s hj _ h)

namespace Step

variable {l m : List Pending} {w : Step lim}

/-- An action does not change the session. -/
theorem session_pass (w : Step lim) (a : Action) : (w.pass a).state.session = w.state.session := by
  unfold pass; repeat' split
  all_goals rfl

/-- Actions do not change the session. -/
theorem session_passes (as : List Action) (w : Step lim) :
    (as.foldl pass w).state.session = w.state.session := by
  induction as generalizing w with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons, ih, session_pass]

/-- Actions take no stream off the table. -/
theorem held_passes (as : List Action) {w : Step lim} (hn : (w.state.slots.map Slot.key).Nodup)
    (h : Held k w.state.slots) : Held k (as.foldl pass w).state.slots := by
  induction as generalizing w with
  | nil => exact h
  | cons a as ih =>
    have : ((w.pass a).state.slots.map Slot.key).Nodup ∧ Held k (w.pass a).state.slots := by
      unfold pass
      split
      · rename_i s hs
        split
        · exact ⟨hn, h⟩
        · obtain ⟨h1, _, h3, _⟩ := wish_same s a
          exact ⟨by show ((put _ _).map _).Nodup; rw [keys_put]; exact hn,
            held_put hn (find_some hs).1 h1 h3 h⟩
      · exact ⟨hn, h⟩
    exact ih this.1 this.2

/-- The session hears of a stream that is on the server, or of the end of one. -/
theorem settled_tell (hn : (w.state.slots.map Slot.key).Nodup) {ev : Audio.Event}
    {j : StreamKey} (hj : ev.key? = some j)
    (h : Held j w.state.slots ∨ (∃ r, ev = .failed j r) ∨ ev = .closed j)
    (g : Settled k w.state) : Settled k (w.tell ev).state := by
  by_cases hh : Held k w.state.slots
  · exact .inl (held_passes _ hn hh)
  · right
    unfold tell
    rw [session_passes]
    show k ∉ (w.state.session.event ev).session.leaving
    by_cases hk : k = j
    · subst hk; exact ended_event _ (h.resolve_left hh)
    · exact fun h' => (g.resolve_left hh) (leaving_event _ hj hk h')

/-- No stream leaves the table unreported over losing the device. -/
theorem settled_lose (hs : w.state.over = true → Settled k w.state) (r : String) :
    Settled k (w.lose r).state := by
  unfold lose
  split
  · exact hs ‹_›
  · exact .inr (List.not_mem_nil)

/-- No stream leaves the table unreported over the end of a stream. -/
theorem settled_gone (hn : (w.state.slots.map Slot.key).Nodup) {s : Slot}
    (hs : s ∈ w.state.slots) {ev : Audio.Event}
    (h : (∃ r, ev = .failed s.key r) ∨ ev = .closed s.key) (g : Settled k w.state) :
    Settled k (w.gone s ev).state := by
  have hj : ev.key? = some s.key := by rcases h with ⟨_, rfl⟩ | rfl <;> rfl
  by_cases hk : k = s.key
  · subst hk
    rw [gone_eq _ _ hj]
    split
    · rename_i hf
      refine .inr (g.resolve_left ?_)
      rintro ⟨x, hx, hxk, hxf⟩
      rw [eq_of_key hn hx hs hxk, hf] at hxf; cases hxf
    · exact .inr (ended_event _ h)
  · have g' : Settled k (w.withSlots (drop w.state.slots s.key)).state := g.imp_left (held_drop hk)
    unfold gone
    dsimp only
    split
    · exact g'
    · exact settled_tell ((List.filter_sublist.map _).nodup hn) hj (.inr h) g'

/-- No stream leaves the table unreported over a changed slot. -/
theorem settled_put (hn : (w.state.slots.map Slot.key).Nodup) {x y : Slot}
    (hx : x ∈ w.state.slots) (hk : y.key = x.key) (hf : y.forsaken = x.forsaken)
    (g : Settled k w.state) : Settled k (w.withSlots (put w.state.slots y)).state :=
  g.imp_left (held_put hn hx hk hf)

/-- The keys stay distinct when a slot changes. -/
theorem nodup_put {l : List Slot} (hn : (l.map Slot.key).Nodup) (y : Slot) :
    ((put l y).map Slot.key).Nodup := by rw [keys_put]; exact hn

/-- No stream leaves the table unreported over giving a stream up. -/
theorem settled_forsake (hn : (w.state.slots.map Slot.key).Nodup) (s : Slot) (r : String) (g :
    Settled k w.state) :
    Settled k (w.forsake s r).state := by
  unfold forsake
  split
  · exact g
  · by_cases hk : k = s.key
    · subst hk
      right
      unfold tell
      rw [session_passes]
      exact ended_event _ (.inl ⟨r, rfl⟩)
    · refine settled_tell (nodup_put hn _) rfl (.inr (.inl ⟨r, rfl⟩)) (g.imp_left ?_)
      rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, List.mem_map.mpr ⟨x, hx, ite_eq_right (h1 ▸ hk)⟩, h1, h2⟩

/-- No stream leaves the table unreported over what the client says. -/
theorem settled_hear (hn : (w.state.slots.map Slot.key).Nodup) (ev : Client.Event StreamKey)
    (g : Settled k w.state) : Settled k (w.hear ev).state := by
  have done (j : StreamKey) (c : Request.Command) : Settled k (w.done j c).state := by
    unfold done
    split
    · exact g
    · rename_i s h
      obtain ⟨hs, rfl⟩ := find_some h
      split
      · exact settled_put hn hs rfl rfl g
      · split
        · exact settled_gone hn hs (.inr rfl) g
        · exact g
      · exact g
  unfold hear
  split
  · exact g
  · cases ev with
    | authenticated v => exact g
    | ready i => exact g
    | reply e b =>
      cases b with
      | created c =>
        show Settled k (w.created e.key c).state
        unfold created
        split
        · rename_i s _ h
          obtain ⟨hs, hk⟩ := find_some h
          split
          · rename_i corked _
            let ch : Channel := { number := c.channel, credit := c.credit.toNat, corked }
            have g' : Settled k (w.withSlots (put w.state.slots { s with phase := .live ch })).state :=
              settled_put hn hs rfl rfl g
            have hs' : ({ s with phase := .live ch } : Slot) ∈
              put w.state.slots { s with phase := .live ch } := mem_put_self hs rfl
            dsimp only
            split
            · split
              · exact g'
              · rename_i hf
                exact settled_tell (nodup_put hn _) rfl
                  (.inl ⟨_, hs', hk, by simpa using hf⟩) g'
            · exact settled_forsake (nodup_put hn _) _ _ g'
          · exact settled_lose (fun _ => g) _
        · exact settled_lose (fun _ => g) _
      | _ => exact done _ _
    | error e code =>
      show Settled k (w.refused e.key e.command code).state
      unfold refused
      split
      · exact g
      · rename_i s h
        obtain ⟨hs, hk⟩ := find_some h
        rw [← hk]
        repeat' split
        all_goals first
          | exact g | exact settled_gone hn hs (.inl ⟨_, rfl⟩) g
          | exact settled_gone hn hs (.inr rfl) g | exact settled_forsake hn _ _ g
    | notice m =>
      show Settled k (w.notice m).state
      unfold notice
      split
      · split
        · rename_i s _ h
          exact settled_put (x := s) hn (onChannel_some h).1 rfl rfl g
        · exact g
      · split
        · split
          · exact g
          · rename_i h hf
            have hs := (onChannel_some h).1
            exact settled_tell (w := w.withSlots _) (nodup_put hn _) rfl
              (.inl ⟨_, mem_put_self hs rfl, rfl, by simpa using hf⟩)
              (settled_put hn hs rfl rfl g)
        · exact g
      · split <;> exact g
      · split
        · exact settled_gone hn (onChannel_some ‹_›).1 (.inl ⟨_, rfl⟩) g
        · exact g
      · split
        · rename_i s _ h
          exact settled_put (x := s) hn (onChannel_some h).1 rfl rfl g
        · exact g
      all_goals exact g
    | failed r =>
      dsimp only
      split
      · exact g
      · exact settled_lose (fun _ => g) _

/-- No stream leaves the table unreported over one request. -/
theorem settled_ask {l' : List Slot} (hl : Held k w.state.slots → Held k l') {j : StreamKey} {r :
    Request}
    (g : Settled k w.state) : Settled k (w.ask j r l').state := by
  unfold ask
  split
  · exact g.imp_left hl
  · exact settled_lose (fun _ => g) _

/-- No stream leaves the table unreported over the deletion. -/
theorem settled_delete (hn : (w.state.slots.map Slot.key).Nodup) {s : Slot}
    (hs : s ∈ w.state.slots) (ch : Channel) (g : Settled k w.state) :
    Settled k (w.delete s ch).state := by
  refine settled_ask (fun h => ?_) g
  split
  · rename_i hf
    refine held_drop (fun hk => ?_) h
    obtain ⟨x, hx, hxk, hxf⟩ := h
    rw [eq_of_key hn hx hs (hxk.trans hk), hf] at hxf; cases hxf
  · exact held_put hn hs rfl rfl h

/-- The keys stay distinct over actions. -/
theorem nodup_passes (as : List Action) {w : Step lim} (hn : (w.state.slots.map Slot.key).Nodup) :
    ((as.foldl pass w).state.slots.map Slot.key).Nodup := by
  induction as generalizing w with
  | nil => exact hn
  | cons a as ih =>
    refine ih ?_
    unfold pass
    repeat' split
    all_goals first | exact hn | exact nodup_put hn _

/-- No stream leaves the table unreported over the sound of a stream. -/
theorem settled_pump (fuel : Nat) (j : StreamKey) {w : Step lim}
    (hn : (w.state.slots.map Slot.key).Nodup) (g : Settled k w.state) :
    Settled k (pump fuel w j).state := by
  induction fuel generalizing w with
  | zero => exact g
  | succ fuel ih =>
    rcases pump_succ fuel w j with ⟨h, _⟩ | ⟨s, ch, p, b, h1, h2, h3, h4, hy, h5, h6, h⟩ <;> rw [h]
    · exact g
    · obtain ⟨hs, _⟩ := find_some h1
      have hn' : ((w.play s ch p b).state.slots.map Slot.key).Nodup := nodup_put hn _
      refine ih (nodup_passes _ hn') ?_
      by_cases hk : k = s.key
      · exact .inl (held_passes _ hn' ⟨_, mem_put_self hs rfl, hk.symm, h4⟩)
      · rcases g with g | g
        · exact .inl (held_passes _ hn' (held_put hn hs rfl rfl g))
        · right
          rw [session_passes]
          exact fun h => g (leaving_event (ev := .take s.key (budget lim ch)) _ rfl hk h)

/-- No stream leaves the table unreported over serving one stream. -/
theorem settled_serve (sd : w.Sound) (j : StreamKey) (g : Settled k w.state) :
    Settled k (w.serve j).state := by
  have hn := sd.owed.keys
  unfold serve
  split
  · exact g
  · rename_i s h
    obtain ⟨hs, rfl⟩ := find_some h
    split
    · split
      · exact settled_gone hn hs (.inr rfl) g
      · split
        · unfold create
          dsimp only
          split
          · exact g.imp_left (held_put hn hs rfl rfl)
          · exact settled_gone hn hs (.inl ⟨_, rfl⟩) g
        · exact g
    · rename_i ch hp
      split
      · exact settled_delete hn hs ch g
      · rename_i he
        obtain ⟨g1, _, q1⟩ := control_good sd hs hp he
        have c : Settled k (w.control s ch).state := by
          unfold control
          dsimp only
          repeat' split
          all_goals first | exact g | (refine settled_ask ?_ g; exact held_put (x := s) hn hs rfl rfl)
        have room : ∀ e ∈ (w.control s ch).state.session.entries, e.key = s.key →
            e.stream.contents.length ≤ lim.audioQueue := fun e _ _ => by
          have h1 : e.stream.contents.length = e.stream.queue.queued := e.stream.queue.length_contents
          rw [h1]
          exact Nat.le_trans e.stream.queue.queued_le_cap e.stream.queue.cap_le
        obtain ⟨g2, _⟩ := pump_good lim.audioQueue s.key g1 q1 room
        have d := settled_pump lim.audioQueue s.key g1.owed.keys c
        unfold finish
        split
        · exact d
        · rename_i y hy
          obtain ⟨hy, _⟩ := find_some hy
          split
          · split
            · split
              · refine settled_ask ?_ d
                exact held_put g2.owed.keys hy rfl rfl
              · exact settled_delete g2.owed.keys hy _ d
            · exact d
          · exact d
    · exact g

/-- No stream leaves the table unreported over serving the table. -/
theorem settled_settle (sd : w.Sound) (g : Settled k w.state) : Settled k w.settle.state := by
  unfold settle
  generalize w.state.slots.map Slot.key = l
  induction l generalizing w with
  | nil => exact g
  | cons j l ih => exact ih (serve_good sd j).1 (settled_serve sd j g)

end Step

namespace State

variable {s : State lim}

/-- The keys stay distinct over the client's events. -/
theorem settled_hears {evs : List (Client.Event StreamKey)} (fine : ∀ ev ∈ evs, FineEvent ev)
    {tail : List Pending} {w : Step lim}
    (g : Owed [] (evs.filterMap Client.Event.answers ++ tail) w.state) (h : Settled k w.state) :
    Settled k (evs.foldl Step.hear w).state := by
  induction evs generalizing w with
  | nil => exact h
  | cons ev evs ih =>
    refine ih (fun e he => fine e (List.mem_cons_of_mem _ he))
      (Step.owed_hear (fine ev (List.mem_cons_self ..)) ?_ g) (Step.settled_hear g.keys ev h)
    rw [List.filterMap_cons]
    cases ev.answers <;> rfl

/-- A stream that was on the server and is no longer there is one whose end the session knows. -/
theorem settled_step (g : Sound s) (h : Held k s.slots) (i : Input) :
    Settled k (s.step i).state := by
  refine Step.settled_settle (sound_takeIn g i) ?_
  have hn := g.owed.keys
  cases i with
  | request r =>
    simp only [takeIn]
    left
    suffices H : ∀ (l : List Action) (w : Step lim), (w.state.slots.map Slot.key).Nodup →
        (∀ a ∈ l, ∀ k i f l c, a ≠ .open k i f l c) → Held k w.state.slots →
        Held k (l.foldl Step.order w).state.slots by
      rcases handle_actions s.session r with ho | ⟨e, h1, _, _, h4⟩
      · exact H _ _ hn ho h
      · rw [h4]
        unfold Audio.Session.describe
        rw [List.foldl_cons]
        refine H _ _ ?_ (describe_rest e) ?_
        · simp only [Step.order]
          split
          · exact hn
          · show ((s.slots ++ [_]).map _).Nodup
            rw [List.map_append, List.nodup_append]
            refine ⟨hn, by simp, ?_⟩
            intro a ha b hb hab
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            have hb : b = e.key := by simpa using hb
            exact absurd (g.owed.given x hx) (by rw [hab, hb, h1]; exact Nat.lt_irrefl _)
        · simp only [Step.order]
          split
          · exact h
          · obtain ⟨x, hx, h'⟩ := h
            exact ⟨x, List.mem_append_left _ hx, h'⟩
    intro l w hw ho h
    have e : l.foldl Step.order w = l.foldl Step.pass w := by
      clear hw h
      induction l generalizing w with
      | nil => rfl
      | cons a l ih =>
        rw [List.foldl_cons, List.foldl_cons, order_pass w a (ho a (List.mem_cons_self ..))]
        exact ih _ fun a ha => ho a (List.mem_cons_of_mem _ ha)
    rw [e]; exact Step.held_passes l hw h
  | receive b =>
    simp only [takeIn]
    split
    · exact .inl h
    · obtain ⟨lost, hp, _⟩ := s.client.receive_answers b
      exact settled_hears (tail := (s.client.receive b).state.phase.pending ++ lost)
        (fun ev h => (fine_receive s.client b).1 ev (by simpa using h))
        ((g.owed.perm hp).congr rfl rfl rfl) (.inl h)
  | disconnect =>
    simp only [takeIn]
    unfold Client.State.disconnect
    split
    · exact .inl h
    · let c : Client.State lim StreamKey :=
        ⟨.failed .closed, .empty, Client.Phase.wf_failed .., by show 0 < _; omega, fun _ => rfl⟩
      exact Step.settled_hear (w := { state := { s with client := c }, heard := [.failed .closed] })
        hn (.failed .closed) (.inl h)
  | lose r => exact Step.settled_lose (fun _ => .inl h) r
  | expire j r =>
    simp only [takeIn]
    split
    · exact .inl h
    · rename_i x hx
      obtain ⟨hs, rfl⟩ := find_some hx
      split
      · exact Step.settled_gone hn hs (.inl ⟨_, rfl⟩) (.inl h)
      · exact Step.settled_gone hn hs (.inl ⟨_, rfl⟩) (.inl h)
      · exact Step.settled_forsake hn _ _ (.inl h)
  | reconnect c =>
    simp only [takeIn]
    split
    · split
      · exact .inl h
      · exact Step.settled_lose (fun _ => .inl h) _
    · exact .inl h
  | silent ev =>
    simp only [takeIn]
    repeat' split
    all_goals exact .inl h
  | measure j =>
    simp only [takeIn]
    split
    · exact .inl h
    · rename_i x hx
      split
      · exact .inl (held_put hn (find_some hx).1 rfl rfl h)
      · exact .inl h
  | release j =>
    simp only [takeIn]
    split
    · exact .inl h
    · rename_i x hx
      split
      · exact .inl (held_put hn (find_some hx).1 rfl rfl h)
      · exact .inl h

/-- A stream on the server that has ended in the session has a request outstanding, unless
something is due for it. -/
theorem ending_owed (g : Sound s) (rest : ∀ x ∈ s.slots, ¬ s.Due x) (h : Held k s.slots)
    (hl : k ∈ s.session.leaving) : ∃ e ∈ s.client.phase.pending, e.key = k := by
  obtain ⟨x, hx, rfl, hf⟩ := h
  have he : x.ending ≠ .no := (g.owed.ends x hx hf hl).elim id fun h => h.elim nofun nofun
  have ho := g.owed.slots x hx
  have hd := rest x hx
  unfold Slot.Owes at ho
  unfold State.Due at hd
  split at hd
  · exact absurd (.inl he) hd
  · rename_i hp; rw [hp] at ho
    exact mem_of_owed (by rw [ho.1]; exact Nat.one_pos)
  · rename_i hp; rw [hp] at ho
    obtain ⟨e, he, hk, _⟩ := ho; exact ⟨e, he, hk⟩
  · rename_i ch hp; rw [hp] at ho
    simp only [not_or] at hd
    have hb : ch.busy = true := by
      cases hb : ch.busy with
      | true => rfl
      | false =>
        refine absurd ⟨hb, .inr (.inr (.inr ?_))⟩ hd.2.1
        cases hx : x.ending with
        | no => exact absurd hx he
        | drain => rfl
        | now => exact absurd hx hd.1
    have h1 := ho.2.2
    rw [ite_eq_left hb] at h1
    rcases h1 with h1 | ⟨h1, _⟩
    · exact mem_of_owed (by rw [h1]; exact Nat.one_pos)
    · exact absurd h1 hd.1

end State

end Reports

/-! ## Held-back sound and sound without credit -/

section Waits

variable {lim : Limits}

/-- What sound waits for, in facts: the stream is open and has not failed, no flush is wanted, and it
has frames that may play. It waits for more when one of them could go but too few are queued to
begin; and for credit when none can go, although the server was sent nothing of the stream and
neither holds it nor has suspended it. -/
theorem Slot.waits_iff {s : Audio.Session lim} {x : Slot} {w : Wait} :
    x.waits s = some w ↔ ∃ ch, x.phase = .live ch ∧ ch.flush = false ∧ x.forsaken = false ∧
      ∃ e ∈ s.entries, e.key = x.key ∧ e.stream.hasFrames = true ∧ match w with
        | .more => e.stream.deviceSpec.frameBytes ≤ Step.budget lim ch ∧ ch.hold = true ∧
            ample e.stream = false
        | .credit => Step.budget lim ch < e.stream.deviceSpec.frameBytes ∧ ch.written = false ∧
            ch.corked = false ∧ ch.suspended = false := by
  constructor
  · intro h
    unfold waits at h
    split at h
    · rename_i ch e hp he
      obtain ⟨he, hk⟩ := Audio.Session.findKey_some he
      split at h
      · cases h
      · rename_i h1
        simp only [not_or, Bool.not_eq_true, Bool.not_eq_false] at h1
        refine ⟨ch, hp, h1.1, h1.2.1, e, he, hk, h1.2.2, ?_⟩
        split at h
        · rename_i h2
          split at h
          · cases h
          · rename_i h3
            simp only [not_or, Bool.not_eq_true] at h3
            cases h; exact ⟨h2, h3⟩
        · rename_i h2
          split at h
          · rename_i h3; cases h; exact ⟨Nat.le_of_not_lt h2, h3⟩
          · cases h
    · cases h
  · rintro ⟨ch, hp, h1, h2, e, he, hk, h3, h4⟩
    unfold waits
    rw [← hk, Audio.Session.findKey_of_mem he, hp]
    dsimp only
    cases w with
    | more =>
      obtain ⟨a, b, c⟩ := h4
      have : ¬ Step.budget lim ch < e.stream.deviceSpec.frameBytes := Nat.not_lt.mpr a
      simp [h1, h2, h3, this, b, c]
    | credit =>
      obtain ⟨a, b, c, d⟩ := h4
      simp [h1, h2, h3, a, b, c, d]

/-- What the list of waiting sound says. -/
theorem State.mem_waiting {s : State lim} {k : StreamKey} {w : Wait} :
    (k, w) ∈ s.waiting ↔ ∃ x ∈ s.slots, x.key = k ∧ x.waits s.session = some w := by
  unfold waiting
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨w', h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2; exact ⟨x, hx, rfl, h1⟩
  · rintro ⟨x, hx, rfl, h⟩
    exact ⟨x, hx, by rw [h]; rfl⟩

namespace Step

variable {w : Step lim} {k : StreamKey}

/-- The sound of a stream is not held back, and no flush can go out that would change that. -/
def Loose (k : StreamKey) (w : Step lim) : Prop :=
  ∀ s ∈ w.state.slots, s.key = k → ∀ ch, s.phase = .live ch →
    ch.hold = false ∧ (ch.busy = true ∨ ch.flush = false)

/-- A slot is replaced by one that is loose. -/
theorem Loose.put {l : List Slot} {y : Slot}
    (h : ∀ s ∈ l, s.key = k → ∀ ch, s.phase = .live ch →
      ch.hold = false ∧ (ch.busy = true ∨ ch.flush = false))
    (hy : y.key = k → ∀ ch, y.phase = .live ch →
      ch.hold = false ∧ (ch.busy = true ∨ ch.flush = false)) :
    ∀ s ∈ put l y, s.key = k → ∀ ch, s.phase = .live ch →
      ch.hold = false ∧ (ch.busy = true ∨ ch.flush = false) := by
  intro s hs hk
  rcases mem_put hs with rfl | ⟨hs, _⟩
  · exact hy hk
  · exact h s hs hk

/-- A request goes out. -/
theorem Loose.ask (g : w.Sound) (j : StreamKey) (r : Request) {l : List Slot}
    (h : ∀ s ∈ l, s.key = k → ∀ ch, s.phase = .live ch →
      ch.hold = false ∧ (ch.busy = true ∨ ch.flush = false)) : Loose k (w.ask j r l) := by
  unfold Loose
  rcases w.ask_cases j r l g.owed.ended with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e]
  · nofun
  · exact h

/-- The orders of the session, but for a flush. -/
theorem Loose.passes (as : List Action) (h : Loose k w) (hf : ∀ a ∈ as, ∀ j, a ≠ .flush j) :
    Loose k (as.foldl pass w) := by
  induction as generalizing w with
  | nil => exact h
  | cons a as ih =>
    refine ih ?_ fun b hb => hf b (List.mem_cons_of_mem _ hb)
    unfold pass
    split
    · rename_i s hs
      split
      · exact h
      · obtain ⟨hm, _⟩ := find_some hs
        refine Loose.put h fun hk ch hp => ?_
        have ha := hf a List.mem_cons_self
        cases a with
        | flush j => exact absurd rfl (ha j)
        | drain j =>
          rw [(wish_same s _).1] at hk
          refine h s hm hk ch ?_
          simp only [Slot.wish] at hp
          split at hp <;> exact hp
        | _ => exact h s hm hk ch hp
    · exact h

/-- What a take tells the device is no flush. -/
theorem take_no_flush (s : Audio.Session lim) (j : StreamKey) (c : Nat) :
    ∀ a ∈ (s.event (.take j c)).actions, ∀ i, a ≠ .flush i := by
  rcases s.event_cases (.take j c) with ⟨r, h, _⟩ | ⟨_, _, _, h⟩ | ⟨e, he, hk, _, _⟩
  · cases h
  · rw [h]; nofun
  · cases hk
    rw [(take_entry s he c).2.1]
    unfold Audio.Session.drained
    split
    · intro a ha i; rw [List.mem_singleton.mp ha]; nofun
    · nofun

/-- The sound of a stream. -/
theorem Loose.pump (fuel : Nat) (j : StreamKey) (h : Loose k w) :
    Loose k (Step.pump fuel w j) := by
  induction fuel generalizing w with
  | zero => exact h
  | succ fuel ih =>
    rcases pump_succ fuel w j with ⟨e, _⟩ | ⟨s, ch, p, b, h1, h2, h3, _, _, _, _, e⟩ <;> rw [e]
    · exact h
    · refine ih (Loose.passes _ ?_ (take_no_flush _ _ _))
      exact Loose.put h fun _ c hc => by cases hc; exact ⟨rfl, .inr h3⟩

/-- Serving any stream. -/
theorem Loose.serve (g : w.Sound) (j : StreamKey) (h : Loose k w) : Loose k (w.serve j) := by
  by_cases hj : j = k
  · subst hj
    have gone (s : Slot) (ev : Audio.Event) (hk : ev.key? = some s.key) : Loose j (w.gone s ev) := by
      intro x hx
      rw [gone_eq _ _ hk] at hx
      refine h x ?_
      split at hx <;> exact (mem_drop hx).1
    have delete {v : Step lim} (g : v.Sound) (h : Loose j v) (s : Slot) (ch : Channel) :
        Loose j (v.delete s ch) := by
      refine Loose.ask g _ _ ?_
      split
      · exact fun x hx => h x (mem_drop hx).1
      · exact Loose.put h fun _ _ hc => by cases hc
    unfold Step.serve
    split
    · exact h
    · rename_i s hf
      obtain ⟨hs, rfl⟩ := find_some hf
      split
      · split
        · exact gone s _ rfl
        · split
          · unfold create
            dsimp only
            split
            · exact Loose.put h fun _ _ hc => by cases hc
            · exact gone s _ rfl
          · exact h
      · rename_i ch hp
        split
        · exact delete g h s ch
        · rename_i hn
          obtain ⟨g1, _, q1⟩ := control_good g hs hp hn
          have h1 : Loose s.key (w.control s ch) := by
            obtain ⟨a, b⟩ := h s hs rfl ch hp
            unfold control
            dsimp only
            repeat' split
            · exact h
            · rename_i c d; rcases b with b | b
              · exact absurd b c
              · rw [b] at d; cases d
            · exact Loose.ask g _ _ (Loose.put h fun _ _ hc => by cases hc; exact ⟨a, .inl rfl⟩)
            · exact Loose.ask g _ _ (Loose.put h fun _ _ hc => by cases hc; exact ⟨a, .inl rfl⟩)
            · exact h
          have room : ∀ e ∈ (w.control s ch).state.session.entries, e.key = s.key →
              e.stream.contents.length ≤ lim.audioQueue := fun e _ _ => by
            have h1 : e.stream.contents.length = e.stream.queue.queued :=
              e.stream.queue.length_contents
            rw [h1]
            exact Nat.le_trans e.stream.queue.queued_le_cap e.stream.queue.cap_le
          obtain ⟨g2, _⟩ := pump_good lim.audioQueue s.key g1 q1 room
          have h2 := h1.pump lim.audioQueue s.key
          unfold finish
          split
          · exact h2
          · rename_i y hy
            obtain ⟨hy, hk⟩ := find_some hy
            split
            · rename_i c hc
              split
              · split
                · exact Loose.ask g2 _ _ (Loose.put h2 fun _ _ hd => by
                    cases hd; exact ⟨(h2 y hy hk c hc).1, .inl rfl⟩)
                · exact delete g2 h2 y c
              · exact h2
            · exact h2
      · exact h
  · obtain ⟨_, a, _⟩ := serve_good g j
    rcases a with a | ⟨_, a, _⟩
    · unfold Loose; rw [a]; nofun
    · exact fun s hs hk => h s (a s hs (hk ▸ Ne.symm hj)) hk

/-- Serving the table. -/
theorem Loose.settle (g : w.Sound) (h : Loose k w) : Loose k w.settle := by
  unfold Step.settle
  generalize w.state.slots.map Slot.key = l
  induction l generalizing w with
  | nil => exact h
  | cons j l ih => exact ih (serve_good g j).1 (h.serve g j)

end Step

/-- After its release no sound of the stream is held back. -/
theorem State.release_step {s : State lim} (g : Sound s) (rest : ∀ x ∈ s.slots, ¬ s.Due x)
    (k : StreamKey) : (k, .more) ∉ (s.step (.release k)).state.waiting := by
  have h : Step.Loose k (s.takeIn (.release k)) := by
    simp only [takeIn]
    split
    · rename_i h
      exact fun x hx hk => absurd hk (find_none h x hx)
    · rename_i x h
      obtain ⟨hx, rfl⟩ := find_some h
      split
      · rename_i ch hp
        intro y hy hk c hc
        rcases mem_put hy with rfl | ⟨_, hn⟩
        · cases hc
          refine ⟨rfl, ?_⟩
          have hd := rest x hx
          unfold Due at hd
          rw [hp] at hd
          simp only [not_or, not_and] at hd
          cases hb : ch.busy with
          | true => exact .inl rfl
          | false => exact .inr (by simpa using (hd.2.1 hb).1)
        · exact absurd hk hn
      · rename_i hn
        intro y hy hk c hc
        rw [eq_of_key g.owed.keys hy hx hk] at hc
        exact absurd hc (hn c)
  replace h := h.settle (sound_takeIn g _)
  intro hm
  obtain ⟨x, hx, hk, hw⟩ := mem_waiting.mp hm
  obtain ⟨ch, hp, _, _, _, _, _, _, _, hh, _⟩ := Slot.waits_iff.mp hw
  rw [(h x hx hk ch hp).1] at hh; cases hh

end Waits

/-! ## Inputs that make nothing due -/

namespace State

variable {lim : Limits} {s : State lim}

/-- An input that leaves nothing due sends nothing: it is only taken in. -/
theorem step_rest {i : Input} (h : (s.takeIn i).Rests) : s.step i = s.takeIn i ∧
    (s.step i).packets = #[] := by
  have e : s.step i = s.takeIn i := Step.settle_rest h
  refine ⟨e, ?_⟩
  rw [e]
  cases i with
  | request r => exact (Step.Quiet.fold Step.quiet_order _ _).2.1
  | receive b =>
    simp only [takeIn]
    split
    · rfl
    · exact (Step.Quiet.fold Step.quiet_hear _ _).2.1
  | disconnect => exact (Step.Quiet.fold Step.quiet_hear _ _).2.1
  | lose r => exact (Step.quiet_lose _ _).2.1
  | expire k r =>
    simp only [takeIn]
    repeat' split
    all_goals first
      | rfl | exact (Step.quiet_gone _ _ _).2.1 | exact (Step.quiet_forsake _ _ _).2.1
  | reconnect c =>
    simp only [takeIn]
    repeat' split
    all_goals first | rfl | exact (Step.quiet_lose _ _).2.1
  | silent ev =>
    simp only [takeIn]
    repeat' split
    all_goals rfl
  | measure k =>
    simp only [takeIn]
    repeat' split
    all_goals rfl
  | release k =>
    simp only [takeIn]
    repeat' split
    all_goals rfl

/-- The table is the same and the session has no new sound for it: nothing becomes due. -/
theorem Due.mono {t : State lim} {x : Slot}
    (h1 : t.client.phase.isReady = true → s.client.phase.isReady = true)
    (h2 : ∀ ch, x.phase = .live ch → ch.flush = false → x.forsaken = false →
      Sendable t.session x.key ch → Sendable s.session x.key ch)
    (h : t.Due x) : s.Due x := by
  unfold State.Due at h ⊢
  split <;> rename_i hp <;> rw [hp] at h
  · exact h.imp_right h1
  · exact h
  · exact h
  · exact h.imp_right (.imp_right fun ⟨a, b, c⟩ => ⟨a, b, h2 _ hp a b c⟩)

/-- A request of the app after which the session has nothing to tell the device sends nothing,
when no sound was held back that the request could set free. -/
theorem request_rest (rest : ∀ x ∈ s.slots, ¬ s.Due x) {r : Audio.Request}
    (free : ∀ x ∈ s.slots, x.waits s.session ≠ some .more)
    (h : (s.session.handle r).actions = []) : (s.takeIn (.request r)).Rests := by
  simp only [takeIn]
  rw [h]
  intro x hx hd
  refine rest x hx (Due.mono ?_ ?_ hd)
  · exact id
  rintro ch hp hfl hfo ⟨e, he, hk, h1, h2, _⟩
  have hw : x.key ∈ s.session.waiting := Classical.byContradiction fun hn => by
    have := (s.session.told_step (.request r) x.key).2 (Audio.Session.mem_waiting.mpr ⟨e, he, hk, h1⟩) hn
    rw [show (s.session.step (.request r)).actions = [] from h] at this
    cases this
  obtain ⟨e', he', hk', h1'⟩ := Audio.Session.mem_waiting.mp hw
  rcases s.session.step_entry (.request r) e he with ⟨y, hy, _, hyk, f⟩ | ⟨_, _, _, _, hn, _⟩
  · have := follows_spec f
    rw [Audio.Session.eq_of_key s.session.wf.keys hy he' (hyk.trans (hk.trans hk'.symm))] at this
    have h2' : e'.stream.deviceSpec.frameBytes ≤ Step.budget lim ch := by rw [← this]; exact h2
    refine HasSound.sendable ⟨e', he', hk', h1', h2'⟩ ?_
    cases hfr : freed s.session x.key ch with
    | true => rfl
    | false =>
      refine absurd ?_ (free x hx)
      unfold freed at hfr
      unfold Slot.waits
      rw [← hk', Audio.Session.findKey_of_mem he'] at hfr ⊢
      rw [hp]
      dsimp only at hfr ⊢
      have : ¬ Step.budget lim ch < e'.stream.deviceSpec.frameBytes := by omega
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfr
      simp [hfl, hfo, h1', this, hfr.1, hfr.2]
  · exact absurd (Audio.Session.WellFormed.keys_lt s.session.wf e' he')
      (by rw [hk', ← hk, hn]; exact Nat.lt_irrefl _)

/-- What the silent device reports or fetches sends nothing to the server. -/
theorem silent_rest (rest : ∀ x ∈ s.slots, ¬ s.Due x) (g : Sound s) (ev : Audio.Event) :
    (s.takeIn (.silent ev)).Rests := by
  simp only [takeIn]
  split
  · exact rest
  · rename_i j hj
    split
    · exact rest
    · rename_i hh
      intro x hx hd
      refine rest x hx (Due.mono ?_ ?_ hd)
      · exact id
      rintro ch - - hf ⟨e, he, hk, h⟩
      have hn : x.key ≠ j := fun h => hh ((held_iff g.owed.keys).mpr ⟨x, hx, h, hf⟩)
      exact ⟨e, event_others _ hj he (hk ▸ hn), hk, h⟩

/-- A message that answers nothing and grants nothing to an open stream sends nothing. -/
theorem notice_rest (rest : ∀ x ∈ s.slots, ¬ s.Due x) (ho : s.over = false) {b : ByteArray}
    (hr : (s.client.receive b).state.phase.isReady = true → s.client.phase.isReady = true)
    (h : (s.client.receive b).events = #[] ∨ ∃ m, (s.client.receive b).events = #[.notice m] ∧
      (s.takeIn (.receive b)).state = { s with client := (s.client.receive b).state }) :
    (s.takeIn (.receive b)).Rests := by
  have e : (s.takeIn (.receive b)).state = { s with client := (s.client.receive b).state } := by
    rcases h with h | ⟨_, _, h⟩
    · simp only [takeIn, ho, h, Bool.false_eq_true, ↓reduceIte]; rfl
    · exact h
  unfold Step.Rests
  rw [e]
  refine fun x hx hd => rest x hx (Due.mono ?_ ?_ hd)
  · exact hr
  · exact fun _ _ _ _ h => h

/-- Without a stream on the server only a request of the app can send something. -/
theorem no_streams (h : s.slots = []) {i : Input} (hi : i.request? = none) :
    (s.takeIn i).state.slots = [] := by
  have hears (evs : List (Client.Event StreamKey)) (w : Step lim) (hw : w.state.slots = []) :
      (evs.foldl Step.hear w).state.slots = [] := by
    have lose (r : String) (w : Step lim) (hw : w.state.slots = []) : (w.lose r).state.slots = [] :=
      w.slots_lose r fun _ => hw
    induction evs generalizing w with
    | nil => exact hw
    | cons ev evs ih =>
      refine ih _ ?_
      have f (k : StreamKey) : find w.state.slots k = none := by rw [hw]; rfl
      have o (c : UInt32) : onChannel w.state.slots c = none := by rw [hw]; rfl
      unfold Step.hear
      split
      · exact hw
      · cases ev with
        | authenticated v => exact hw
        | ready i => exact hw
        | reply e b =>
          cases b with
          | created c => simp only [Step.created, f, o]; exact lose _ w hw
          | _ => simp only [Step.done, f]; exact hw
        | error e c => simp only [Step.refused, f]; exact hw
        | notice m =>
          cases m with
          | underflow c => cases c <;> simp only [Step.notice, o] <;> exact hw
          | _ => simp only [Step.notice, o] <;> exact hw
        | failed r =>
          dsimp only
          split
          · exact hw
          · exact lose _ w hw
  cases i with
  | request r => cases hi
  | receive b =>
    simp only [takeIn]
    split
    · exact h
    · exact hears _ _ h
  | disconnect => exact hears _ _ h
  | lose r => exact Step.slots_lose _ r fun _ => h
  | expire k r => simp only [takeIn, h]; exact h
  | reconnect c =>
    simp only [takeIn]
    split
    · split
      · exact h
      · exact Step.slots_lose _ _ fun _ => h
    · exact h
  | silent ev =>
    simp only [takeIn]
    repeat' split
    all_goals exact h
  | measure k => simp only [takeIn, h]; exact h
  | release k => simp only [takeIn, h]; exact h

end State

end LeanGtk.Pulse.Playback

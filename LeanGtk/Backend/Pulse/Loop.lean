import LeanGtk.Backend.Audio.Null
import LeanGtk.Backend.Pulse.Address
import LeanGtk.Backend.Pulse.Stream

/-!
# The session loop: what to do and until when to wait (Plan.md §4.15 M-10, M-7, §3.4, §5.10)

One pure machine over time around the playback machine (`Pulse.Playback.State`) and the silent
device (`Audio.Null.Device`), following `docs/sound-plan.md`, sections 4.4, 4.6 and 7. The driver
owns the socket, the clock and the files, and decides nothing: it gives each `Event` with a
reading of its clock to `State.step`, carries out the `Op`s of the `Turn` in order, and waits as
`State.plan` says: for the socket to be readable or writable, and at most `Plan.wait`
nanoseconds. When the time is up it gives `Event.tick`. (A driver that waits in coarser units
rounds up, or it would wake too early and only wait again.)

**Time.** The machine keeps its own time (`State.now`). It moves on by the difference of two
readings and stands still when a reading is not later than the one before. So a clock that jumps
back costs only the time it jumped, and every deadline still comes.

**A turn** (`State.step`): the clock moves on and the silent device plays the time that passed;
the event is handled; what it asks for is done (`Turn.mend`); then the deadlines that have passed
are dealt with (`Turn.expire`), and what that asks for is done. The event comes before the
deadlines, so an answer that arrives together with its deadline counts.

**The connection** (`Link`).

* `idle`: nobody has started a stream. No socket is opened before a stream needs the server.
* `connecting`: the driver was told to connect. `open`: it has; the client shakes hands or plays.
* `resting`, `cookies`: access was denied although no cookie was found (`Failure.reconnect`).
  After `retryWait` the cookie files are read again and a second connection is tried, once.
* `gone`: there is no connection and there will be none.

**The loss of the server is final.** The plan says that the session switches to the null device;
the session (`Session.lost`) and the playback machine (`State.over`) are built that way. So the
loop never connects again after a loss: every stream, also one started later, plays on the silent
device with the reason in its status. An app that wants the server back opens a new session.

**Falling back.** The silent device plays the streams the server does not: those that failed and,
after a loss, all. Its answers go back to the session at once (`Turn.feed`): two rounds are
enough, as for `Null.Rig`. No server at all is a loss at the start of the first stream.

**Writing.** `State.out` holds the bytes not yet written, behind `State.done` that are, at most as many
(`State.half`). The driver
offers them from there (`State.offer`) and reports how many the socket took. The queue is bounded
by `maxUnsent`. The server only gets sound it has asked for, so a queue that grows beyond it, or
of which nothing is taken for `writeLimit`, means that the server has stopped reading: then it is
lost.

**Deadlines.** Each kind has a constant below with its reason. Every request the client has
outstanding has its own (`Watch`). When one passes, the stream is given up (`Input.expire`); when
one of the connection passes, the server is (`Input.lose`). Queued sound that waits has one too
(`Alarm`): sound that is held back until there is more is released after its own length and
`holdMargin`, and a stream without its first credit is given up after `creditLimit` and its latency
target. With no frame queued there is none, and a stream on the silent device that the app does not
feed needs no tick once its gap is counted.

**Shutdown.** Every stream is stopped: with a drain, or at once if it is paused, because a held
stream never drains. When no stream is left on the server, or after `shutdownLimit`, the socket is
closed and the machine has ended. Requests are refused from the moment of the shutdown on.

**The proofs** follow the definitions. `Kept` carries a property over the parts of a turn.
`State.Calm` says that nothing is left to be done, `State.Ahead` that every deadline is in the
future, `Account` and `Booked` account for the bytes, `Budget` counts connections, losses and
ends, and `Fits` says that the silent device has exactly the open streams that the server has not.
`Kempt` is all of this after any events; `LeanGtk/Proofs/Stability/PulseLoop.lean` reads the
guarantees from it.
-/

namespace LeanGtk.Pulse.Loop
open Audio (StreamId StreamKey)
open Playback (Input)
open Wire (Request PlaybackPosition)

/-! ## Constants -/

/-- The longest wait for the connection and the handshake together, and for reading the cookies:
5 s. A local server answers within milliseconds; one that is being started takes a few seconds. -/
@[noinline] def connectLimit : Nat := 5000000000

/-- The wait before the second connection after access was denied: 200 ms. The refusal is a race
inside the server (`docs/sound-protocol.md`, section 9), which is over long before. -/
@[noinline] def retryWait : Nat := 200000000

/-- The longest wait for the answer to any request but a drain: 5 s. PulseAudio takes one to two
seconds before a new stream on its null sink moves; a request is answered much faster. -/
@[noinline] def answerLimit : Nat := 5000000000

/-- The longest wait for the answer to a drain: 10 s, on top of the latency target of the stream.
The server answers when it has played what it holds. -/
@[noinline] def drainLimit : Nat := 10000000000

/-- The longest time for which the server may take none of the bytes that wait for it: 5 s. -/
@[noinline] def writeLimit : Nat := 5000000000

/-- The longest time from the request to shut down to the end: 3 s. It lets a short sound finish
that was written just before, also on a server that starts to play up to two seconds late, and an
app never hangs longer when it quits. -/
@[noinline] def shutdownLimit : Nat := 3000000000

/-- Sound that is held back to begin with a cushion waits for its own length and this much more:
10 ms, for an app that does not write quite in time. An app that writes at least as fast as the
sound plays has always written again before that, and fills the cushion. A sound shorter than the
cushion is heard later by its own length and 10 ms. -/
@[noinline] def holdMargin : Nat := 10000000

/-- The longest time for which sound may wait for the first credit while the server has nothing of
the stream: 5 s, on top of the latency target of the stream. Servers grant it with the creation
and at once after a flush. -/
@[noinline] def creditLimit : Nat := 5000000000

/-- The most bytes to read at once: 64 KiB. -/
def readLimit : Nat := 65536

/-- The most bytes that may wait to be written: twice all the sound the streams can have queued
(a frame has at most four bytes), and 64 KiB for requests. -/
def maxUnsent (lim : Limits) : Nat := 2 * (4 * lim.audioQueue * lim.audioStreams) + 65536

/-! ## The machine -/

/-- What the driver reads once when it opens the session. -/
structure Config where
  /-- The names and the prebuffer. -/
  playback : Playback.Config
  /-- The server (`Address.server`), or why there is none. -/
  server : Result Address.Server
  /-- Where a cookie may be (`Address.cookiePaths`). -/
  cookiePaths : List String

/-- The connection to the server. A number is the time of its deadline. -/
inductive Link where
  /-- Nobody has asked for sound yet. -/
  | idle
  /-- Access was denied; when to try once more. -/
  | resting (due : Nat)
  /-- The driver reads the cookie files again. -/
  | cookies (due : Nat)
  /-- The driver connects. -/
  | connecting (due : Nat)
  /-- The socket is open. The deadline is for the handshake and means nothing after it. -/
  | open (due : Nat)
  /-- No connection, now or later. -/
  | gone
  deriving DecidableEq, Repr

/-- The driver has a socket, or is getting one. -/
def Link.active : Link → Bool
  | .connecting _ | .open _ => true
  | _ => false

/-- The socket is open. -/
def Link.isOpen : Link → Bool
  | .open _ => true
  | _ => false

/-- Whether the session goes on. -/
inductive Course where
  /-- It does. -/
  | running
  /-- It was asked to shut down; when it ends at the latest. -/
  | closing (due : Nat)
  /-- It has ended. -/
  | ended
  deriving DecidableEq, Repr

/-- A request the server has not answered, and how long to wait. -/
structure Watch where
  /-- The request. -/
  entry : Client.Entry StreamKey
  /-- When to give its stream up; `none` once that has happened. -/
  due : Option Nat
  deriving DecidableEq, Repr

/-- The fixed part of the time that queued sound may wait. -/
def _root_.LeanGtk.Pulse.Playback.Wait.limit : Playback.Wait → Nat
  | .more => holdMargin
  | .credit => creditLimit

/-- Queued sound that waits on an open stream, and how long to let it. -/
structure Alarm where
  /-- The stream, and what it waits for. -/
  what : StreamKey × Playback.Wait
  /-- When to stop waiting. -/
  due : Nat
  /-- When it began to wait. -/
  since : Nat
  deriving DecidableEq, Repr

/-- The session loop (see the module doc). -/
structure State (lim : Limits) where
  /-- The server and the names. -/
  config : Config
  /-- The last reading of the driver's clock. -/
  last : Nat
  /-- The time that has passed since the start, in nanoseconds. -/
  now : Nat := 0
  /-- The streams and the client. -/
  play : Playback.State lim
  /-- The device for the streams the server does not play. -/
  device : Audio.Null.Device := {}
  /-- The connection. -/
  link : Link := .idle
  /-- The one repetition of the connection has been used. -/
  again : Bool := false
  /-- Bytes for the server. The first `done` of them have been written. -/
  out : ByteArray := .empty
  /-- How many bytes of `out` have been written. -/
  done : Nat := 0
  /-- They are at most half of it, so `out` has at most twice the bytes that wait. -/
  half : 2 * done ≤ out.size := by exact Nat.zero_le _
  /-- When to give the server up if it takes nothing until then. Only while bytes wait. -/
  stall : Nat := 0
  /-- The requests that wait for an answer. -/
  watch : List Watch := []
  /-- The queued sound that waits. -/
  alarms : List Alarm := []
  /-- Whether the session goes on. -/
  course : Course := .running

/-- What the driver reports. -/
inductive Event where
  /-- Only the time. -/
  | tick
  /-- The app asks. -/
  | request (r : Audio.Request)
  /-- The app wants to know where the server's playback of a stream is. The answer, if there is
  one, is an `Op.position`. -/
  | measure (id : StreamId)
  /-- Connected, after `Op.connect`. -/
  | opened
  /-- Not connected, after `Op.connect`. -/
  | refused (reason : String)
  /-- What was read of each cookie file, after `Op.readCookies`; `none` if it could not be. -/
  | cookies (reads : List (Option ByteArray))
  /-- Bytes of the server. -/
  | received (bytes : ByteArray)
  /-- The socket took this many of the bytes offered. -/
  | wrote (n : Nat)
  /-- The server closed the connection (`none`), or the socket failed. -/
  | closed (error : Option String)
  /-- The app ends. -/
  | shutdown

/-- The answer to one request of the app. -/
inductive Answer where
  /-- Taken in; the request has no other answer. -/
  | done
  /-- For `start`, `query` and `stop`. -/
  | status (s : Audio.Status)
  /-- The session was shut down. -/
  | refused (e : Error)
  deriving DecidableEq, Repr

/-- The answer to a request that the session has taken in, with the status it gave. -/
def Answer.ofSession : Option Audio.Status → Answer
  | some s => .status s
  | none => .done

/-- What the driver has to do. -/
inductive Op where
  /-- Connect to this server; `Event.opened` or `Event.refused` follows. -/
  | connect (server : Address.Server)
  /-- Read at most `limit` bytes of each file; `Event.cookies` follows. -/
  | readCookies (paths : List String) (limit : Nat)
  /-- Close the socket, or give up connecting. Bytes not yet written are dropped. -/
  | close
  /-- Give the app the answer to its request about this stream. -/
  | answer (id : StreamId) (a : Answer)
  /-- Tell the app where playback of this stream is. -/
  | position (id : StreamId) (p : PlaybackPosition)
  /-- The server is lost, or there is none: from now on the silent device plays. Once. -/
  | lost (reason : String)
  /-- An error for the log. -/
  | log (e : Error)
  /-- The session has ended: the worker may stop. Once. -/
  | ended

/-- What to wait for. -/
structure Plan where
  /-- Until the socket is readable. -/
  read : Bool := false
  /-- Until the socket is writable. -/
  write : Bool := false
  /-- At most this many nanoseconds; `none` is without end. -/
  wait : Option Nat := none
  deriving DecidableEq, Repr

/-- The error for a request after the shutdown. -/
def shutDown : Error := .invalidArgument "the sound session was shut down"

/-- The reason when the handshake or the connection takes too long. -/
def unanswered : String := "the sound server did not answer in time"

/-- The reason when the server takes no more bytes. -/
def stuck : String := "the sound server stopped reading"

/-- The reason for a stream the server takes no sound for. -/
def starved : String := "the sound server takes no sound for the stream"

/-- The reason for a stream whose request was not answered in time. -/
def late : Request.Command → String
  | .create => "the sound server did not open the stream in time"
  | .drain => "the sound server did not finish the stream in time"
  | _ => "the sound server did not answer a request about the stream in time"

namespace State

variable {lim : Limits}

/-! ### Reading -/

/-- How many bytes wait to be written. -/
def unsentSize (s : State lim) : Nat := s.out.size - s.done

/-- The bytes that wait to be written. For the statements; the driver uses `offer`. -/
def unsent (s : State lim) : List UInt8 := s.out.data.toList.drop s.done

/-- What to give to the socket when it is writable: these bytes, from this offset on. -/
def offer (s : State lim) : ByteArray × Nat := (s.out, s.done)

/-- The requests that wait for an answer. After a loss nobody waits. -/
def awaited (s : State lim) : List (Client.Entry StreamKey) :=
  if s.play.over then [] else s.play.client.phase.pending

/-- How long the server may take for a request. -/
def allowance (s : State lim) (e : Client.Entry StreamKey) : Nat :=
  if e.command = .drain then
    drainLimit + match Playback.find s.play.slots e.key with
      | some x => Audio.durationOfFrames x.spec.rate x.latency
      | none => 0
  else answerLimit

/-- How long queued sound may wait: for more sound as long as it plays itself and `holdMargin`; for
the first credit as long as the latency target of the stream and `creditLimit`. -/
def patience (s : State lim) (x : StreamKey × Playback.Wait) : Nat :=
  x.2.limit + match s.play.session.findKey x.1 with
    | some e => Audio.durationOfFrames e.stream.spec.rate
        (if x.2 = .more then e.stream.queue.queued else e.stream.latency)
    | none => 0

/-- The deadline of the connection, if it has one now. -/
def linkDue (s : State lim) : Option Nat :=
  match s.link with
  | .resting due | .cookies due | .connecting due => some due
  | .open due => if s.play.client.phase.isReady then none else some due
  | .idle | .gone => none

/-- The deadline for the next bytes to be written, if some wait. -/
def writeDue (s : State lim) : Option Nat :=
  if s.link.isOpen ∧ s.unsentSize ≠ 0 then some s.stall else none

/-- The deadline of the shutdown. -/
def endDue (s : State lim) : Option Nat :=
  match s.course with
  | .closing due => some due
  | _ => none

/-- When the silent device needs its next tick. -/
def tickDue (s : State lim) : Option Nat :=
  (s.device.nextTick (Audio.Null.wants s.play.session)).map fun d => s.now + max 1 d

/-- Every deadline there is. -/
def deadlines (s : State lim) : List Nat :=
  [s.linkDue, s.writeDue, s.endDue, s.tickDue].filterMap id ++ s.watch.filterMap (·.due) ++
    s.alarms.map (·.due)

/-- What to wait for now. -/
def plan (s : State lim) : Plan :=
  match s.course with
  | .ended => {}
  | _ =>
    { read := s.link.isOpen
      write := s.link.isOpen && s.unsentSize != 0
      wait := s.deadlines.min?.map (· - s.now) }

/-! ### Small steps -/

/-- The clock shows `t`. -/
def clock (s : State lim) (t : Nat) : State lim :=
  { s with now := s.now + (t - s.last), last := t }

/-- The socket took `n` bytes. Those already written are dropped when they are more than half of the
buffer, so each byte is moved once on average. -/
def wrote (s : State lim) (n : Nat) : State lim :=
  if s.link.isOpen = false ∨ n = 0 ∨ s.unsentSize = 0 then s
  else if s.unsentSize ≤ n then { s with out := .empty, done := 0, half := Nat.zero_le _ }
  else if h : 2 * (s.done + n) ≤ s.out.size then
    { s with done := s.done + n, half := h, stall := s.now + writeLimit }
  else
    { s with
      out := s.out.extract (s.done + n) s.out.size, done := 0, half := Nat.zero_le _
      stall := s.now + writeLimit }

/-- Puts bytes behind those that wait. Those already written are dropped when they are
half of the buffer. -/
def push (s : State lim) (bytes : ByteArray) : State lim :=
  if bytes.size = 0 then s
  else if s.out.size ≤ s.done then
    { s with out := bytes, done := 0, half := Nat.zero_le _, stall := s.now + writeLimit }
  else if s.done ≠ 0 ∧ s.out.size ≤ 2 * s.done then
    { s with out := s.out.extract s.done s.out.size ++ bytes, done := 0, half := Nat.zero_le _ }
  else
    { s with
      out := s.out ++ bytes
      half := by rw [ByteArray.size_append]; exact Nat.le_trans s.half (Nat.le_add_right ..) }

/-- Watches the outstanding requests: the old ones as before, new ones from now on. -/
def rewatch (s : State lim) : State lim :=
  { s with
    watch := s.awaited.map (fun e =>
      match s.watch.find? fun x => x.entry == e with
      | some x => ⟨e, x.due⟩
      | none => ⟨e, some (s.now + s.allowance e)⟩)
    alarms := s.play.waiting.map (fun x =>
      match s.alarms.find? fun a => a.what == x with
      | some a => { a with due := max a.due (a.since + s.patience x) }
      | none => ⟨x, s.now + s.patience x, s.now⟩) }

/-- The driver has no socket any more, and nothing to write. -/
def unlink (s : State lim) (link : Link) : State lim :=
  { s with link, out := .empty, done := 0, half := Nat.zero_le _ }

end State

/-- A turn so far. -/
structure Turn (lim : Limits) where
  /-- The machine. -/
  state : State lim
  /-- What the driver has to do, in order. -/
  ops : List Op := []
  /-- The inputs the playback machine got, in order. -/
  fed : List Input := []
  /-- The status the session answered with, if it did. -/
  answer : Option Audio.Status := none

/-- `Op.close`, if the driver has a socket. -/
def Link.closing (l : Link) : List Op := if l.active then [.close] else []

namespace Turn

variable {lim : Limits}

/-- Gives one input to the playback machine. The silent device does what it is told; its answers
are returned. -/
def take (w : Turn lim) (i : Input) : Turn lim × List Audio.Event :=
  let r := w.state.play.step i
  let s := w.state.push r.send
  ({ state := State.rewatch { s with play := r.state, device := s.device.perform r.silent }
     ops := w.ops ++ r.positions.filterMap (fun (k, p) =>
        (w.state.play.session.findKey k).map fun e => .position e.id p) ++ r.log.map .log
     fed := w.fed ++ [i]
     answer := r.answer <|> w.answer },
   r.silent.filterMap Audio.Null.Device.answer)

/-- Gives the session the answers of the silent device, and collects the answers to what it says
then. -/
def round (w : Turn lim) (evs : List Audio.Event) : Turn lim × List Audio.Event :=
  evs.foldl (fun x ev => ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) (w, [])

/-- Gives one input to the playback machine and lets the silent device answer. Nothing is left
to answer after two rounds. -/
def feed (w : Turn lim) (i : Input) : Turn lim :=
  let x := w.take i
  let y := x.1.round x.2
  (y.1.round y.2).1

/-! ### What the state asks for -/

/-- The first stream needs the server: connect, or lose it at once if there is none. -/
def begin (w : Turn lim) : Turn lim :=
  if w.state.link = .idle ∧ w.state.play.slots ≠ [] then
    match w.state.config.server with
    | .ok server =>
      { w with
        state := { w.state with link := .connecting (w.state.now + connectLimit) }
        ops := w.ops ++ [.connect server] }
    | .error e => w.feed (.lose (toString e))
  else w

/-- The connection failed but the device is not lost: try once more later, or give up. -/
def denied (w : Turn lim) : Turn lim :=
  match w.state.play.client.phase with
  | .failed reason =>
    if w.state.link.isOpen ∧ w.state.play.over = false then
      if w.state.again then w.feed (.lose (Playback.reasonOf reason))
      else { w with
        state := { w.state.unlink (.resting (w.state.now + retryWait)) with again := true }
        ops := w.ops ++ [.close] }
    else w
  | _ => w

/-- Too much waits to be written. -/
def overflow (w : Turn lim) : Turn lim :=
  if maxUnsent lim < w.state.unsentSize then w.feed (.lose stuck) else w

/-- The device is lost: close the socket and say why, once. -/
def part (w : Turn lim) : Turn lim :=
  if w.state.play.over ∧ w.state.link ≠ .gone then
    { w with
      state := w.state.unlink .gone
      ops := w.ops ++ w.state.link.closing ++ [.lost (w.state.play.session.lost.getD "")] }
  else w

/-- A shutdown is over when no stream is left on the server, or at its deadline. -/
def finish (w : Turn lim) : Turn lim :=
  match w.state.course with
  | .closing due =>
    if w.state.play.slots = [] ∨ due ≤ w.state.now then
      { w with
        state := { w.state.unlink .gone with watch := [], alarms := [], course := .ended }
        ops := w.ops ++ w.state.link.closing ++ [.ended] }
    else w
  | _ => w

/-- Does what the state asks for. -/
def mend (w : Turn lim) : Turn lim := w.begin.denied.overflow.part.finish

/-! ### Deadlines -/

/-- The deadlines of the connection. -/
def expireLink (w : Turn lim) : Turn lim :=
  if w.state.linkDue.any (· ≤ w.state.now) then
    match w.state.link with
    | .resting _ =>
      { w with
        state := { w.state with link := .cookies (w.state.now + connectLimit) }
        ops := w.ops ++ [.readCookies w.state.config.cookiePaths Address.cookieReadLimit] }
    | _ => w.feed (.lose unanswered)
  else if w.state.writeDue.any (· ≤ w.state.now) then w.feed (.lose stuck)
  else w

/-- The deadline of a watch has passed. -/
def _root_.LeanGtk.Pulse.Loop.Watch.isLate (now : Nat) (x : Watch) : Bool := x.due.any (· ≤ now)

/-- The deadlines of the requests: each is dealt with once, and the stream is given up. -/
def expireRequests (w : Turn lim) : Turn lim :=
  (w.state.watch.filter (·.isLate w.state.now)).foldl
    (fun w x => w.feed (.expire x.entry.key (late x.entry.command)))
    { w with state := { w.state with
        watch := w.state.watch.map fun x => if x.isLate w.state.now then { x with due := none } else x } }

/-- What to do when queued sound has waited long enough: send what was held back, or give the
stream up. -/
def _root_.LeanGtk.Pulse.Loop.Alarm.input (x : Alarm) : Input :=
  match x.what with
  | (key, .more) => .release key
  | (key, .credit) => .expire key starved

/-- The deadlines of the sound that waits. -/
def expireAlarms (w : Turn lim) : Turn lim :=
  (w.state.alarms.filter (·.due ≤ w.state.now)).foldl (fun w x => w.feed x.input)
    { w with state := { w.state with
        alarms := w.state.alarms.filter fun x => w.state.now < x.due } }

/-- Deals with every deadline that has passed. That of the shutdown is dealt with by `finish`,
and that of the silent device by the time that passes. -/
def expire (w : Turn lim) : Turn lim := w.expireRequests.expireAlarms.expireLink

/-! ### Events -/

/-- `d` nanoseconds pass for the silent device. -/
def elapse (w : Turn lim) (d : Nat) : Turn lim :=
  let wants := Audio.Null.wants w.state.play.session
  (w.state.device.demands lim.audioQueue wants d).foldl (fun w ev => w.feed (.silent ev))
    { w with state := { w.state with device := w.state.device.advance wants d } }

/-- One request of the app. -/
def request (w : Turn lim) (r : Audio.Request) : Turn lim :=
  match w.state.course with
  | .running =>
    let w := w.feed (.request r)
    { w with ops := w.ops ++ [.answer r.id (.ofSession w.answer)] }
  | _ => { w with ops := w.ops ++ [.answer r.id (.refused shutDown)] }

/-- The requests that stop every stream: a held one at once, the others after a drain. -/
def stops (s : Audio.Session lim) : List Audio.Request :=
  (s.entries.filter fun e => !e.stream.isClosed).map fun e => .stop e.id (!e.stream.paused)

/-- The app ends. -/
def shutdown (w : Turn lim) : Turn lim :=
  match w.state.course with
  | .running =>
    (stops w.state.play.session).foldl (fun w r => w.feed (.request r))
      { w with state := { w.state with course := .closing (w.state.now + shutdownLimit) } }
  | _ => w

/-- The second connection, with this cookie. Nothing that was meant for the first may reach it. -/
def reopen (w : Turn lim) (server : Address.Server) (cookie : Request.Cookie) : Turn lim :=
  let w := { w with state := w.state.unlink w.state.link }.feed (.reconnect cookie)
  { w with
    state := { w.state with link := .connecting (w.state.now + connectLimit) }
    ops := w.ops ++ [.connect server] }

/-- What an event says, apart from the time and the bytes written. -/
def handle (w : Turn lim) : Event → Turn lim
  | .tick | .wrote _ => w
  | .request r => w.request r
  | .measure id =>
    match w.state.play.session.find id with
    | some e => if w.state.link.isOpen then w.feed (.measure e.key) else w
    | none => w
  | .opened =>
    match w.state.link with
    | .connecting due =>
      { w with state := { w.state with link := .open due, stall := w.state.now + writeLimit } }
    | .open _ => w
    | _ => { w with ops := w.ops ++ [.close] }
  | .refused reason =>
    if w.state.link.active then w.feed (.lose reason) else w
  | .cookies reads =>
    match w.state.link, w.state.config.server with
    | .cookies _, .ok server => w.reopen server (Address.chooseCookie reads)
    | _, _ => w
  | .received bytes => if w.state.link.isOpen then w.feed (.receive bytes) else w
  | .closed error =>
    if w.state.link.active then
      w.feed (match error with
        | some reason => .lose reason
        | none => .disconnect)
    else w
  | .shutdown => w.shutdown

end Turn

namespace State

variable {lim : Limits}

/-- The session that a driver opens at the clock reading `t`, with what it read of the cookie
files. Nothing is connected yet. Fails for a name the server would not take. -/
def start (lim : Limits) (config : Config) (reads : List (Option ByteArray)) (t : Nat) :
    Result (State lim) :=
  match Playback.State.start lim config.playback (Address.chooseCookie reads) with
  | .ok (play, hello) =>
    if hello.size ≤ maxUnsent lim then .ok { config, last := t, play, out := hello }
    else .error (.invalidArgument "sound session: greeting too long")
  | .error e => .error e

/-- The number of bytes an event says were written. -/
def _root_.LeanGtk.Pulse.Loop.Event.written : Event → Nat
  | .wrote n => n
  | _ => 0

/-- One event at the clock reading `t`. -/
def step (s : State lim) (t : Nat) (e : Event) : Turn lim :=
  let now := (s.clock t).wrote e.written
  match s.course with
  | .ended => Turn.handle { state := now } e
  | _ => ((((Turn.elapse { state := now } (t - s.last)).handle e).mend).expire).mend

end State

/-! ## The record -/

/-- The inputs of the playback machine, one after the other. -/
def runs {lim : Limits} (s : Playback.State lim) (is : List Input) : Playback.State lim :=
  is.foldl (fun s i => (s.step i).state) s

/-- What was said before an input still counts after it, unless it is a new connection. -/
def carry : Input → List UInt8 → List UInt8
  | .reconnect _, _ => []
  | _, x => x

/-- What the playback machine gave to send on its present connection: the greeting and what the
steps sent. A second connection starts anew. For the statements only. -/
def said {lim : Limits} (s : Playback.State lim) (hello : List UInt8) (is : List Input) :
    List UInt8 :=
  (is.foldl (fun (x : Playback.State lim × List UInt8) i =>
    ((x.1.step i).state, carry i x.2 ++ (x.1.step i).send.data.toList)) (s, hello)).2

/-- A machine with the record of its past, for the statements. Nothing that runs keeps one. -/
structure History (lim : Limits) where
  /-- The machine now. -/
  state : State lim
  /-- All that the driver was told to do, in order. -/
  ops : List Op := []
  /-- All inputs the playback machine got, in order. -/
  fed : List Input := []
  /-- The bytes the socket took since it was last opened. -/
  written : List UInt8 := []

namespace History

variable {lim : Limits}

/-- One event at the clock reading `t`. Of the bytes offered, the socket took the first `n` if
the event is `wrote n`. -/
def step (h : History lim) (t : Nat) (e : Event) : History lim where
  state := (h.state.step t e).state
  ops := h.ops ++ (h.state.step t e).ops
  fed := h.fed ++ (h.state.step t e).fed
  written := if (h.state.step t e).state.link.isOpen then
      h.written ++ h.state.unsent.take e.written
    else []

/-- Events with their clock readings, in order. -/
def run (h : History lim) (es : List (Nat × Event)) : History lim :=
  es.foldl (fun h x => h.step x.1 x.2) h

end History

/-! ## Facts about the parts of a turn -/

section Parts

variable {lim : Limits}

/-- Input after input. -/
theorem runs_append (s : Playback.State lim) (a b : List Input) :
    runs s (a ++ b) = runs (runs s a) b := List.foldl_append

/-- One more input. -/
theorem said_snoc (s : Playback.State lim) (hello : List UInt8) (is : List Input) (i : Input) :
    said s hello (is ++ [i]) = carry i (said s hello is) ++ ((runs s is).step i).send.data.toList := by
  have h : ∀ (is : List Input) (s : Playback.State lim) (hello : List UInt8),
      (is.foldl (fun (x : Playback.State lim × List UInt8) i =>
        ((x.1.step i).state, carry i x.2 ++ (x.1.step i).send.data.toList)) (s, hello)).1 = runs s is := by
    intro is
    induction is with
    | nil => exact fun _ _ => rfl
    | cons i is ih => exact fun s hello => ih _ _
  unfold said
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, h]

namespace State

/-- The bytes that wait, counted. -/
theorem length_unsent (s : State lim) : s.unsent.length = s.unsentSize := by
  unfold unsent unsentSize
  rw [List.length_drop]; rfl

/-- Bytes put behind others wait behind them, and nothing else changes but the deadline for
writing. -/
theorem unsent_push (s : State lim) (b : ByteArray) :
    (s.push b).unsent = s.unsent ++ b.data.toList := by
  unfold push unsent
  split
  · rename_i h
    have : b.data.toList = [] := List.eq_nil_of_length_eq_zero h
    rw [this, List.append_nil]
  · split
    · rename_i h
      have : s.out.data.toList.drop s.done = [] := List.drop_of_length_le h
      rw [this]; rfl
    · rename_i h1 h
      have hle : s.done ≤ s.out.data.toList.length := Nat.le_of_lt (Nat.lt_of_not_le h)
      split
      · simp only [List.drop_zero, ByteArray.data_append, ByteArray.data_extract, Array.toList_append,
          Array.toList_extract, List.extract_eq_take_drop]
        congr 1
        exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
      · simp only [ByteArray.data_append, Array.toList_append]
        exact List.drop_append_of_le_length hle

/-- What the socket took is no longer among the bytes that wait. -/
theorem unsent_wrote (s : State lim) (n : Nat) (h : s.link.isOpen = true) :
    (s.wrote n).unsent = s.unsent.drop n := by
  unfold wrote
  split
  · rename_i hc
    rcases hc with hc | rfl | hc
    · rw [h] at hc; cases hc
    · rfl
    · have : s.unsent = [] := List.eq_nil_of_length_eq_zero (s.length_unsent.trans hc)
      rw [this, List.drop_nil]
  · split
    · rename_i hn
      rw [List.drop_of_length_le (by rw [length_unsent]; exact hn)]; rfl
    · unfold unsent
      rw [List.drop_drop]
      split
      · rfl
      · simp only [List.drop_zero, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
        exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)

/-- The buffer holds at most twice the bytes that wait, those included that were written. -/
theorem stored_le (s : State lim) : s.out.size ≤ 2 * s.unsent.length := by
  rw [length_unsent, unsentSize]
  have := s.half
  omega

/-- `push` leaves the sound that waits alone. -/
theorem push_alarms (s : State lim) (b : ByteArray) : (s.push b).alarms = s.alarms := by
  unfold push; repeat' split
  all_goals rfl

/-- What `push` leaves alone. -/
theorem push_same (s : State lim) (b : ByteArray) : (s.push b).config = s.config ∧
    (s.push b).last = s.last ∧ (s.push b).now = s.now ∧ (s.push b).play = s.play ∧
    (s.push b).device = s.device ∧ (s.push b).link = s.link ∧ (s.push b).again = s.again ∧
    (s.push b).watch = s.watch ∧ (s.push b).course = s.course := by
  unfold push; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `wrote` leaves the sound that waits alone. -/
theorem wrote_alarms (s : State lim) (n : Nat) : (s.wrote n).alarms = s.alarms := by
  unfold wrote; repeat' split
  all_goals rfl

/-- What `wrote` leaves alone. -/
theorem wrote_same (s : State lim) (n : Nat) : (s.wrote n).config = s.config ∧
    (s.wrote n).last = s.last ∧ (s.wrote n).now = s.now ∧ (s.wrote n).play = s.play ∧
    (s.wrote n).device = s.device ∧ (s.wrote n).link = s.link ∧ (s.wrote n).again = s.again ∧
    (s.wrote n).watch = s.watch ∧ (s.wrote n).course = s.course := by
  unfold wrote; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end State

/-- Neither an answer, nor about the connection: a position or a line for the log. -/
def Op.isNote : Op → Bool
  | .position _ _ | .log _ => true
  | _ => false

/-- What the playback machine does in a part of a turn: it gets the inputs `is`, its bytes wait
to be written, and the driver only gets notes. -/
structure Fed (w v : Turn lim) (is : List Input) : Prop where
  /-- What stays. -/
  same : v.state.config = w.state.config ∧ v.state.last = w.state.last ∧
    v.state.now = w.state.now ∧ v.state.link = w.state.link ∧ v.state.again = w.state.again ∧
    v.state.course = w.state.course
  /-- The inputs are recorded. -/
  fed : v.fed = w.fed ++ is
  /-- The machine ran. -/
  play : v.state.play = runs w.state.play is
  /-- What it sent waits behind the rest. -/
  sent : ∀ s hello pre, w.state.play = runs s pre → (∀ c, .reconnect c ∉ is) →
    ∀ x, x ++ w.state.unsent = said s hello pre → x ++ v.state.unsent = said s hello (pre ++ is)
  /-- Only notes for the driver. -/
  ops : ∃ l, v.ops = w.ops ++ l ∧ ∀ o ∈ l, o.isNote = true

/-- Nothing. -/
theorem Fed.refl (w : Turn lim) : Fed w w [] :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (List.append_nil _).symm, rfl,
    fun s hello pre _ _ x h => by rw [h, List.append_nil],
    [], (List.append_nil _).symm, nofun⟩

/-- One part after the other. -/
theorem Fed.trans {u v w : Turn lim} {a b : List Input} (h : Fed u v a) (g : Fed v w b) :
    Fed u w (a ++ b) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hf, hp, hs, l, hl, hn⟩ := h
  obtain ⟨⟨g1, g2, g3, g4, g5, g6⟩, gf, gp, gs, m, gl, gn⟩ := g
  refine ⟨⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩,
    by rw [gf, hf, List.append_assoc], by rw [gp, hp, runs_append], ?_,
    l ++ m, by rw [gl, hl, List.append_assoc], fun o ho => ?_⟩
  · intro s hello pre hr hc x hx
    rw [← List.append_assoc]
    refine gs s hello (pre ++ a) (by rw [hp, hr, runs_append])
      (fun c hm => hc c (List.mem_append_right _ hm)) x ?_
    exact hs s hello pre hr (fun c hm => hc c (List.mem_append_left _ hm)) x hx
  · rcases List.mem_append.mp ho with h | h
    · exact hn o h
    · exact gn o h

namespace Turn

/-- One input. -/
theorem fed_take (w : Turn lim) (i : Input) : Fed w (w.take i).1 [i] := by
  obtain ⟨p1, p2, p3, _, _, p6, p7, _, p9⟩ := w.state.push_same (w.state.play.step i).send
  refine ⟨⟨p1, p2, p3, p6, p7, p9⟩, rfl, rfl, ?_, _, List.append_assoc _ _ _, ?_⟩
  · intro s hello pre hr hc x hx
    rw [said_snoc]
    have e : carry i (said s hello pre) = said s hello pre := by
      cases i with
      | reconnect c => exact absurd (List.mem_singleton.mpr rfl) (hc c)
      | _ => rfl
    rw [e, ← hr, ← hx, List.append_assoc]
    exact congrArg (x ++ ·) (w.state.unsent_push _)
  · intro o ho
    rcases List.mem_append.mp ho with h | h
    · obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl

/-- The answers of the silent device are inputs like others. -/
theorem fed_round (w : Turn lim) (evs : List Audio.Event) :
    Fed w (w.round evs).1 (evs.map .silent) := by
  unfold round
  suffices H : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event),
      Fed x.1 (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
        ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1 (evs.map .silent) from
    H evs (w, [])
  intro evs
  induction evs with
  | nil => exact fun x => .refl _
  | cons ev evs ih =>
    intro x
    exact (x.1.fed_take (.silent ev)).trans (ih ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2))

/-- An input and the answers of the silent device. -/
theorem fed_feed (w : Turn lim) (i : Input) :
    ∃ evs : List Audio.Event, Fed w (w.feed i) (i :: evs.map .silent) := by
  have h := ((w.fed_take i).trans (fed_round _ (w.take i).2)).trans
    (fed_round _ ((w.take i).1.round (w.take i).2).2)
  refine ⟨(w.take i).2 ++ ((w.take i).1.round (w.take i).2).2, ?_⟩
  rw [List.map_append]
  exact h

/-- What follows an input within `feed`. -/
theorem fed_answers (w : Turn lim) (i : Input) :
    ∃ evs : List Audio.Event, Fed (w.take i).1 (w.feed i) (evs.map .silent) := by
  have h := (fed_round (w.take i).1 (w.take i).2).trans
    (fed_round _ ((w.take i).1.round (w.take i).2).2)
  refine ⟨(w.take i).2 ++ ((w.take i).1.round (w.take i).2).2, ?_⟩
  rw [List.map_append]
  exact h

/-- A property that every input keeps holds after an input and the answers to it. -/
theorem feed_keeps {P : Turn lim → Prop} (hP : ∀ w i, P w → P (w.take i).1) {w : Turn lim}
    (h : P w) (i : Input) : P (w.feed i) := by
  have hr : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event), P x.1 →
      P (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
        ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1 := by
    intro evs
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun x h => ih _ (hP _ _ h)
  exact hr _ (_, []) (hr _ (_, []) (hP w i h))

/-- The same when the input itself was looked at apart. -/
theorem feed_after {P : Turn lim → Prop} (hP : ∀ w i, P w → P (w.take i).1) {w : Turn lim}
    {i : Input} (h : P (w.take i).1) : P (w.feed i) := by
  have hr : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event), P x.1 →
      P (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
        ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1 := by
    intro evs
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun x h => ih _ (hP _ _ h)
  exact hr _ (_, []) (hr _ (_, []) h)

/-- Several inputs, each with its answers. -/
theorem feeds_keep {P : Turn lim → Prop} (hP : ∀ w i, P w → P (w.take i).1) {α : Type}
    (f : α → Input) (l : List α) {w : Turn lim} (h : P w) :
    P (l.foldl (fun w a => w.feed (f a)) w) := by
  induction l generalizing w with
  | nil => exact h
  | cons a l ih => exact ih (feed_keeps hP h _)

end Turn

/-! ## The playback machine inside -/

/-- The playback machine is one that was opened and then got some inputs, so nothing is due and
its table fits its requests. -/
def Fit (s : Playback.State lim) : Prop :=
  Playback.State.Sound s ∧ ∀ x ∈ s.slots, ¬ s.Due x

/-- Every input keeps it so. -/
theorem Fit.step {s : Playback.State lim} (h : Fit s) (i : Input) : Fit (s.step i).state :=
  Playback.State.sound_step h.1 i

/-- So do many. -/
theorem Fit.runs {s : Playback.State lim} (h : Fit s) (is : List Input) : Fit (runs s is) := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ih (h.step i)

/-- A lost device stays lost and has no streams. -/
theorem over_runs {s : Playback.State lim} (h : Fit s) (ho : s.over = true) (is : List Input) :
    (runs s is).over = true ∧ (runs s is).slots = [] := by
  induction is generalizing s with
  | nil => exact ⟨ho, h.1.owed.ended ho⟩
  | cons i is ih => exact ih (h.step i) (s.step_over i ho (h.1.owed.ended ho)).2.2.1

/-- After `lose` the device is lost. -/
theorem over_lose (s : Playback.State lim) (r : String) (h : Fit s) :
    (s.step (.lose r)).state.over = true := by
  cases ho : s.over with
  | true => exact (s.step_over _ ho (h.1.owed.ended ho)).2.2.1
  | false =>
    have e : s.takeIn (.lose r) = Playback.Step.lose { state := s } r := rfl
    unfold Playback.State.step
    rw [e, Playback.Step.settle_nil _ (Playback.Step.slots_lose _ _ fun h => by rw [ho] at h; cases h)]
    unfold Playback.Step.lose
    simp only [ho, Bool.false_eq_true, ↓reduceIte]

namespace Turn

/-- The playback machine after an input and its answers. -/
theorem fit_feed {w : Turn lim} (h : Fit w.state.play) (i : Input) : Fit (w.feed i).state.play :=
  by obtain ⟨evs, f⟩ := w.fed_feed i; rw [f.play]; exact h.runs _

/-- Giving up loses the device. -/
theorem lost_feed {w : Turn lim} (h : Fit w.state.play) (r : String) :
    (w.feed (.lose r)).state.play.over = true ∧ (w.feed (.lose r)).state.play.slots = [] := by
  obtain ⟨evs, f⟩ := w.fed_feed (.lose r)
  rw [f.play]
  exact over_runs (h.step (.lose r)) (over_lose _ r h) _

end Turn

/-! ## Nothing is left to be done -/

/-- What the state asked for has been done (`Turn.mend`). -/
structure State.Calm (s : State lim) : Prop where
  /-- A stream that needs the server has made the loop connect. -/
  begun : s.link = .idle → s.play.slots = []
  /-- An open connection has not failed. -/
  going : s.link.isOpen = true → s.play.over = false → s.play.client.phase.isFailed = false
  /-- Not too much waits. -/
  small : s.unsentSize ≤ maxUnsent lim
  /-- Without a server there is no connection. -/
  parted : s.play.over = true → s.link = .gone
  /-- And only then. -/
  gone : s.link = .gone → s.play.over = true ∨ s.course = .ended
  /-- The shutdown goes on only while a stream is on the server, and before its deadline. -/
  busy : ∀ due, s.course = .closing due → s.play.slots ≠ [] ∧ s.now < due
  /-- At the end there is no connection. -/
  over : s.course = .ended → s.link = .gone ∧ s.watch = [] ∧ s.alarms = []

/-- What holds of the watches and the alarms at every moment: they are the requests and the queued
sound that wait. -/
def State.Watched (s : State lim) : Prop :=
  s.course ≠ .ended → s.watch.map (·.entry) = s.awaited ∧ s.alarms.map (·.what) = s.play.waiting

/-- Watching again gives what waits. -/
theorem State.watched_rewatch (s : State lim) : s.rewatch.Watched := by
  intro _
  constructor
  · show (s.awaited.map _).map _ = s.awaited
    rw [List.map_map]
    refine (List.map_congr_left fun e _ => ?_).trans (List.map_id _)
    simp only [Function.comp]
    split <;> rfl
  · show (s.play.waiting.map _).map _ = s.play.waiting
    rw [List.map_map]
    refine (List.map_congr_left fun e _ => ?_).trans (List.map_id _)
    simp only [Function.comp]
    split
    · rename_i a h; simpa using List.find?_some h
    · rfl

namespace Turn

/-- One input. -/
theorem watched_take (w : Turn lim) (i : Input) : (w.take i).1.state.Watched :=
  State.watched_rewatch _

/-- What holds before and after every part of a turn: the playback machine is fit, the watches
are its requests, a gone connection has a reason, and after the end nothing is watched. -/
structure Whole (w : Turn lim) : Prop where
  fit : Fit w.state.play
  watched : w.state.Watched
  gone : w.state.link = .gone → w.state.play.over = true ∧ w.state.unsentSize = 0
  going : w.state.course ≠ .ended
  again : ∀ due, (w.state.link = .resting due ∨ w.state.link = .cookies due) → w.state.again = true

/-- An input watches again, whatever was watched before. -/
theorem whole_take {w : Turn lim} (fit : Fit w.state.play)
    (gone : w.state.link = .gone → w.state.play.over = true ∧ w.state.unsentSize = 0)
    (going : w.state.course ≠ .ended)
    (again : ∀ due, (w.state.link = .resting due ∨ w.state.link = .cookies due) →
      w.state.again = true) (i : Input) : (w.take i).1.Whole := by
  have f := w.fed_take i
  obtain ⟨_, _, _, e4, e5, e6⟩ := f.same
  refine ⟨by rw [f.play]; exact fit.runs _, w.watched_take i, fun hl => ?_, by rw [e6]; exact going,
    by rw [e4, e5]; exact again⟩
  obtain ⟨ho, hz⟩ := gone (e4 ▸ hl)
  refine ⟨by rw [f.play]; exact (over_runs fit ho _).1, ?_⟩
  have hs := (w.state.play.step_over i ho (fit.1.owed.ended ho)).2.1
  rw [← State.length_unsent] at hz ⊢
  have e : (w.take i).1.state.unsent = w.state.unsent ++ (w.state.play.step i).send.data.toList :=
    w.state.unsent_push _
  rw [e, hs, List.length_append, hz]; rfl

/-- An input keeps it. -/
theorem Whole.take {w : Turn lim} (h : w.Whole) (i : Input) : (w.take i).1.Whole :=
  whole_take h.fit h.gone h.going h.again i

/-- An input with its answers keeps it. -/
theorem Whole.feed {w : Turn lim} (h : w.Whole) (i : Input) : (w.feed i).Whole :=
  feed_keeps (P := Whole) (fun _ i h => h.take i) h i

/-- The connecting part. -/
theorem Whole.begin {w : Turn lim} (h : w.Whole) :
    w.begin.Whole ∧ (w.begin.state.link = .idle → w.begin.state.play.slots = []) ∧
      (w.state.play.over = true → w.begin.state.play.over = true) := by
  unfold Turn.begin
  split
  · split
    · exact ⟨⟨h.fit, h.watched, nofun, h.going, by rintro due (h | h) <;> cases h⟩, nofun, id⟩
    · exact ⟨h.feed _, fun _ => (lost_feed h.fit _).2, fun _ => (lost_feed h.fit _).1⟩
  · rename_i hc
    refine ⟨h, fun hl => ?_, id⟩
    exact Decidable.byContradiction fun hs => hc ⟨hl, hs⟩

/-- The refused part. -/
theorem Whole.denied {w : Turn lim} (h : w.Whole)
    (b : w.state.link = .idle → w.state.play.slots = []) :
    w.denied.Whole ∧ (w.denied.state.link = .idle → w.denied.state.play.slots = []) ∧
      (w.denied.state.link.isOpen = true → w.denied.state.play.over = false →
        w.denied.state.play.client.phase.isFailed = false) := by
  unfold Turn.denied
  split
  · split
    · split
      · obtain ⟨h1, h2⟩ := lost_feed h.fit (Playback.reasonOf ‹_›)
        exact ⟨h.feed _, fun _ => h2, fun _ ho => by rw [h1] at ho; cases ho⟩
      · exact ⟨⟨h.fit, h.watched, nofun, h.going, fun _ _ => rfl⟩, nofun, nofun⟩
    · rename_i hc
      exact ⟨h, b, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  · rename_i hp
    refine ⟨h, b, fun _ _ => ?_⟩
    cases hf : w.state.play.client.phase with
    | failed r => exact absurd hf (hp r)
    | _ => rfl

/-- The part against too much waiting. -/
theorem Whole.overflow {w : Turn lim} (h : w.Whole)
    (b : w.state.link = .idle → w.state.play.slots = [])
    (d : w.state.link.isOpen = true → w.state.play.over = false →
      w.state.play.client.phase.isFailed = false) :
    w.overflow.Whole ∧ (w.overflow.state.link = .idle → w.overflow.state.play.slots = []) ∧
      (w.overflow.state.link.isOpen = true → w.overflow.state.play.over = false →
        w.overflow.state.play.client.phase.isFailed = false) ∧
      (w.overflow.state.play.over = false → w.overflow.state.unsentSize ≤ maxUnsent lim) := by
  unfold Turn.overflow
  split
  · obtain ⟨h1, h2⟩ := lost_feed h.fit stuck
    exact ⟨h.feed _, fun _ => h2, (fun _ ho => by rw [h1] at ho; cases ho),
      fun ho => by rw [h1] at ho; cases ho⟩
  · exact ⟨h, b, d, fun _ => Nat.le_of_not_lt ‹_›⟩

/-- Doing what the state asks for leaves nothing to do. -/
theorem Whole.mend {w : Turn lim} (h : w.Whole) :
    w.mend.state.Calm ∧ (w.mend.state.course = .ended ∨ w.mend.Whole) := by
  obtain ⟨h1, b1, _⟩ := h.begin
  obtain ⟨h2, b2, d2⟩ := h1.denied b1
  obtain ⟨h3, b3, d3, s3⟩ := h2.overflow b2 d2
  unfold Turn.mend
  generalize w.begin.denied.overflow = v at h3 b3 d3 s3
  have h4 : v.part.Whole ∧ (v.part.state.link = .idle → v.part.state.play.slots = []) ∧
      (v.part.state.link.isOpen = true → v.part.state.play.over = false →
        v.part.state.play.client.phase.isFailed = false) ∧
      v.part.state.unsentSize ≤ maxUnsent lim ∧
      (v.part.state.play.over = true → v.part.state.link = .gone) := by
    unfold Turn.part
    split
    · rename_i hc
      exact ⟨⟨h3.fit, h3.watched, fun _ => ⟨hc.1, rfl⟩, h3.going, by rintro due (h | h) <;> cases h⟩,
        nofun, nofun, Nat.zero_le _, fun _ => rfl⟩
    · rename_i hc
      have hg : v.state.play.over = true → v.state.link = .gone := fun ho =>
        Decidable.byContradiction fun hl => hc ⟨ho, hl⟩
      refine ⟨h3, b3, d3, ?_, hg⟩
      cases ho : v.state.play.over with
      | false => exact s3 ho
      | true => rw [(h3.gone (hg ho)).2]; exact Nat.zero_le _
  generalize v.part = u at h4
  obtain ⟨h4, b4, d4, s4, p4⟩ := h4
  unfold Turn.finish
  split
  · rename_i due hd
    split
    · exact ⟨⟨nofun, nofun, Nat.zero_le _, fun _ => rfl, fun _ => .inr rfl, nofun,
        fun _ => ⟨rfl, rfl, rfl⟩⟩, .inl rfl⟩
    · rename_i hc
      refine ⟨⟨b4, d4, s4, p4, fun hl => .inl (h4.gone hl).1, fun due' hd' => ?_, fun he => absurd he h4.going⟩,
        .inr h4⟩
      cases hd.symm.trans hd'
      exact ⟨fun hs => hc (.inl hs), Nat.lt_of_not_le fun hs => hc (.inr hs)⟩
  · rename_i hn
    exact ⟨⟨b4, d4, s4, p4, fun hl => .inl (h4.gone hl).1, fun due hd => absurd hd (hn due),
      fun he => absurd he h4.going⟩, .inr h4⟩

/-- When nothing is left to do, nothing is done. -/
theorem mend_calm {w : Turn lim} (h : w.state.Calm) : w.mend = w := by
  have e1 : w.begin = w := by
    unfold Turn.begin
    split
    · rename_i hc; exact absurd (h.begun hc.1) hc.2
    · rfl
  have e2 : w.denied = w := by
    unfold Turn.denied
    split
    · rename_i r hp
      split
      · rename_i hc
        have := h.going hc.1 hc.2
        rw [hp] at this; cases this
      · rfl
    · rfl
  have e3 : w.overflow = w := ite_eq_right (Nat.not_lt.mpr h.small)
  have e4 : w.part = w := ite_eq_right fun hc => hc.2 (h.parted hc.1)
  have e5 : w.finish = w := by
    unfold Turn.finish
    split
    · rename_i due hd
      obtain ⟨h1, h2⟩ := h.busy due hd
      exact ite_eq_right fun hc => hc.elim h1 (Nat.not_le.mpr h2)
    · rfl
  unfold Turn.mend
  rw [e1, e2, e3, e4, e5]

end Turn
end Parts

/-! ## Properties that every part of a turn keeps -/

section Keeping

variable {lim : Limits}

/-- A property of a turn that its parts keep, one field for each thing they do. -/
structure Kept (P : Turn lim → Prop) : Prop where
  /-- The playback machine gets an input that is neither a request nor a new connection. -/
  feed : ∀ w i, i.request? = none → (∀ c, i ≠ .reconnect c) → P w → P (w.feed i)
  /-- The watches and the alarms change. -/
  mark : ∀ w watch alarms, P w → P { w with state := { w.state with watch, alarms } }
  /-- The clocks of the silent device run. -/
  pass : ∀ w wants d, P w →
    P { w with state := { w.state with device := w.state.device.advance wants d } }
  /-- The first connection. -/
  connect : ∀ w server, w.state.link = .idle → w.state.play.slots ≠ [] →
    w.state.config.server = .ok server → P w → P { w with
      state := { w.state with link := .connecting (w.state.now + connectLimit) }
      ops := w.ops ++ [.connect server] }
  /-- Access was denied for the first time. -/
  rest : ∀ w, w.state.link.isOpen = true → w.state.again = false → P w → P { w with
      state := { w.state.unlink (.resting (w.state.now + retryWait)) with again := true }
      ops := w.ops ++ [.close] }
  /-- The device is lost. -/
  part : ∀ w, w.state.play.over = true → w.state.link ≠ .gone → P w → P { w with
      state := w.state.unlink .gone
      ops := w.ops ++ w.state.link.closing ++ [.lost (w.state.play.session.lost.getD "")] }
  /-- The shutdown is over. -/
  finish : ∀ w due, w.state.course = .closing due → P w → P { w with
      state := { w.state.unlink .gone with watch := [], alarms := [], course := .ended }
      ops := w.ops ++ w.state.link.closing ++ [.ended] }
  /-- The cookies are read again. -/
  reread : ∀ w due, w.state.link = .resting due → P w → P { w with
      state := { w.state with link := .cookies (w.state.now + connectLimit) }
      ops := w.ops ++ [.readCookies w.state.config.cookiePaths Address.cookieReadLimit] }

/-- The same, for a property for which it matters why an alarm rings. -/
structure Walks (P : Turn lim → Prop) : Prop where
  /-- The playback machine gets an input that is neither a request nor a new connection, nor gives
  a stream up that got no credit. -/
  feed : ∀ w i, i.request? = none → (∀ c, i ≠ .reconnect c) → (∀ k, i ≠ .expire k starved) →
    P w → P (w.feed i)
  /-- The requests that were too late are marked. -/
  mark : ∀ w watch, P w → P { w with state := { w.state with watch } }
  /-- The alarms ring. -/
  ring : ∀ w, P w → P w.expireAlarms
  /-- The clocks of the silent device run. -/
  pass : ∀ w wants d, P w →
    P { w with state := { w.state with device := w.state.device.advance wants d } }
  /-- The first connection. -/
  connect : ∀ w server, w.state.link = .idle → w.state.play.slots ≠ [] →
    w.state.config.server = .ok server → P w → P { w with
      state := { w.state with link := .connecting (w.state.now + connectLimit) }
      ops := w.ops ++ [.connect server] }
  /-- Access was denied for the first time. -/
  rest : ∀ w, w.state.link.isOpen = true → w.state.again = false → P w → P { w with
      state := { w.state.unlink (.resting (w.state.now + retryWait)) with again := true }
      ops := w.ops ++ [.close] }
  /-- The device is lost. -/
  part : ∀ w, w.state.play.over = true → w.state.link ≠ .gone → P w → P { w with
      state := w.state.unlink .gone
      ops := w.ops ++ w.state.link.closing ++ [.lost (w.state.play.session.lost.getD "")] }
  /-- The shutdown is over. -/
  finish : ∀ w due, w.state.course = .closing due → P w → P { w with
      state := { w.state.unlink .gone with watch := [], alarms := [], course := .ended }
      ops := w.ops ++ w.state.link.closing ++ [.ended] }
  /-- The cookies are read again. -/
  reread : ∀ w due, w.state.link = .resting due → P w → P { w with
      state := { w.state with link := .cookies (w.state.now + connectLimit) }
      ops := w.ops ++ [.readCookies w.state.config.cookiePaths Address.cookieReadLimit] }

/-- A request that was answered too late is another reason than sound that got no credit. -/
theorem late_ne_starved (x : Watch) (k : StreamKey) :
    Input.expire x.entry.key (late x.entry.command) ≠ .expire k starved := by
  intro h
  have h : late x.entry.command = starved := (Input.expire.inj h).2
  revert h
  cases x.entry.command <;> simp only [late, starved] <;> decide

namespace Walks

variable {P : Turn lim → Prop}

/-- Several inputs. -/
theorem feeds (k : Walks P) {α : Type} (f : α → Input) (hf : ∀ a, (f a).request? = none)
    (hc : ∀ a c, f a ≠ .reconnect c)
    (hs : ∀ a k, f a ≠ .expire k starved) (l : List α) {w : Turn lim} (h : P w) :
    P (l.foldl (fun w a => w.feed (f a)) w) := by
  induction l generalizing w with
  | nil => exact h
  | cons a l ih => exact ih (k.feed w _ (hf a) (hc a) (hs a) h)

/-- What the state asks for. -/
theorem mend (k : Walks P) {w : Turn lim} (h : P w) : P w.mend := by
  have lose (w : Turn lim) (r : String) (h : P w) : P (w.feed (.lose r)) :=
    k.feed w _ rfl nofun nofun h
  have h1 : P w.begin := by
    unfold Turn.begin
    split
    · rename_i hc
      split
      · rename_i server hs; exact k.connect w server hc.1 hc.2 hs h
      · exact lose _ _ h
    · exact h
  have h2 : P w.begin.denied := by
    generalize w.begin = w at h1
    unfold Turn.denied
    split
    · split
      · rename_i hc
        split
        · exact lose _ _ h1
        · rename_i ha; exact k.rest w hc.1 (by simpa using ha) h1
      · exact h1
    · exact h1
  have h3 : P w.begin.denied.overflow := by
    generalize w.begin.denied = w at h2
    unfold Turn.overflow
    split
    · exact lose _ _ h2
    · exact h2
  have h4 : P w.begin.denied.overflow.part := by
    generalize w.begin.denied.overflow = w at h3
    unfold Turn.part
    split
    · rename_i hc; exact k.part w hc.1 hc.2 h3
    · exact h3
  unfold Turn.mend
  generalize w.begin.denied.overflow.part = w at h4
  unfold Turn.finish
  split
  · rename_i due hd
    split
    · exact k.finish w due hd h4
    · exact h4
  · exact h4

/-- The deadlines. -/
theorem expire (k : Walks P) {w : Turn lim} (h : P w) : P w.expire := by
  have h0 := k.mark w (w.state.watch.map fun x =>
    if x.isLate w.state.now then { x with due := none } else x) h
  have h1 : P w.expireRequests := by
    unfold Turn.expireRequests
    exact k.feeds (fun x : Watch => .expire x.entry.key (late x.entry.command)) (fun _ => rfl)
      (fun _ _ => nofun) late_ne_starved (w.state.watch.filter (·.isLate w.state.now)) h0
  replace h1 := k.ring _ h1
  unfold Turn.expire
  generalize w.expireRequests.expireAlarms = w at h1
  unfold Turn.expireLink
  split
  · split
    · rename_i due hl; exact k.reread w due hl h1
    · exact k.feed _ _ rfl nofun nofun h1
  · split
    · exact k.feed _ _ rfl nofun nofun h1
    · exact h1

/-- The time. -/
theorem elapse (k : Walks P) {w : Turn lim} (h : P w) (d : Nat) : P (w.elapse d) :=
  k.feeds Input.silent (fun _ => rfl) (fun _ _ => nofun) (fun _ _ => nofun) _ (k.pass w _ _ h)

end Walks

/-- What an event says keeps a property that the parts keep, if the two parts that belong to
events alone keep it too: the requests, and a connection that opens. -/
theorem Walks.handle {P : Turn lim → Prop} (k : Walks P) {w : Turn lim} (h : P w) (e : Event)
    (request : ∀ r, e = .request r → P w → P (w.request r))
    (shutdown : e = .shutdown → P w → P w.shutdown)
    (opened : ∀ due, e = .opened → w.state.link = .connecting due → P w →
      P { w with state := { w.state with link := .open due, stall := w.state.now + writeLimit } })
    (stray : e = .opened → P w → P { w with ops := w.ops ++ [.close] })
    (cookies : ∀ due server cookie, w.state.link = .cookies due →
      w.state.config.server = .ok server → P w → P (w.reopen server cookie)) :
    P (w.handle e) := by
  cases e with
  | tick => exact h
  | wrote n => exact h
  | request r => exact request r rfl h
  | shutdown => exact shutdown rfl h
  | measure id =>
    simp only [Turn.handle]
    split
    · split
      · exact k.feed _ _ rfl nofun nofun h
      · exact h
    · exact h
  | opened =>
    simp only [Turn.handle]
    split
    · rename_i due hl; exact opened due rfl hl h
    · exact h
    · exact stray rfl h
  | refused r =>
    simp only [Turn.handle]
    split
    · exact k.feed _ _ rfl nofun nofun h
    · exact h
  | received b =>
    simp only [Turn.handle]
    split
    · exact k.feed _ _ rfl nofun nofun h
    · exact h
  | closed r =>
    simp only [Turn.handle]
    split
    · cases r <;> exact k.feed _ _ rfl nofun nofun h
    · exact h
  | cookies reads =>
    cases hl : w.state.link with
    | cookies due =>
      cases hs : w.state.config.server with
      | ok server =>
        simp only [Turn.handle, hl, hs]
        exact cookies due server _ hl hs h
      | error e => simp only [Turn.handle, hl, hs]; exact h
    | _ => simp only [Turn.handle, hl]; exact h

/-- An alarm gives an input that is neither a request nor a new connection. -/
theorem _root_.LeanGtk.Pulse.Loop.Alarm.input_plain (x : Alarm) : x.input.request? = none ∧
    ∀ c, x.input ≠ .reconnect c := by
  obtain ⟨⟨k, _ | _⟩, _, _⟩ := x <;> exact ⟨rfl, nofun⟩

namespace Kept

variable {P : Turn lim → Prop}

/-- The weaker demand. -/
theorem walks (k : Kept P) : Walks P where
  feed := fun w i h1 h2 _ => k.feed w i h1 h2
  mark := fun w l => k.mark w l w.state.alarms
  ring := fun w h => by
    unfold Turn.expireAlarms
    have h0 := k.mark w w.state.watch (w.state.alarms.filter fun x => w.state.now < x.due) h
    generalize ({ w with state := _ } : Turn lim) = v at h0 ⊢
    generalize w.state.alarms.filter _ = l
    induction l generalizing v with
    | nil => exact h0
    | cons a l ih => exact ih _ (k.feed v _ a.input_plain.1 a.input_plain.2 h0)
  pass := k.pass
  connect := k.connect
  rest := k.rest
  part := k.part
  finish := k.finish
  reread := k.reread

/-- What the state asks for. -/
theorem mend (k : Kept P) {w : Turn lim} (h : P w) : P w.mend := k.walks.mend h

/-- The deadlines. -/
theorem expire (k : Kept P) {w : Turn lim} (h : P w) : P w.expire := k.walks.expire h

/-- The time. -/
theorem elapse (k : Kept P) {w : Turn lim} (h : P w) (d : Nat) : P (w.elapse d) :=
  k.walks.elapse h d

end Kept

/-- The same for an event. -/
theorem Kept.handle {P : Turn lim → Prop} (k : Kept P) {w : Turn lim} (h : P w) (e : Event)
    (request : ∀ r, e = .request r → P w → P (w.request r))
    (shutdown : e = .shutdown → P w → P w.shutdown)
    (opened : ∀ due, e = .opened → w.state.link = .connecting due → P w →
      P { w with state := { w.state with link := .open due, stall := w.state.now + writeLimit } })
    (stray : e = .opened → P w → P { w with ops := w.ops ++ [.close] })
    (cookies : ∀ due server cookie, w.state.link = .cookies due →
      w.state.config.server = .ok server → P w → P (w.reopen server cookie)) :
    P (w.handle e) :=
  k.walks.handle h e request shutdown opened stray cookies

/-- The machine at the beginning of a turn: the clock was read, and the socket took some bytes. -/
def State.woken (s : State lim) (t : Nat) (e : Event) : State lim := (s.clock t).wrote e.written

/-- What the beginning of a turn leaves alone. -/
theorem State.woken_same (s : State lim) (t : Nat) (e : Event) :
    (s.woken t e).config = s.config ∧ (s.woken t e).last = t ∧
      (s.woken t e).now = s.now + (t - s.last) ∧ (s.woken t e).play = s.play ∧
      (s.woken t e).device = s.device ∧ (s.woken t e).link = s.link ∧
      (s.woken t e).again = s.again ∧ (s.woken t e).watch = s.watch ∧
      (s.woken t e).course = s.course :=
  (s.clock t).wrote_same e.written

/-- Nor does it touch the sound that waits. -/
theorem State.woken_alarms (s : State lim) (t : Nat) (e : Event) :
    (s.woken t e).alarms = s.alarms := (s.clock t).wrote_alarms e.written

/-- A turn before the end, part by part. -/
theorem State.step_eq (s : State lim) (t : Nat) (e : Event) (h : s.course ≠ .ended) :
    s.step t e = ((((Turn.elapse { state := s.woken t e } (t - s.last)).handle e).mend).expire).mend
    := by
  unfold State.step
  split
  · exact absurd ‹_› h
  · rfl

/-! ## The deadlines are in the future -/

/-- Every deadline of the state is in the future. That of the shutdown is part of `Calm`. -/
structure State.Ahead (s : State lim) : Prop where
  /-- That of the connection. -/
  link : ∀ due, s.linkDue = some due → s.now < due
  /-- That of writing. -/
  write : ∀ due, s.writeDue = some due → s.now < due
  /-- Those of the requests, and of the sound that waits. -/
  watch : (∀ x ∈ s.watch, ∀ due, x.due = some due → s.now < due) ∧ ∀ x ∈ s.alarms, s.now < x.due

/-- The deadlines of the requests are in the future. -/
def Turn.Watched (w : Turn lim) : Prop :=
  ∀ x ∈ w.state.watch, ∀ due, x.due = some due → w.state.now < due

/-- Those of the requests and of the sound that waits. -/
def Turn.Watching (w : Turn lim) : Prop :=
  w.Watched ∧ ∀ x ∈ w.state.alarms, w.state.now < x.due

/-- The deadlines of the connection are in the future, or there is no connection to wait for. -/
def Turn.Waiting (w : Turn lim) : Prop :=
  w.state.play.over = true ∨ ((∀ due, w.state.linkDue = some due → w.state.now < due) ∧
    ∀ due, w.state.writeDue = some due → w.state.now < due)

/-- Every request is given some time. -/
theorem State.allowance_pos (s : State lim) (e : Client.Entry StreamKey) : 0 < s.allowance e := by
  unfold allowance
  split
  · exact Nat.lt_of_lt_of_le (by decide : 0 < drainLimit) (Nat.le_add_right _ _)
  · decide

/-- So is queued sound. -/
theorem State.patience_pos (s : State lim) (x : StreamKey × Playback.Wait) : 0 < s.patience x := by
  unfold patience
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  cases x.2 <;> decide

namespace Turn

/-- An input starts new watches only from now on. -/
theorem Watched.take {w : Turn lim} (h : w.Watched) (i : Input) : (w.take i).1.Watched := by
  obtain ⟨_, _, e3, _⟩ := (w.fed_take i).same
  intro x hx due hd
  rw [e3]
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  have hw : (w.state.push (w.state.play.step i).send).watch = w.state.watch :=
    (w.state.push_same _).2.2.2.2.2.2.2.1
  have hn : (w.state.push (w.state.play.step i).send).now = w.state.now :=
    (w.state.push_same _).2.2.1
  split at hd
  · rename_i y hy
    have hy := List.mem_of_find?_eq_some hy
    exact h y (hw ▸ hy) due hd
  · cases hd
    show _ < (w.state.push _).now + _
    rw [hn]
    exact Nat.lt_add_of_pos_right (State.allowance_pos _ _)

/-- And new alarms. -/
theorem Watching.take {w : Turn lim} (h : w.Watching) (i : Input) : (w.take i).1.Watching := by
  refine ⟨h.1.take i, ?_⟩
  obtain ⟨_, _, e3, _⟩ := (w.fed_take i).same
  intro x hx
  rw [e3]
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  have hw : (w.state.push (w.state.play.step i).send).alarms = w.state.alarms :=
    w.state.push_alarms _
  have hn : (w.state.push (w.state.play.step i).send).now = w.state.now :=
    (w.state.push_same _).2.2.1
  split
  · rename_i y hy
    have hy := List.mem_of_find?_eq_some hy
    exact Nat.lt_of_lt_of_le (h.2 y (hw ▸ hy)) (Nat.le_max_left _ _)
  · show _ < (w.state.push _).now + _
    rw [hn]
    exact Nat.lt_add_of_pos_right (State.patience_pos _ _)

/-- An input with its answers. -/
theorem Watching.feed {w : Turn lim} (h : w.Watching) (i : Input) : (w.feed i).Watching :=
  feed_keeps (P := Watching) (fun _ i h => h.take i) h i

/-- After their deadlines were dealt with, those that are left are in the future. -/
theorem watching_expire (w : Turn lim) : w.expireRequests.expireAlarms.Watching := by
  suffices H : w.expireRequests.Watched from
    feeds_keep (P := Watching) (fun _ i h => h.take i) Alarm.input _
      ⟨H, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩
  refine feeds_keep (P := Turn.Watched) (fun _ i h => h.take i) _ _ ?_
  intro x hx due hd
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  split at hd
  · cases hd
  · rename_i hl
    refine Nat.lt_of_not_le fun hle => hl ?_
    show y.due.any _ = true
    rw [hd]; exact decide_eq_true hle

/-- A deadline that has not passed is in the future. -/
theorem ahead_of_any {o : Option Nat} {n : Nat} (h : ¬ o.any (· ≤ n) = true) :
    ∀ due, o = some due → n < due := by
  rintro due rfl
  exact Nat.lt_of_not_le fun hle => h (decide_eq_true hle)

/-- The deadlines of the connection are dealt with. -/
theorem Whole.expireLink {w : Turn lim} (h : w.Whole) (a : w.Watching) :
    w.expireLink.Whole ∧ w.expireLink.Watching ∧ w.expireLink.Waiting := by
  unfold Turn.expireLink
  split
  · split
    · rename_i due hl
      refine ⟨⟨h.fit, h.watched, nofun, h.going, fun _ _ => h.again due (.inl hl)⟩, a, .inr ⟨?_, ?_⟩⟩
      · intro due hd
        cases hd
        exact Nat.lt_add_of_pos_right (by decide)
      · intro due hd
        cases hd
    · exact ⟨h.feed _, a.feed _, .inl (lost_feed h.fit _).1⟩
  · rename_i h1
    split
    · exact ⟨h.feed _, a.feed _, .inl (lost_feed h.fit _).1⟩
    · rename_i h2
      exact ⟨h, a, .inr ⟨ahead_of_any h1, ahead_of_any h2⟩⟩

/-- Doing what the state asks for leaves only deadlines in the future. -/
theorem Whole.ahead {w : Turn lim} (h : w.Whole) (a : w.Watching) (b : w.Waiting) :
    w.mend.state.Ahead := by
  obtain ⟨h1, b1, _⟩ := h.begin
  have a1 : w.begin.Watching ∧ w.begin.Waiting := by
    unfold Turn.begin
    split
    · split
      · refine ⟨a, .inr ⟨?_, nofun⟩⟩
        intro due hd
        cases hd
        exact Nat.lt_add_of_pos_right (by decide)
      · exact ⟨a.feed _, .inl (lost_feed h.fit _).1⟩
    · exact ⟨a, b⟩
  obtain ⟨h2, b2, d2⟩ := h1.denied b1
  have a2 : w.begin.denied.Watching ∧ w.begin.denied.Waiting := by
    generalize w.begin = w at h1 a1
    unfold Turn.denied
    split
    · split
      · split
        · exact ⟨a1.1.feed _, .inl (lost_feed h1.fit _).1⟩
        · refine ⟨a1.1, .inr ⟨?_, nofun⟩⟩
          intro due hd
          cases hd
          exact Nat.lt_add_of_pos_right (by decide)
      · exact a1
    · exact a1
  obtain ⟨h3, _⟩ := h2.overflow b2 d2
  have a3 : w.begin.denied.overflow.Watching ∧ w.begin.denied.overflow.Waiting := by
    generalize w.begin.denied = w at h2 a2
    unfold Turn.overflow
    split
    · exact ⟨a2.1.feed _, .inl (lost_feed h2.fit _).1⟩
    · exact a2
  unfold Turn.mend
  generalize w.begin.denied.overflow = v at h3 a3
  have a4 : v.part.state.Ahead := by
    unfold Turn.part
    split
    · exact ⟨nofun, nofun, a3.1⟩
    · rename_i hc
      rcases a3.2 with ho | ⟨l, m⟩
      · have hg : v.state.link = .gone := Decidable.byContradiction fun hl => hc ⟨ho, hl⟩
        exact ⟨fun due hd => by simp [State.linkDue, hg] at hd,
          fun due hd => by simp [State.writeDue, hg, Link.isOpen] at hd, a3.1⟩
      · exact ⟨l, m, a3.1⟩
  generalize v.part = u at a4
  unfold Turn.finish
  split
  · split
    · exact ⟨nofun, nofun, nofun, nofun⟩
    · exact a4
  · exact a4

end Turn

/-! ## The state between two turns -/

/-- What holds of the machine between two turns. -/
structure State.Resting (s : State lim) : Prop where
  /-- Nothing is left to do. -/
  calm : s.Calm
  /-- The deadlines are in the future. -/
  ahead : s.Ahead
  /-- Before the end the parts fit together. -/
  whole : s.course ≠ .ended → Turn.Whole { state := s }

/-- The parts of a turn need only the state. -/
theorem Turn.Whole.of_state {w : Turn lim} (h : w.Whole) (v : Turn lim) (e : v.state = w.state) :
    v.Whole := by
  obtain ⟨a, b, c, d, f⟩ := h
  exact ⟨by rw [e]; exact a, by rw [e]; exact b, by rw [e]; exact c, by rw [e]; exact d, by rw [e]; exact f⟩

namespace Turn

/-- The alarms that rang are gone; what waits still was watched again. -/
theorem Whole.expireAlarms {w : Turn lim} (h : w.Whole) : w.expireAlarms.Whole := by
  unfold Turn.expireAlarms
  cases hl : w.state.alarms.filter (·.due ≤ w.state.now) with
  | nil =>
    have e : (w.state.alarms.filter fun x => w.state.now < x.due) = w.state.alarms := by
      rw [List.filter_eq_self]
      intro x hx
      have := List.filter_eq_nil_iff.mp hl x hx
      exact decide_eq_true (Nat.lt_of_not_le fun h => this (decide_eq_true h))
    rw [e]; exact h
  | cons a l =>
    refine feeds_keep (P := Whole) (fun _ i h => h.take i) Alarm.input l ?_
    -- Any input watches again, so the alarms before it do not matter.
    generalize (w.state.alarms.filter fun x => w.state.now < x.due) = m
    exact feed_after (fun _ i h => h.take i)
      (whole_take (w := { w with state := { w.state with alarms := m } }) h.fit h.gone h.going
        h.again a.input)

/-- The end of a turn: from any turn whose parts fit together. -/
theorem Whole.settled {w : Turn lim} (h : w.Whole) : w.mend.expire.mend.state.Resting := by
  obtain ⟨c, hw⟩ := h.mend
  by_cases he : w.mend.state.course = .ended
  · obtain ⟨hl, hx, ha⟩ := c.over he
    have e1 : w.mend.expireRequests = w.mend := by
      unfold expireRequests
      rw [hx]
      simp only [List.filter_nil, List.foldl_nil, List.map_nil]
      rw [← hx]
    have e2 : w.mend.expire = w.mend := by
      unfold expire
      have e3 : w.mend.expireAlarms = w.mend := by
        unfold Turn.expireAlarms
        rw [ha]
        simp only [List.filter_nil, List.foldl_nil]
        rw [← ha]
      rw [e1, e3]
      simp [Turn.expireLink, State.linkDue, State.writeDue, hl, Link.isOpen]
    rw [e2, mend_calm c]
    refine ⟨c, ⟨?_, ?_, ?_⟩, fun h => absurd he h⟩
    · intro due hd; simp [State.linkDue, hl] at hd
    · intro due hd; simp [State.writeDue, hl, Link.isOpen] at hd
    · rw [hx, ha]; exact ⟨nofun, nofun⟩
  · have h1 := hw.resolve_left he
    have h2 : w.mend.expireRequests.Whole := by
      refine feeds_keep (P := Whole) (fun _ i h => h.take i) _ _ ?_
      refine ⟨h1.fit, fun hc => ?_, h1.gone, h1.going, h1.again⟩
      refine ⟨?_, (h1.watched hc).2⟩
      show (List.map _ _).map _ = _
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left fun x _ => ?_) (h1.watched hc).1
      simp only [Function.comp]
      split <;> rfl
    obtain ⟨h3, a3, b3⟩ := h2.expireAlarms.expireLink (watching_expire _)
    obtain ⟨c4, h4⟩ := h3.mend
    exact ⟨c4, h3.ahead a3 b3, fun hc => (h4.resolve_left hc).of_state _ rfl⟩

/-- Time passes. -/
theorem Whole.elapse {w : Turn lim} (h : w.Whole) (d : Nat) : (w.elapse d).Whole :=
  feeds_keep (P := Whole) (fun _ i h => h.take i) Input.silent _
    ⟨h.fit, h.watched, h.gone, h.going, h.again⟩

/-- What an event says. -/
theorem Whole.handle {w : Turn lim} (h : w.Whole) (e : Event) : (w.handle e).Whole := by
  cases e with
  | tick => exact h
  | wrote n => exact h
  | request r =>
    simp only [Turn.handle, Turn.request]
    split
    · exact (h.feed _).of_state _ rfl
    · exact h.of_state _ rfl
  | shutdown =>
    simp only [Turn.handle, Turn.shutdown]
    split
    · refine feeds_keep (P := Whole) (fun _ i h => h.take i) _ _ ?_
      rename_i hc
      exact ⟨h.fit, fun _ => h.watched (by rw [hc]; nofun), h.gone, nofun, h.again⟩
    · exact h
  | measure id =>
    simp only [Turn.handle]
    repeat' split
    all_goals first | exact h.feed _ | exact h
  | opened =>
    simp only [Turn.handle]
    split
    · exact ⟨h.fit, h.watched, nofun, h.going, by rintro due (h | h) <;> cases h⟩
    · exact h
    · exact h.of_state _ rfl
  | refused r =>
    simp only [Turn.handle]
    split
    · exact h.feed _
    · exact h
  | received b =>
    simp only [Turn.handle]
    split
    · exact h.feed _
    · exact h
  | closed r =>
    simp only [Turn.handle]
    split
    · exact h.feed _
    · exact h
  | cookies reads =>
    simp only [Turn.handle]
    split
    · rename_i due server hl _
      have h1 : Whole { w with state := w.state.unlink w.state.link } :=
        ⟨h.fit, h.watched, fun hg => ⟨(h.gone hg).1, rfl⟩, h.going, h.again⟩
      have h2 := h1.feed (.reconnect (Address.chooseCookie reads))
      exact ⟨h2.fit, h2.watched, nofun, h2.going, by rintro due (h | h) <;> cases h⟩
    · exact h

end Turn

namespace State

/-- The beginning of a turn keeps the parts together. -/
theorem Resting.woken {s : State lim} (h : s.Resting) (he : s.course ≠ .ended) (t : Nat)
    (e : Event) : Turn.Whole { state := s.woken t e } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.whole he
  obtain ⟨_, _, _, e4, _, e6, e7, e8, e9⟩ := s.woken_same t e
  refine ⟨by rw [e4]; exact h1, fun hc => ?_, fun hl => ?_, by rw [e9]; exact h4,
    by rw [e6, e7]; exact h5⟩
  · show (s.woken t e).watch.map _ = (s.woken t e).awaited ∧ (s.woken t e).alarms.map _ = _
    unfold State.awaited
    rw [e8, e4, s.woken_alarms]; exact h2 he
  · have hl : s.link = .gone := e6 ▸ hl
    refine ⟨by rw [e4]; exact (h3 hl).1, ?_⟩
    have : s.woken t e = s.clock t := by
      unfold State.woken State.wrote
      exact ite_eq_left (.inl (by show s.link.isOpen = false; rw [hl]; rfl))
    show (s.woken t e).unsentSize = 0
    rw [this]; exact (h3 hl).2

/-- After the end a turn only moves the clock and answers. -/
theorem Resting.after {s : State lim} (h : s.Resting) (he : s.course = .ended) (t : Nat)
    (e : Event) : (s.step t e).state = s.clock t ∧ (s.step t e).fed = [] ∧
      (s.step t e).ops = match e with
        | .request r => [.answer r.id (.refused shutDown)]
        | .opened => [.close]
        | _ => [] := by
  have hl := (h.calm.over he).1
  have hw : s.woken t e = s.clock t := by
    unfold State.woken State.wrote
    exact ite_eq_left (.inl (by show s.link.isOpen = false; rw [hl]; rfl))
  have e1 : s.step t e = Turn.handle { state := s.clock t } e := by
    unfold State.step
    rw [he]
    exact congrArg (fun x => Turn.handle { state := x } e) hw
  have hc : (s.clock t).course = .ended := he
  have hl : (s.clock t).link = .gone := hl
  rw [e1]
  cases e with
  | measure id => simp only [Turn.handle, hl, Link.isOpen]; split <;> simp
  | request r => simp [Turn.handle, Turn.request, hc]
  | shutdown => simp [Turn.handle, Turn.shutdown, hc]
  | _ => simp [Turn.handle, hl, Link.active, Link.isOpen]

/-- A turn ends as it began. -/
theorem Resting.step {s : State lim} (h : s.Resting) (t : Nat) (e : Event) :
    (s.step t e).state.Resting := by
  by_cases he : s.course = .ended
  · rw [(h.after he t e).1]
    obtain ⟨hl, hw, ha⟩ := h.calm.over he
    refine ⟨⟨h.calm.begun, h.calm.going, h.calm.small, h.calm.parted, h.calm.gone, fun due hd => ?_, h.calm.over⟩,
      ⟨fun due hd => ?_, fun due hd => ?_, ?_⟩, fun hc => absurd he hc⟩
    · replace hd : s.course = .closing due := hd
      rw [he] at hd; cases hd
    · replace hd : s.linkDue = some due := hd
      simp [linkDue, hl] at hd
    · replace hd : s.writeDue = some due := hd
      simp [writeDue, hl, Link.isOpen] at hd
    · show (∀ x ∈ s.watch, _) ∧ ∀ x ∈ s.alarms, _
      rw [hw, ha]; exact ⟨nofun, nofun⟩
  · rw [s.step_eq t e he]
    exact (((h.woken he t e).elapse _).handle e).settled

/-- A new session. -/
theorem resting_start {config : Config} {reads : List (Option ByteArray)} {t : Nat} {s : State lim}
    (ok : start lim config reads t = .ok s) : s.Resting ∧
      ∃ play hello, Playback.State.start lim config.playback (Address.chooseCookie reads) =
        .ok (play, hello) ∧ s = { config, last := t, play, out := hello } := by
  unfold start at ok
  split at ok
  · rename_i play hello hp
    split at ok
    · rename_i hs
      cases ok
      have fit : Fit play := Playback.History.sound hp []
      have ho : play.over = false ∧ play.slots = [] ∧ play.client.phase.pending = [] := by
        unfold Playback.State.start at hp
        split at hp
        · rename_i cl b _ hc
          cases hp
          refine ⟨rfl, rfl, ?_⟩
          unfold Client.start at hc
          split at hc
          · cases hc; rfl
          · cases hc
          · cases hc
        · cases hp
        · cases hp
      refine ⟨⟨⟨fun _ => ho.2.1, nofun, hs, fun h => ?_, nofun, nofun, nofun⟩,
        ⟨nofun, nofun, nofun, nofun⟩, fun _ => ⟨fit, fun _ => ?_, nofun, nofun, ?_⟩⟩, play, hello, hp, rfl⟩
      · rw [ho.1] at h; cases h
      · show [] = State.awaited _ ∧ [] = play.waiting
        unfold State.awaited Playback.State.waiting
        rw [ho.1, ho.2.1]; exact ⟨ho.2.2.symm, rfl⟩
      · rintro due (h | h) <;> cases h
    · cases ok
  · cases ok

end State

end Keeping

/-! ## Counting what the driver is told -/

section Counting

variable {lim : Limits}

/-- What operations of some kinds count, and what a state still allows. The state counts by its
connection, by whether the second attempt was used, and by its course. -/
structure Budget (f : Op → Nat) (g : Link → Bool → Course → Nat) : Prop where
  note : ∀ o, o.isNote = true → f o = 0
  answer : ∀ id a, f (.answer id a) = 0
  close : f .close = 0
  connect : ∀ s due a c, f (.connect s) + g (.connecting due) a c ≤ g .idle a c
  rest : ∀ due l c, l.isOpen = true → g (.resting due) true c ≤ g l false c
  part : ∀ r l a c, l ≠ .gone → f (.lost r) + g .gone a c ≤ g l a c
  finish : ∀ due l a, f .ended + g .gone a .ended ≤ g l a (.closing due)
  reread : ∀ p n due due' a c, f (.readCookies p n) + g (.cookies due) a c ≤ g (.resting due') a c
  opened : ∀ due due' a c, g (.open due) a c ≤ g (.connecting due') a c
  again : ∀ s due due' c, f (.connect s) + g (.connecting due) true c ≤ g (.cookies due') true c
  shut : ∀ l a due, g l a (.closing due) ≤ g l a .running

/-- What some operations count together. -/
def count (f : Op → Nat) (l : List Op) : Nat := (l.map f).sum

/-- One list after the other. -/
theorem count_append (f : Op → Nat) (a b : List Op) : count f (a ++ b) = count f a + count f b := by
  unfold count; rw [List.map_append, List.sum_append]

/-- A turn has not used more than `n`, counting what is left. -/
def Within (f : Op → Nat) (g : Link → Bool → Course → Nat) (n : Nat) (w : Turn lim) : Prop :=
  count f w.ops + g w.state.link w.state.again w.state.course ≤ n

variable {f : Op → Nat} {g : Link → Bool → Course → Nat} {n : Nat}

/-- An input tells the driver nothing that counts. -/
theorem Budget.fed (b : Budget f g) {w : Turn lim} (h : Within f g n w) (i : Input) :
    Within f g n (w.feed i) := by
  obtain ⟨evs, d⟩ := w.fed_feed i
  obtain ⟨_, _, _, e4, e5, e6⟩ := d.same
  obtain ⟨l, hl, hn⟩ := d.ops
  unfold Within at h ⊢
  have : count f l = 0 := by
    unfold count
    clear hl
    induction l with
    | nil => rfl
    | cons o l ih =>
      rw [List.map_cons, List.sum_cons, b.note o (hn o List.mem_cons_self),
        ih fun o ho => hn o (List.mem_cons_of_mem _ ho)]
  rw [hl, count_append, this, e4, e5, e6]
  exact h

/-- What a socket that is closed counts. -/
theorem Budget.closing (b : Budget f g) (l : Link) : count f l.closing = 0 := by
  unfold Link.closing
  split
  · show f .close + 0 = 0
    rw [b.close]
  · rfl

/-- The parts of a turn keep within the budget. -/
theorem Budget.kept (b : Budget f g) (n : Nat) : Kept (lim := lim) (Within f g n) where
  feed := fun _ i _ _ h => b.fed h i
  mark := fun _ _ _ h => h
  pass := fun _ _ _ h => h
  connect := by
    intro w server hl _ _ h
    unfold Within at h ⊢
    rw [hl] at h
    have := b.connect server (w.state.now + connectLimit) w.state.again w.state.course
    rw [count_append]
    show _ + (f _ + 0) + g (.connecting _) w.state.again w.state.course ≤ _
    omega
  rest := by
    intro w hl ha h
    unfold Within at h ⊢
    rw [ha] at h
    have := b.rest (w.state.now + retryWait) w.state.link w.state.course hl
    rw [count_append]
    show _ + (f _ + 0) + g (.resting _) true w.state.course ≤ _
    rw [b.close]
    omega
  part := by
    intro w _ hl h
    unfold Within at h ⊢
    have := b.part (w.state.play.session.lost.getD "") w.state.link w.state.again w.state.course hl
    rw [count_append, count_append, b.closing]
    show _ + _ + (f _ + 0) + g .gone w.state.again w.state.course ≤ _
    omega
  finish := by
    intro w due hc h
    unfold Within at h ⊢
    rw [hc] at h
    have := b.finish due w.state.link w.state.again
    rw [count_append, count_append, b.closing]
    show _ + _ + (f _ + 0) + g .gone w.state.again .ended ≤ _
    omega
  reread := by
    intro w due hl h
    unfold Within at h ⊢
    rw [hl] at h
    have := b.reread w.state.config.cookiePaths Address.cookieReadLimit
      (w.state.now + connectLimit) due w.state.again w.state.course
    rw [count_append]
    show _ + (f _ + 0) + g (.cookies _) w.state.again w.state.course ≤ _
    omega

/-- A turn keeps within the budget. -/
theorem Budget.step (b : Budget f g) {s : State lim} (h : s.Resting) (t : Nat) (e : Event) :
    Within f g (g s.link s.again s.course) (s.step t e) := by
  by_cases he : s.course = .ended
  · obtain ⟨h1, _, h3⟩ := h.after he t e
    unfold Within
    rw [h1, h3]
    show _ + g s.link s.again s.course ≤ _
    cases e with
    | request r =>
      show f _ + 0 + _ ≤ _
      rw [b.answer]; omega
    | opened =>
      show f _ + 0 + _ ≤ _
      rw [b.close]; omega
    | _ => show 0 + _ ≤ _; omega
  · rw [s.step_eq t e he]
    have k := b.kept (lim := lim) (g s.link s.again s.course)
    refine k.mend (k.expire (k.mend ?_))
    have hw := (h.woken he t e).elapse (t - s.last)
    have h0 : Within f g (g s.link s.again s.course)
        (Turn.elapse { state := s.woken t e } (t - s.last)) := by
      refine k.elapse ?_ _
      obtain ⟨_, _, _, _, _, e6, e7, _, e9⟩ := s.woken_same t e
      unfold Within
      rw [e6, e7, e9]
      exact Nat.le_of_eq (Nat.zero_add _)
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at hw h0
    refine k.handle h0 e ?_ ?_ ?_ ?_ ?_
    · intro r _ h
      unfold Turn.request
      split
      · have := b.fed h (.request r)
        unfold Within at this ⊢
        rw [count_append]
        show _ + (f _ + 0) + _ ≤ _
        rw [b.answer]; exact this
      · unfold Within at h ⊢
        rw [count_append]
        show _ + (f _ + 0) + _ ≤ _
        rw [b.answer]; exact h
    · intro _ h
      unfold Turn.shutdown
      split
      · rename_i hc
        have h1 : Within f g (g s.link s.again s.course)
            { w with state := { w.state with course := .closing (w.state.now + shutdownLimit) } } := by
          unfold Within at h ⊢
          rw [hc] at h
          exact Nat.le_trans (Nat.add_le_add_left (b.shut _ _ _) _) h
        generalize Turn.stops w.state.play.session = l
        generalize ({ w with state := { w.state with
          course := .closing (w.state.now + shutdownLimit) } } : Turn lim) = v at h1
        induction l generalizing v with
        | nil => exact h1
        | cons r l ih => exact ih _ (b.fed h1 _)
      · exact h
    · intro due _ hl h
      unfold Within at h ⊢
      rw [hl] at h
      exact Nat.le_trans (Nat.add_le_add_left (b.opened due due _ _) _) h
    · intro _ h
      unfold Within at h ⊢
      rw [count_append]
      show _ + (f _ + 0) + _ ≤ _
      rw [b.close]; exact h
    · intro due server cookie hl hs h
      have ha := hw.again due (.inr hl)
      have h1 : Within f g (g s.link s.again s.course)
          { w with state := w.state.unlink w.state.link } := h
      obtain ⟨evs, d⟩ := Turn.fed_feed { w with state := w.state.unlink w.state.link }
        (.reconnect cookie)
      have h2 := b.fed h1 (.reconnect cookie)
      obtain ⟨_, _, _, e4, e5, _⟩ := d.same
      unfold Turn.reopen
      generalize Turn.feed { w with state := w.state.unlink w.state.link } _ = v at h2 e4 e5
      unfold Within at h2 ⊢
      replace e5 : v.state.again = true := e5.trans ha
      replace e4 : v.state.link = .cookies due := e4.trans hl
      rw [e4, e5] at h2
      have := b.again server (v.state.now + connectLimit) due v.state.course
      rw [count_append]
      show _ + (f _ + 0) + g (.connecting _) v.state.again v.state.course ≤ _
      rw [e5]
      omega

/-- 1 for a connection. -/
def Op.connects : Op → Nat
  | .connect _ => 1
  | _ => 0

/-- 1 for the loss of the server. -/
def Op.losses : Op → Nat
  | .lost _ => 1
  | _ => 0

/-- 1 for the end. -/
def Op.ends : Op → Nat
  | .ended => 1
  | _ => 0

/-- How many connections may follow. -/
def connectsLeft : Link → Bool → Course → Nat
  | .idle, _, _ => 2
  | .resting _, _, _ | .cookies _, _, _ => 1
  | .connecting _, again, _ | .open _, again, _ => if again then 0 else 1
  | .gone, _, _ => 0

/-- How many losses may follow. -/
def lossesLeft : Link → Bool → Course → Nat
  | .gone, _, _ => 0
  | _, _, _ => 1

/-- How many ends may follow. -/
def endsLeft : Link → Bool → Course → Nat
  | _, _, .ended => 0
  | _, _, _ => 1

/-- At most two connections. -/
theorem budget_connects : Budget Op.connects connectsLeft where
  note := by intro o h; cases o <;> first | rfl | cases h
  answer := fun _ _ => rfl
  close := rfl
  connect := by intro s due a c; cases a <;> simp [Op.connects, connectsLeft]
  rest := by intro due l c h; cases l <;> first | exact Nat.le_refl _ | cases h
  part := fun _ _ _ _ _ => Nat.zero_le _
  finish := fun _ _ _ => Nat.zero_le _
  reread := fun _ _ _ _ _ _ => Nat.le_refl _
  opened := fun _ _ _ _ => Nat.le_refl _
  again := fun _ _ _ _ => Nat.le_refl _
  shut := by intro l a due; cases l <;> exact Nat.le_refl _

/-- At most one loss. -/
theorem budget_losses : Budget Op.losses lossesLeft where
  note := by intro o h; cases o <;> first | rfl | cases h
  answer := fun _ _ => rfl
  close := rfl
  connect := fun _ _ _ _ => Nat.le_refl _
  rest := by intro due l c h; cases l <;> first | exact Nat.le_refl _ | cases h
  part := by intro r l a c h; cases l <;> first | exact Nat.le_refl _ | exact absurd rfl h
  finish := fun _ _ _ => Nat.zero_le _
  reread := fun _ _ _ _ _ _ => Nat.le_refl _
  opened := fun _ _ _ _ => Nat.le_refl _
  again := fun _ _ _ _ => Nat.le_refl _
  shut := by intro l a due; cases l <;> exact Nat.le_refl _

/-- At most one end. -/
theorem budget_ends : Budget Op.ends endsLeft where
  note := by intro o h; cases o <;> first | rfl | cases h
  answer := fun _ _ => rfl
  close := rfl
  connect := by intro s due a c; cases c <;> exact Nat.le_refl _
  rest := by intro due l c h; cases c <;> cases l <;> exact Nat.le_refl _
  part := by intro r l a c h; cases c <;> cases l <;> exact Nat.le_refl _
  finish := by intro due l a; cases l <;> exact Nat.le_refl _
  reread := by intro p n d d' a c; cases c <;> exact Nat.le_refl _
  opened := by intro d d' a c; cases c <;> exact Nat.le_refl _
  again := by intro s d d' c; cases c <;> exact Nat.le_refl _
  shut := by intro l a due; cases l <;> exact Nat.le_refl _

end Counting

/-! ## Answers, inputs and the clock -/

section Record

variable {lim : Limits}

/-- The answer an operation gives, with the stream it is about. -/
def Op.answer? : Op → Option (StreamId × Answer)
  | .answer id a => some (id, a)
  | _ => none

/-- The app's requests among some inputs of the playback machine. -/
def asked (is : List Input) : List Audio.Request := is.filterMap (·.request?)

/-- Silent inputs ask nothing. -/
theorem asked_silent (i : Input) (evs : List Audio.Event) :
    asked (i :: evs.map .silent) = i.request?.toList := by
  have h : asked (evs.map .silent) = [] := by
    unfold asked
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  unfold asked at h ⊢
  rw [List.filterMap_cons, h]
  cases i <;> rfl

/-- The facts about a turn that only add up: the answers given, the requests passed on, the
clock, and where the driver may connect and read. -/
structure Sums (c : Config) (last now : Nat) (as : List (StreamId × Answer))
    (rs : List Audio.Request) (w : Turn lim) : Prop where
  clock : w.state.config = c ∧ w.state.last = last ∧ w.state.now = now
  answers : w.ops.filterMap Op.answer? = as
  requests : asked w.fed = rs
  server : ∀ s, .connect s ∈ w.ops → c.server = .ok s
  files : ∀ p n, .readCookies p n ∈ w.ops → p = c.cookiePaths ∧ n = Address.cookieReadLimit

variable {c : Config} {last now : Nat} {as : List (StreamId × Answer)} {rs : List Audio.Request}

/-- An input adds at most its request. -/
theorem Sums.fed {w : Turn lim} (h : Sums c last now as rs w) (i : Input) :
    Sums c last now as (rs ++ i.request?.toList) (w.feed i) := by
  obtain ⟨evs, d⟩ := w.fed_feed i
  obtain ⟨e1, e2, e3, _⟩ := d.same
  obtain ⟨l, hl, hn⟩ := d.ops
  have quiet : ∀ o : Op, o.isNote = true → o.answer? = none ∧ (∀ s, o ≠ .connect s) ∧
      ∀ p n, o ≠ .readCookies p n := by
    intro o ho; cases o <;> first | (cases ho; done) | exact ⟨rfl, nofun, nofun⟩
  refine ⟨⟨e1.trans h.clock.1, e2.trans h.clock.2.1, e3.trans h.clock.2.2⟩, ?_, ?_, ?_, ?_⟩
  · rw [hl, List.filterMap_append, h.answers,
      List.filterMap_eq_nil_iff.mpr fun o ho => (quiet o (hn o ho)).1, List.append_nil]
  · rw [d.fed]
    unfold asked
    rw [List.filterMap_append]
    exact congr (congrArg _ h.requests) (asked_silent i evs)
  · intro s hs
    rw [hl] at hs
    exact h.server s ((List.mem_append.mp hs).resolve_right fun hm => (quiet _ (hn _ hm)).2.1 s rfl)
  · intro p n hs
    rw [hl] at hs
    exact h.files p n
      ((List.mem_append.mp hs).resolve_right fun hm => (quiet _ (hn _ hm)).2.2 p n rfl)

/-- More operations, none of them an answer, a connection or a reading. -/
theorem Sums.more {w : Turn lim} (h : Sums c last now as rs w) (v : Turn lim) (l : List Op)
    (hc : v.state.config = w.state.config ∧ v.state.last = w.state.last ∧
      v.state.now = w.state.now) (hf : v.fed = w.fed) (ho : v.ops = w.ops ++ l)
    (hl : ∀ o ∈ l, o.answer? = none ∧ (∀ s, o = .connect s → c.server = .ok s) ∧
      ∀ p n, o = .readCookies p n → p = c.cookiePaths ∧ n = Address.cookieReadLimit) :
    Sums c last now as rs v := by
  refine ⟨⟨hc.1.trans h.clock.1, hc.2.1.trans h.clock.2.1, hc.2.2.trans h.clock.2.2⟩, ?_,
    by rw [hf]; exact h.requests, ?_, ?_⟩
  · rw [ho, List.filterMap_append, h.answers,
      List.filterMap_eq_nil_iff.mpr fun o ho => (hl o ho).1, List.append_nil]
  · intro s hs
    rw [ho] at hs
    exact (List.mem_append.mp hs).elim (h.server s) fun hm => (hl _ hm).2.1 s rfl
  · intro p n hs
    rw [ho] at hs
    exact (List.mem_append.mp hs).elim (h.files p n) fun hm => (hl _ hm).2.2 p n rfl

/-- Closing a socket is neither. -/
theorem closing_quiet (l : Link) (x : Op) (hx : x.answer? = none ∧ (∀ s, x ≠ .connect s) ∧
    ∀ p n, x ≠ .readCookies p n) : ∀ o ∈ l.closing ++ [x], o.answer? = none ∧
      (∀ s, o = .connect s → c.server = .ok s) ∧
      ∀ p n, o = .readCookies p n → p = c.cookiePaths ∧ n = Address.cookieReadLimit := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · unfold Link.closing at ho
    split at ho
    · rw [List.mem_singleton.mp ho]; exact ⟨rfl, nofun, nofun⟩
    · cases ho
  · rw [List.mem_singleton.mp ho]
    exact ⟨hx.1, fun s h => absurd h (hx.2.1 s), fun p n h => absurd h (hx.2.2 p n)⟩

/-- The parts of a turn add nothing. -/
theorem kept_sums : Kept (lim := lim) (Sums c last now as rs) where
  feed := by
    intro w i hi _ h
    have := h.fed i
    rw [hi] at this
    simpa using this
  mark := fun _ _ _ h => h.more _ [] ⟨rfl, rfl, rfl⟩ rfl (List.append_nil _).symm nofun
  pass := fun _ _ _ h => h.more _ [] ⟨rfl, rfl, rfl⟩ rfl (List.append_nil _).symm nofun
  connect := by
    intro w server _ _ hs h
    refine h.more _ [.connect server] ⟨rfl, rfl, rfl⟩ rfl rfl fun o ho => ?_
    rw [List.mem_singleton.mp ho]
    exact ⟨rfl, fun s e => by cases e; rw [← h.clock.1]; exact hs, nofun⟩
  rest := by
    intro w _ _ h
    refine h.more _ [.close] ⟨rfl, rfl, rfl⟩ rfl rfl fun o ho => ?_
    rw [List.mem_singleton.mp ho]
    exact ⟨rfl, nofun, nofun⟩
  part := by
    intro w _ _ h
    exact h.more _ (w.state.link.closing ++ [.lost _]) ⟨rfl, rfl, rfl⟩ rfl
      (List.append_assoc _ _ _) (closing_quiet _ _ ⟨rfl, nofun, nofun⟩)
  finish := by
    intro w _ _ h
    exact h.more _ (w.state.link.closing ++ [.ended]) ⟨rfl, rfl, rfl⟩ rfl
      (List.append_assoc _ _ _) (closing_quiet _ _ ⟨rfl, nofun, nofun⟩)
  reread := by
    intro w _ _ h
    refine h.more _ [.readCookies _ _] ⟨rfl, rfl, rfl⟩ rfl rfl fun o ho => ?_
    rw [List.mem_singleton.mp ho]
    exact ⟨rfl, nofun, fun p n e => by cases e; exact ⟨by rw [h.clock.1], rfl⟩⟩

/-- The answer to a request while the session runs: a status for `start`, `query` and `stop`. -/
def Answer.fits (r : Audio.Request) (a : Answer) : Prop :=
  match r with
  | .start _ _ _ | .query _ | .stop _ _ => ∃ s, a = .status s
  | _ => a = .done

/-- The session answers `start`, `query` and `stop`, and nothing else. -/
theorem answer_handle (s : Audio.Session lim) (r : Audio.Request) :
    Answer.fits r (.ofSession (s.handle r).answer) := by
  rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
  · rw [h3]
    cases r with
    | start a b c => exact absurd rfl (h2 a b c)
    | query _ => exact ⟨_, rfl⟩
    | stop _ _ => exact ⟨_, rfl⟩
    | _ => rfl
  · rw [h3]
    rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st, _, _, _, _, _, _, _, h5, _⟩
    · rw [h4]; exact ⟨_, rfl⟩
    · rw [h5]; exact ⟨_, rfl⟩
  · rw [h3]
    show Answer.fits r (.ofSession (e.request _ r).answer)
    cases r with
    | write i b =>
      have : (e.request (s.leaving.contains e.key) (.write i b)).answer = none := by
        simp only [Audio.Session.Entry.request]; split <;> rfl
      rw [this]; rfl
    | start _ _ _ => exact ⟨_, rfl⟩
    | query _ => exact ⟨_, rfl⟩
    | stop _ _ => exact ⟨_, rfl⟩
    | _ => rfl

/-- Serving a stream answers nothing. -/
theorem serve_kept (w : Playback.Step lim) (k : StreamKey) : (w.serve k).answer = w.answer := by
  have pump : ∀ (fuel : Nat) (w : Playback.Step lim),
      (Playback.Step.pump fuel w k).answer = w.answer := by
    intro fuel
    induction fuel with
    | zero => exact fun _ => rfl
    | succ fuel ih =>
      intro w
      rcases Playback.Step.pump_succ fuel w k with ⟨h, _⟩ | ⟨s, ch, p, b, _, _, _, _, _, _, _, h⟩ <;>
        rw [h]
      rw [ih]
      exact (Playback.Step.Quiet.fold Playback.Step.quiet_pass _ _).1.1
  have finish : ∀ w : Playback.Step lim, (w.finish k).answer = w.answer := by
    intro w
    unfold Playback.Step.finish
    repeat' split
    all_goals first | rfl | exact (w.kept_ask _ _ _).1
  unfold Playback.Step.serve
  split
  · rfl
  · split
    · split
      · exact (w.quiet_gone _ _).1.1
      · split
        · exact (w.kept_create _).1
        · rfl
    · split
      · exact (w.kept_ask _ _ _).1
      · rw [finish, pump]; exact (w.kept_control _ _).1
    · rfl

/-- A step of the playback machine answers what the session answers, and only to a request. -/
theorem answer_step (s : Playback.State lim) (i : Input) : (s.step i).answer = match i with
    | .request r => (s.session.handle r).answer
    | _ => none := by
  have hs : ∀ w : Playback.Step lim, w.settle.answer = w.answer := fun w => by
    unfold Playback.Step.settle
    generalize w.state.slots.map Playback.Slot.key = l
    induction l generalizing w with
    | nil => rfl
    | cons k l ih => rw [List.foldl_cons, ih, (serve_kept w k)]
  unfold Playback.State.step
  rw [hs]
  cases i with
  | request r => exact (Playback.Step.Quiet.fold Playback.Step.quiet_order _ _).1.1
  | receive b =>
    simp only [Playback.State.takeIn]
    split
    · rfl
    · exact (Playback.Step.Quiet.fold Playback.Step.quiet_hear _ _).1.1
  | disconnect => exact (Playback.Step.Quiet.fold Playback.Step.quiet_hear _ _).1.1
  | lose r => exact (Playback.Step.quiet_lose _ _).1.1
  | expire k r =>
    simp only [Playback.State.takeIn]
    repeat' split
    all_goals first
      | rfl | exact (Playback.Step.quiet_gone _ _ _).1.1
      | exact (Playback.Step.quiet_forsake _ _ _).1.1
  | reconnect c =>
    simp only [Playback.State.takeIn]
    repeat' split
    all_goals first | rfl | exact (Playback.Step.quiet_lose _ _).1.1
  | silent ev =>
    simp only [Playback.State.takeIn]
    repeat' split
    all_goals rfl
  | measure k =>
    simp only [Playback.State.takeIn]
    repeat' split
    all_goals rfl
  | release k =>
    simp only [Playback.State.takeIn]
    repeat' split
    all_goals rfl

/-- A turn without an answer of the session yet. -/
def Mute (w : Turn lim) : Prop := w.answer = none

/-- An input that is no request gives none. -/
theorem mute_take {w : Turn lim} (h : Mute w) (i : Input) (hi : i.request? = none) :
    Mute (w.take i).1 := by
  show ((w.state.play.step i).answer <|> w.answer) = none
  rw [answer_step, show w.answer = none from h]
  cases i <;> first | rfl | cases hi

/-- The answers of the silent device leave the answer of the session alone. -/
theorem answer_round (evs : List Audio.Event) (w : Turn lim) :
    (w.round evs).1.answer = w.answer := by
  unfold Turn.round
  suffices H : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event),
      (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
        ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1.answer = x.1.answer from
    H evs (w, [])
  intro evs
  induction evs with
  | nil => exact fun _ => rfl
  | cons ev evs ih =>
    intro x
    rw [List.foldl_cons, ih]
    show ((x.1.state.play.step _).answer <|> x.1.answer) = _
    rw [answer_step]; rfl

/-- After an input and its answers the turn has the answer of the session to it. -/
theorem answer_feed {w : Turn lim} (h : Mute w) (i : Input) :
    (w.feed i).answer = match i with
      | .request r => (w.state.play.session.handle r).answer
      | _ => none := by
  unfold Turn.feed
  dsimp only
  rw [answer_round, answer_round]
  show ((w.state.play.step i).answer <|> w.answer) = _
  rw [answer_step, show w.answer = none from h]
  cases i with
  | request r => dsimp only; cases (w.state.play.session.handle r).answer <;> rfl
  | _ => rfl

/-- Time passes: only the clocks move and the silent device speaks. -/
theorem elapse_facts (w : Turn lim) (h : Mute w) (d : Nat) : Mute (w.elapse d) ∧
    (w.elapse d).state.link = w.state.link ∧ (w.elapse d).state.course = w.state.course := by
  unfold Turn.elapse
  dsimp only
  suffices H : ∀ (evs : List Audio.Event) (v : Turn lim), Mute v →
      Mute (evs.foldl (fun w ev => w.feed (.silent ev)) v) ∧
      (evs.foldl (fun w ev => w.feed (.silent ev)) v).state.link = v.state.link ∧
      (evs.foldl (fun w ev => w.feed (.silent ev)) v).state.course = v.state.course from H _ _ h
  intro evs
  induction evs with
  | nil => exact fun v h => ⟨h, rfl, rfl⟩
  | cons ev evs ih =>
    intro v h
    obtain ⟨_, f⟩ := v.fed_feed (.silent ev)
    obtain ⟨h1, h2, h3⟩ := ih (v.feed (.silent ev)) (answer_feed h _)
    exact ⟨h1, h2.trans f.same.2.2.2.1, h3.trans f.same.2.2.2.2.2⟩

/-- What an event makes of the answers `as` and of the requests `rs` for the playback machine:
a request is answered once, and passed on if the session is running; a shutdown gives requests to
stop; anything else neither. -/
def Says (running : Prop) (e : Event) (as : List (StreamId × Answer)) (rs : List Audio.Request) :
    Prop :=
  match e with
  | .request r => (running ∧ ∃ a : Answer, as = [(r.id, a)] ∧ a.fits r ∧ rs = [r]) ∨
      ¬ running ∧ as = [(r.id, .refused shutDown)] ∧ rs = []
  | .shutdown => as = [] ∧ (∀ r ∈ rs, ∃ id drain, r = .stop id drain) ∧ (¬ running → rs = [])
  | _ => as = [] ∧ rs = []

/-- What a turn before the end adds up to, by its event. -/
theorem sums_step {s : State lim} (he : s.course ≠ .ended) (t : Nat) (e : Event) :
    ∃ as rs, Sums s.config t (s.now + (t - s.last)) as rs (s.step t e) ∧
      Says (s.course = .running) e as rs := by
  obtain ⟨e1, e2, e3, _, _, _, _, _, e9⟩ := s.woken_same t e
  have h0 : Sums s.config t (s.now + (t - s.last)) [] []
      (Turn.elapse { state := s.woken t e } (t - s.last)) :=
    kept_sums.elapse (w := { state := s.woken t e }) ⟨⟨e1, e2, e3⟩, rfl, rfl, nofun, nofun⟩ _
  obtain ⟨m, _, hc⟩ := elapse_facts { state := s.woken t e } rfl (t - s.last)
  replace hc := hc.trans e9
  rw [s.step_eq t e he]
  generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0 m hc
  suffices H : ∃ as rs, Sums s.config t (s.now + (t - s.last)) as rs (w.handle e) ∧
      Says (s.course = .running) e as rs by
    obtain ⟨as, rs, h, r⟩ := H
    exact ⟨as, rs, kept_sums.mend (kept_sums.expire (kept_sums.mend h)), r⟩
  by_cases hr : ∃ r, e = .request r
  · obtain ⟨r, rfl⟩ := hr
    simp only [Turn.handle, Turn.request]
    rw [← hc]
    split
    · rename_i hc
      have h := h0.fed (.request r)
      refine ⟨[(r.id, .ofSession (w.feed (.request r)).answer)], [r],
        ⟨h.clock, ?_, h.requests, fun s' hs => ?_, fun p n hs => ?_⟩, ?_⟩
      · show List.filterMap _ (_ ++ [_]) = _
        rw [List.filterMap_append, h.answers]; rfl
      · refine h.server s' ((List.mem_append.mp hs).resolve_right fun hm => ?_)
        cases List.mem_singleton.mp hm
      · refine h.files p n ((List.mem_append.mp hs).resolve_right fun hm => ?_)
        cases List.mem_singleton.mp hm
      · refine .inl ⟨hc, _, rfl, ?_, rfl⟩
        rw [answer_feed m]
        exact answer_handle _ r
    · rename_i hn
      refine ⟨[(r.id, .refused shutDown)], [], ⟨h0.clock, ?_, h0.requests, fun s' hs => ?_, fun p n hs => ?_⟩, ?_⟩
      · show List.filterMap _ (_ ++ [_]) = _
        rw [List.filterMap_append, h0.answers]; rfl
      · refine h0.server s' ((List.mem_append.mp hs).resolve_right fun hm => ?_)
        cases List.mem_singleton.mp hm
      · refine h0.files p n ((List.mem_append.mp hs).resolve_right fun hm => ?_)
        cases List.mem_singleton.mp hm
      · exact .inr ⟨hn, rfl, rfl⟩
  · by_cases hd : e = .shutdown
    · subst hd
      simp only [Turn.handle, Turn.shutdown]
      split
      · rename_i hr
        have h1 : Sums s.config t (s.now + (t - s.last)) [] [] { w with state := { w.state with
            course := .closing (w.state.now + shutdownLimit) } } :=
          h0.more _ [] ⟨rfl, rfl, rfl⟩ rfl (List.append_nil _).symm nofun
        have H : ∀ (l rs : List Audio.Request) (v : Turn lim),
            Sums s.config t (s.now + (t - s.last)) [] rs v →
            Sums s.config t (s.now + (t - s.last)) [] (rs ++ l)
              (l.foldl (fun w r => w.feed (.request r)) v) := by
          intro l
          induction l with
          | nil => intro rs v h; rw [List.append_nil]; exact h
          | cons r l ih =>
            intro rs v h
            have := ih _ _ (h.fed (.request r))
            rwa [List.append_assoc] at this
        refine ⟨[], _, H _ [] _ h1, rfl, ?_, fun h => absurd (hc.symm.trans hr) h⟩
        intro r hr
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact ⟨_, _, rfl⟩
      · exact ⟨[], [], h0, rfl, nofun, fun _ => rfl⟩
    · refine ⟨[], [], kept_sums.handle h0 e (fun r h => absurd ⟨r, h⟩ hr) (fun h => absurd h hd)
        (fun due _ _ h => h.more _ [] ⟨rfl, rfl, rfl⟩ rfl (List.append_nil _).symm nofun)
        (fun _ h => h.more _ [.close] ⟨rfl, rfl, rfl⟩ rfl rfl fun o ho => ?_) ?_, ?_⟩
      · rw [List.mem_singleton.mp ho]; exact ⟨rfl, nofun, nofun⟩
      · intro due server cookie _ hs h
        have h1 := (h.more { w with state := w.state.unlink w.state.link } [] ⟨rfl, rfl, rfl⟩ rfl
          (List.append_nil _).symm nofun).fed (.reconnect cookie)
        refine h1.more _ [.connect server] ⟨rfl, rfl, rfl⟩ rfl rfl fun o ho => ?_
        rw [List.mem_singleton.mp ho]
        exact ⟨rfl, fun s' e' => by cases e'; rw [← h.clock.1]; exact hs, nofun⟩
      · cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd ⟨_, rfl⟩ hr | exact absurd rfl hd

end Record

/-! ## The bytes for the socket -/

section Bytes

variable {lim : Limits}

/-- The account of the bytes in a turn: `pre` are the inputs before the turn, `x` is what the
socket has taken. Before the socket is open everything said waits; then what was taken and what
waits are what was said. -/
structure Account (p : Playback.State lim) (hello : List UInt8) (pre : List Input) (x : List UInt8)
    (w : Turn lim) : Prop where
  play : w.state.play = runs p (pre ++ w.fed)
  before : (w.state.link = .idle ∨ ∃ due, w.state.link = .connecting due) →
    x = [] ∧ w.state.unsent = said p hello (pre ++ w.fed)
  after : w.state.link.isOpen = true → x ++ w.state.unsent = said p hello (pre ++ w.fed)

variable {p : Playback.State lim} {hello : List UInt8} {pre : List Input} {x : List UInt8}

/-- An input that is no new connection keeps the account. -/
theorem Account.fed {w v : Turn lim} {is : List Input} (a : Account p hello pre x w)
    (f : Fed w v is) (hc : ∀ c, .reconnect c ∉ is) : Account p hello pre x v := by
  obtain ⟨_, _, _, e4, _⟩ := f.same
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [f.play, f.fed, a.play, ← List.append_assoc]; exact (runs_append _ _ _).symm
  · rw [e4] at h
    obtain ⟨h1, h2⟩ := a.before h
    refine ⟨h1, ?_⟩
    rw [f.fed, ← List.append_assoc]
    exact f.sent p hello _ a.play hc [] h2
  · rw [e4] at h
    rw [f.fed, ← List.append_assoc]
    exact f.sent p hello _ a.play hc x (a.after h)

/-- The answers of the silent device are no new connections. -/
theorem silent_no_reconnect (evs : List Audio.Event) (c : Request.Cookie) :
    Input.reconnect c ∉ evs.map .silent := fun h => by
  obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h

/-- The same account for the same inputs, bytes and streams. -/
theorem Account.same {w v : Turn lim} (a : Account p hello pre x w) (h1 : v.fed = w.fed)
    (h2 : v.state.play = w.state.play) (h3 : v.state.link.isOpen = true → w.state.link.isOpen = true)
    (h4 : (v.state.link = .idle ∨ ∃ due, v.state.link = .connecting due) →
      w.state.link = .idle ∨ ∃ due, w.state.link = .connecting due)
    (h5 : v.state.link ≠ .gone → (∀ due, v.state.link ≠ .resting due) →
      v.state.unsent = w.state.unsent) : Account p hello pre x v := by
  refine ⟨by rw [h1, h2]; exact a.play, fun h => ?_, fun h => ?_⟩
  · have : v.state.unsent = w.state.unsent := h5 (by rintro e; rw [e] at h; rcases h with h | ⟨_, h⟩ <;> cases h)
      (by rintro _ e; rw [e] at h; rcases h with h | ⟨_, h⟩ <;> cases h)
    rw [h1, this]; exact a.before (h4 h)
  · have : v.state.unsent = w.state.unsent := h5 (by rintro e; rw [e] at h; cases h)
      (by rintro _ e; rw [e] at h; cases h)
    rw [h1, this]; exact a.after (h3 h)

/-- The parts of a turn keep the account. -/
theorem kept_account : Kept (Account p hello pre x) where
  feed := by
    intro w i _ hc h
    obtain ⟨evs, f⟩ := w.fed_feed i
    refine h.fed f fun c hm => ?_
    rcases List.mem_cons.mp hm with e | hm
    · exact hc c e.symm
    · exact silent_no_reconnect evs c hm
  mark := fun _ _ _ h => ⟨h.play, h.before, h.after⟩
  pass := fun _ _ _ h => ⟨h.play, h.before, h.after⟩
  connect := fun w _ hl _ _ h => h.same rfl rfl nofun (fun _ => .inl hl) (fun _ _ => rfl)
  rest := fun w _ _ h => h.same rfl rfl nofun (by rintro (h | ⟨_, h⟩) <;> cases h)
    (fun _ hn => absurd rfl (hn _))
  part := fun w _ _ h => h.same rfl rfl nofun (by rintro (h | ⟨_, h⟩) <;> cases h)
    (fun hn => absurd rfl hn)
  finish := fun w _ _ h => h.same rfl rfl nofun (by rintro (h | ⟨_, h⟩) <;> cases h)
    (fun hn => absurd rfl hn)
  reread := fun w _ _ h => h.same rfl rfl nofun (by rintro (h | ⟨_, h⟩) <;> cases h)
    (fun _ _ => rfl)

/-- The parts of a turn that belong to no event open no socket. -/
theorem kept_shut : Kept (lim := lim) (fun w => w.state.link.isOpen = false) where
  feed := fun w i _ _ h => by
    obtain ⟨_, f⟩ := w.fed_feed i
    show (w.feed i).state.link.isOpen = false
    rw [f.same.2.2.2.1]; exact h
  mark := fun _ _ _ h => h
  pass := fun _ _ _ h => h
  connect := fun _ _ _ _ _ _ => rfl
  rest := fun _ _ _ _ => rfl
  part := fun _ _ _ _ => rfl
  finish := fun _ _ _ _ => rfl
  reread := fun _ _ _ _ => rfl

/-- What a request keeps, many requests keep. -/
theorem feeds_requests {P : Turn lim → Prop} (hP : ∀ w r, P w → P (w.feed (.request r)))
    (l : List Audio.Request) {w : Turn lim} (h : P w) :
    P (l.foldl (fun w r => w.feed (.request r)) w) := by
  induction l generalizing w with
  | nil => exact h
  | cons r l ih => exact ih (hP _ r h)

/-- A request of the app before and after the shutdown. -/
theorem request_eq (w : Turn lim) (r : Audio.Request) :
    (∃ a, w.request r = { w.feed (.request r) with
      ops := (w.feed (.request r)).ops ++ [.answer r.id a] }) ∨
    ∃ a, w.request r = { w with ops := w.ops ++ [.answer r.id a] } := by
  unfold Turn.request
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- Only `opened` opens the socket. -/
theorem open_step {s : State lim} (h : s.Resting) (t : Nat) (e : Event)
    (hl : s.link.isOpen = false) (ho : (s.step t e).state.link.isOpen = true) : e = .opened := by
  refine Classical.byContradiction fun he => ?_
  suffices H : (s.step t e).state.link.isOpen = false by rw [H] at ho; cases ho
  by_cases hc : s.course = .ended
  · rw [(h.after hc t e).1]; exact hl
  · rw [s.step_eq t e hc]
    refine kept_shut.mend (kept_shut.expire (kept_shut.mend ?_))
    have h0 := kept_shut.elapse (w := { state := s.woken t e }) (by
      show (s.woken t e).link.isOpen = false
      rw [(s.woken_same t e).2.2.2.2.2.1]; exact hl) (t - s.last)
    have req : ∀ (w : Turn lim) (r : Audio.Request), w.state.link.isOpen = false →
        (w.feed (.request r)).state.link.isOpen = false := fun w r h => by
      obtain ⟨_, f⟩ := w.fed_feed (.request r)
      rw [f.same.2.2.2.1]; exact h
    refine kept_shut.handle h0 e (fun r _ h => ?_) (fun _ h => ?_) (fun _ h => absurd h he)
      (fun h => absurd h he) (fun _ _ _ _ _ _ => rfl)
    · generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h
      rcases request_eq w r with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e]
      · exact req _ r h
      · exact h
    · unfold Turn.shutdown
      split
      · exact feeds_requests (P := fun w => w.state.link.isOpen = false) req _ h
      · exact h

/-- What holds of the bytes between two turns. -/
structure Booked (p : Playback.State lim) (hello : List UInt8) (h : History lim) : Prop where
  play : h.state.play = runs p h.fed
  before : (h.state.link = .idle ∨ ∃ due, h.state.link = .connecting due) →
    h.state.unsent = said p hello h.fed
  after : h.state.link.isOpen = true → h.written ++ h.state.unsent = said p hello h.fed
  shut : h.state.link.isOpen = false → h.written = []

/-- A turn keeps the books. -/
theorem Booked.step {h : History lim} (b : Booked p hello h) (r : h.state.Resting) (t : Nat)
    (e : Event) : Booked p hello (h.step t e) := by
  have written : (h.step t e).state.link.isOpen = false → (h.step t e).written = [] := fun hl => by
    unfold History.step at hl ⊢
    dsimp only at hl ⊢
    rw [hl]; rfl
  by_cases hc : h.state.course = .ended
  · obtain ⟨h1, h2, _⟩ := r.after hc t e
    have hl := (r.calm.over hc).1
    have hl' : (h.step t e).state.link = .gone := by
      show (h.state.step t e).state.link = _; rw [h1]; exact hl
    refine ⟨?_, fun h => ?_, fun h => ?_, written⟩
    · show (h.state.step t e).state.play = runs p (h.fed ++ (h.state.step t e).fed)
      rw [h1, h2, List.append_nil]; exact b.play
    · rw [hl'] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    · rw [hl'] at h; cases h
  · -- `x` is what the socket has taken by now.
    let x : List UInt8 := if h.state.link.isOpen then h.written ++ h.state.unsent.take e.written
      else []
    obtain ⟨_, _, _, e4, _, e6, _⟩ := h.state.woken_same t e
    have hw : h.state.link.isOpen = false → h.state.woken t e = h.state.clock t := fun hl => by
      unfold State.woken State.wrote
      exact ite_eq_left (.inl hl)
    have a0 : Account p hello h.fed x { state := h.state.woken t e } := by
      refine ⟨?_, fun hl => ?_, fun hl => ?_⟩
      · show (h.state.woken t e).play = runs p (h.fed ++ [])
        rw [e4, List.append_nil]; exact b.play
      · replace hl : h.state.link = .idle ∨ ∃ due, h.state.link = .connecting due := e6 ▸ hl
        have ho : h.state.link.isOpen = false := by rcases hl with hl | ⟨_, hl⟩ <;> rw [hl] <;> rfl
        refine ⟨by show (if _ then _ else _) = _; rw [ho]; rfl, ?_⟩
        show (h.state.woken t e).unsent = said p hello (h.fed ++ [])
        rw [hw ho, List.append_nil]; exact b.before hl
      · replace hl : h.state.link.isOpen = true := e6 ▸ hl
        show (if _ then _ else _) ++ (h.state.woken t e).unsent = said p hello (h.fed ++ [])
        rw [hl, ite_eq_left rfl, List.append_nil, List.append_assoc]
        have : (h.state.woken t e).unsent = h.state.unsent.drop e.written :=
          (h.state.clock t).unsent_wrote e.written hl
        rw [this, List.take_append_drop]
        exact b.after hl
    have a1 := kept_account.elapse a0 (t - h.state.last)
    have hlink := (elapse_facts { state := h.state.woken t e } rfl (t - h.state.last)).2.1
    replace hlink := hlink.trans e6
    have a : Account p hello h.fed x (h.state.step t e) := by
      rw [h.state.step_eq t e hc]
      refine kept_account.mend (kept_account.expire (kept_account.mend ?_))
      generalize Turn.elapse { state := h.state.woken t e } (t - h.state.last) = w at a1 hlink
      have req : ∀ (w : Turn lim) (r : Audio.Request), Account p hello h.fed x w →
          Account p hello h.fed x (w.feed (.request r)) := fun w r a => by
        obtain ⟨evs, f⟩ := w.fed_feed (.request r)
        refine a.fed f fun c hm => ?_
        rcases List.mem_cons.mp hm with e | hm
        · cases e
        · exact silent_no_reconnect evs c hm
      refine kept_account.handle a1 e (fun r _ a => ?_) (fun _ a => ?_) (fun due _ hl a => ?_)
        (fun _ a => ⟨a.play, a.before, a.after⟩) (fun due server cookie hl _ a => ?_)
      · rcases request_eq w r with ⟨b, e⟩ | ⟨b, e⟩ <;> rw [e]
        · have := req _ r a
          exact ⟨this.play, this.before, this.after⟩
        · exact ⟨a.play, a.before, a.after⟩
      · unfold Turn.shutdown
        split
        · exact feeds_requests req _ (w := { w with state := { w.state with
            course := .closing (w.state.now + shutdownLimit) } }) ⟨a.play, a.before, a.after⟩
        · exact a
      · obtain ⟨h1, h2⟩ := a.before (.inr ⟨due, hl⟩)
        refine ⟨a.play, (by rintro (h | ⟨_, h⟩) <;> cases h), fun _ => ?_⟩
        rw [h1]; exact h2
      · have hx : x = [] := by
          show (if _ then _ else _) = _
          rw [← hlink, hl]; rfl
        -- The new connection says nothing that was meant for the old one.
        let u : Turn lim := { w with state := w.state.unlink w.state.link }
        obtain ⟨evs, f⟩ := u.fed_answers (.reconnect cookie)
        have hp : (u.take (.reconnect cookie)).1.state.play =
            runs p (h.fed ++ (w.fed ++ [.reconnect cookie])) := by
          rw [← List.append_assoc, runs_append, ← a.play]; rfl
        have hs : (u.take (.reconnect cookie)).1.state.unsent =
            said p hello (h.fed ++ (w.fed ++ [.reconnect cookie])) := by
          rw [← List.append_assoc, said_snoc, ← a.play]
          exact u.state.unsent_push _
        have hf : (u.feed (.reconnect cookie)).fed =
            w.fed ++ [.reconnect cookie] ++ evs.map .silent := f.fed
        have h1 := f.sent p hello _ hp (silent_no_reconnect evs) [] hs
        have h2 : (u.feed (.reconnect cookie)).state.play =
            runs p (h.fed ++ (u.feed (.reconnect cookie)).fed) := by
          rw [f.play, hp, hf, ← runs_append]; simp only [List.append_assoc]
        rw [List.append_assoc, ← hf] at h1
        unfold Turn.reopen
        dsimp only
        change Account p hello h.fed x { u.feed (.reconnect cookie) with
          state := { (u.feed (.reconnect cookie)).state with
            link := .connecting ((u.feed (.reconnect cookie)).state.now + connectLimit) }
          ops := (u.feed (.reconnect cookie)).ops ++ [.connect server] }
        generalize u.feed (.reconnect cookie) = v at h1 h2
        exact ⟨h2, fun _ => ⟨hx, h1⟩, nofun⟩
    refine ⟨?_, ?_, fun hl => ?_, written⟩
    · exact a.play
    · exact fun hl => (a.before hl).2
    · have e1 : (h.step t e).written = x := by
        show (if (h.state.step t e).state.link.isOpen then _ else _) = if _ then _ else _
        rw [show (h.state.step t e).state.link.isOpen = true from hl, ite_eq_left rfl]
        split
        · rfl
        · rename_i hn
          have hn : h.state.link.isOpen = false := by simpa using hn
          rw [open_step r t e hn hl, b.shut hn]; rfl
      rw [e1]; exact a.after hl

end Bytes

/-! ## The shutdown -/

section Closing

variable {lim : Limits}

/-- The session is shutting down with this deadline, or has ended. -/
def Bound (due : Nat) (w : Turn lim) : Prop :=
  w.state.course = .closing due ∨ w.state.course = .ended

/-- An input leaves the course alone. -/
theorem course_feed (w : Turn lim) (i : Input) : (w.feed i).state.course = w.state.course := by
  obtain ⟨_, f⟩ := w.fed_feed i
  exact f.same.2.2.2.2.2

/-- The parts of a turn keep the deadline or reach the end. -/
theorem kept_bound (due : Nat) : Kept (lim := lim) (Bound due) where
  feed := fun w i _ _ h => by unfold Bound; rw [course_feed]; exact h
  mark := fun _ _ _ h => h
  pass := fun _ _ _ h => h
  connect := fun _ _ _ _ _ h => h
  rest := fun _ _ _ h => h
  part := fun _ _ _ h => h
  finish := fun _ _ _ _ => .inr rfl
  reread := fun _ _ _ h => h

/-- A turn while the session shuts down. -/
theorem bound_step {s : State lim} (r : s.Resting) {due : Nat}
    (h : s.course = .closing due ∨ s.course = .ended) (t : Nat) (e : Event) :
    Bound due (s.step t e) := by
  by_cases hc : s.course = .ended
  · unfold Bound; rw [(r.after hc t e).1]; exact .inr hc
  · rw [s.step_eq t e hc]
    have k := kept_bound (lim := lim) due
    refine k.mend (k.expire (k.mend ?_))
    have h0 := k.elapse (w := { state := s.woken t e })
      (by unfold Bound; rw [(s.woken_same t e).2.2.2.2.2.2.2.2]; exact h) (t - s.last)
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0
    have req : ∀ (w : Turn lim) (r : Audio.Request), Bound due w → Bound due (w.feed (.request r)) :=
      fun w r h => by unfold Bound; rw [course_feed]; exact h
    refine k.handle h0 e (fun r _ h => ?_) (fun _ h => ?_) (fun _ _ _ h => h) (fun _ h => h)
      (fun due' server cookie _ _ h => ?_)
    · rcases request_eq w r with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e]
      · exact req _ r h
      · exact h
    · unfold Turn.shutdown
      split
      · rename_i hr
        rcases h with h | h <;> rw [hr] at h <;> cases h
      · exact h
    · show (Turn.feed _ _).state.course = _ ∨ (Turn.feed _ _).state.course = _
      rw [course_feed]; exact h

/-- The turn of the shutdown sets the deadline. -/
theorem bound_shutdown {s : State lim} (h : s.course = .running) (t : Nat) :
    Bound (s.now + (t - s.last) + shutdownLimit) (s.step t .shutdown) := by
  rw [s.step_eq t _ (by rw [h]; nofun)]
  have k := kept_bound (lim := lim) (s.now + (t - s.last) + shutdownLimit)
  refine k.mend (k.expire (k.mend ?_))
  obtain ⟨_, _, h3⟩ := elapse_facts { state := s.woken t .shutdown } rfl (t - s.last)
  have hn : (Turn.elapse { state := s.woken t .shutdown } (t - s.last)).state.now =
      s.now + (t - s.last) :=
    ((kept_sums (c := s.config) (last := t) (now := s.now + (t - s.last)) (as := [])
      (rs := [])).elapse (w := { state := s.woken t .shutdown })
      ⟨⟨(s.woken_same t .shutdown).1, (s.woken_same t .shutdown).2.1,
        (s.woken_same t .shutdown).2.2.1⟩, rfl, rfl, nofun, nofun⟩ _).clock.2.2
  replace h3 := h3.trans ((s.woken_same t .shutdown).2.2.2.2.2.2.2.2.trans h)
  generalize Turn.elapse { state := s.woken t .shutdown } (t - s.last) = w at h3 hn
  simp only [Turn.handle, Turn.shutdown, h3, hn]
  refine feeds_requests (P := Bound _) (fun w r h => ?_) _ (.inl rfl)
  unfold Bound; rw [course_feed]; exact h

/-- The clock of the machine after a turn. -/
theorem clock_step {s : State lim} (r : s.Resting) (t : Nat) (e : Event) :
    (s.step t e).state.config = s.config ∧ (s.step t e).state.last = t ∧
      (s.step t e).state.now = s.now + (t - s.last) := by
  by_cases hc : s.course = .ended
  · rw [(r.after hc t e).1]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, h, _⟩ := sums_step hc t e; exact h.clock

/-- The least of some numbers is there and is at most each of them. -/
theorem min_le {l : List Nat} {n : Nat} (h : n ∈ l) : ∃ m, l.min? = some m ∧ m ≤ n ∧ m ∈ l := by
  cases hm : l.min? with
  | none => rw [List.min?_eq_none_iff.mp hm] at h; cases h
  | some m =>
    obtain ⟨h1, h2⟩ := List.min?_eq_some_iff.mp hm
    exact ⟨m, rfl, h2 n h, h1⟩

/-- Every deadline between two turns is in the future. -/
theorem State.Resting.future {s : State lim} (r : s.Resting) : ∀ d ∈ s.deadlines, s.now < d := by
  intro d hd
  unfold State.deadlines at hd
  rw [List.append_assoc] at hd
  rcases List.mem_append.mp hd with hd | hd
  rotate_left
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨x, hx, hd⟩ := List.mem_filterMap.mp hd
      exact r.ahead.watch.1 x hx d hd
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact r.ahead.watch.2 x hx
  · simp only [List.filterMap_cons, List.filterMap_nil, id] at hd
    have : s.linkDue = some d ∨ s.writeDue = some d ∨ s.endDue = some d ∨ s.tickDue = some d := by
      obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp (show d ∈
        [s.linkDue, s.writeDue, s.endDue, s.tickDue].filterMap id from by
          simpa only [List.filterMap_cons, List.filterMap_nil, id] using hd)
      have he : o = some d := he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact .inl he
      · exact .inr (.inl he)
      · exact .inr (.inr (.inl he))
      · exact .inr (.inr (.inr he))
    rcases this with h | h | h | h
    · exact r.ahead.link d h
    · exact r.ahead.write d h
    · unfold State.endDue at h
      split at h
      · cases h; exact (r.calm.busy _ ‹_›).2
      · cases h
    · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))

/-- What the plan waits for: the first deadline, and it is in the future. -/
theorem State.Resting.wait {s : State lim} (r : s.Resting) {w : Nat} (h : s.plan.wait = some w) :
    0 < w := by
  unfold State.plan at h
  split at h
  · cases h
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have := r.future m (List.min?_mem hm)
    omega

/-- While the session shuts down the driver is told to wait, and not beyond the deadline. -/
theorem State.Resting.closing {s : State lim} (r : s.Resting) {due : Nat}
    (h : s.course = .closing due) : s.now < due ∧ ∃ w, s.plan.wait = some w ∧ s.now + w ≤ due := by
  refine ⟨(r.calm.busy due h).2, ?_⟩
  have hm : due ∈ s.deadlines := by
    unfold State.deadlines
    refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_filterMap.mpr ⟨s.endDue, by simp, ?_⟩))
    unfold State.endDue; rw [h]; rfl
  obtain ⟨m, h1, h2, h3⟩ := min_le hm
  have := r.future m h3
  refine ⟨m - s.now, ?_, by omega⟩
  unfold State.plan; rw [h]; simp only [h1]; rfl

end Closing

/-! ## Rest -/

section Rest

variable {lim : Limits}

/-- The silent device has exactly the open streams that the server has not, at their rates. -/
def Fits (s : State lim) : Prop := ∀ k,
  (s.device.find k).map (·.rate) =
    if s.play.holds k then none else Audio.Null.openRate s.play.session k

/-- Nothing plays and nothing is outstanding: every stream is paused, has ended, is on the
server, or has no frame queued and no gap to be counted; if there is a connection, the handshake
is over, all is written, no answer is missing and no queued sound waits for more or for its first
credit. -/
structure State.Still (s : State lim) : Prop where
  running : s.course = .running
  streams : ∀ e ∈ s.play.session.entries,
    e.stream.paused = true ∨ e.stream.isClosed = true ∨ s.play.holds e.key = true ∨
      e.stream.wantsTick = false
  link : s.link = .idle ∨ s.link = .gone ∨
    s.link.isOpen = true ∧ s.play.client.phase.isReady = true ∧ s.unsentSize = 0
  answered : s.awaited = []
  silent : s.play.waiting = []

/-- Then no line of the silent device wants time. -/
theorem State.Still.lines {s : State lim} (h : s.Still) (f : Fits s) :
    ∀ l ∈ s.device.lines, Audio.Null.wants s.play.session l.key = false := by
  intro l hl
  cases hw : Audio.Null.wants s.play.session l.key with
  | false => rfl
  | true =>
    obtain ⟨e, he, hk, ht⟩ := Audio.Null.Rig.wants_iff.mp hw
    have hs := Audio.Stream.serving_of_wantsTime (Audio.Stream.wantsTime_of_wantsTick ht)
    unfold Audio.Stream.serving at hs
    have h1 := f l.key
    rw [Audio.Null.Device.find_of_mem hl] at h1
    rcases h.streams e he with hp | hc | hh | hn
    · rw [hp] at hs; simp at hs
    · rw [hc] at hs; simp at hs
    · rw [← hk, ite_eq_left hh] at h1; cases h1
    · rw [hn] at ht; cases ht

/-- Then no deadline runs. -/
theorem State.Still.due {s : State lim} (h : s.Still) (r : s.Resting) :
    s.linkDue = none ∧ s.writeDue = none ∧ s.watch = [] ∧ s.alarms = [] := by
  have hc : s.course ≠ .ended := by rw [h.running]; nofun
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold State.linkDue
    rcases h.link with h | h | ⟨h, h', _⟩
    · rw [h]
    · rw [h]
    · cases hk : s.link <;> rw [hk] at h <;> first | exact ite_eq_left h' | cases h
  · unfold State.writeDue
    refine ite_eq_right fun ⟨a, b⟩ => ?_
    rcases h.link with h | h | ⟨_, _, h⟩
    · rw [h] at a; cases a
    · rw [h] at a; cases a
    · exact b h
  · have := ((r.whole hc).watched hc).1
    rw [show State.awaited _ = [] from h.answered] at this
    exact List.map_eq_nil_iff.mp this
  · have := ((r.whole hc).watched hc).2
    rw [show Playback.State.waiting _ = [] from h.silent] at this
    exact List.map_eq_nil_iff.mp this

/-- Time passes for a machine that is still: only the clock moves. -/
theorem State.Still.tick {s : State lim} (h : s.Still) (r : s.Resting) (f : Fits s) (t : Nat) :
    (s.step t .tick).state = s.clock t ∧ (s.step t .tick).ops = [] ∧
      (s.step t .tick).fed = [] := by
  have hc : s.course ≠ .ended := by rw [h.running]; nofun
  have hl := h.lines f
  obtain ⟨h1, h2, hw, ha⟩ := h.due r
  have e0 : s.woken t .tick = s.clock t := by
    unfold State.woken State.wrote
    exact ite_eq_left (.inr (.inl rfl))
  have e1 : Turn.elapse { state := s.clock t } (t - s.last) = { state := s.clock t } := by
    have h1 : s.device.demands lim.audioQueue (Audio.Null.wants s.play.session) (t - s.last) = [] := by
      unfold Audio.Null.Device.demands
      rw [List.filterMap_eq_nil_iff]
      intro l hm; simp [Audio.Null.Device.demandOf, hl l hm]
    have h2 : s.device.advance (Audio.Null.wants s.play.session) (t - s.last) = s.device := by
      unfold Audio.Null.Device.advance
      have : (s.device.lines.map fun l =>
          if Audio.Null.wants s.play.session l.key then l.advance (t - s.last) else l) =
          s.device.lines :=
        (List.map_congr_left fun l hm => by rw [hl l hm]; rfl).trans (List.map_id _)
      simp only [this]
    unfold Turn.elapse
    show List.foldl _ ({ state := { s.clock t with
      device := s.device.advance (Audio.Null.wants s.play.session) (t - s.last) } } : Turn lim)
        (s.device.demands lim.audioQueue (Audio.Null.wants s.play.session) (t - s.last)) = _
    rw [h1, h2]; rfl
  have c : (s.clock t).Calm := by
    obtain ⟨c1, c2, c3, c4, c5, _, c7⟩ := r.calm
    refine ⟨c1, c2, c3, c4, c5, fun due hd => ?_, c7⟩
    cases h.running.symm.trans hd
  have e2 : Turn.expire { state := s.clock t } = { state := s.clock t } := by
    have e3 : Turn.expireRequests { state := s.clock t } = { state := s.clock t } := by
      unfold Turn.expireRequests
      show List.foldl _ ({ state := { s.clock t with watch := s.watch.map _ } } : Turn lim)
        (s.watch.filter _) = _
      rw [hw]
      show ({ state := { s.clock t with watch := [] } } : Turn lim) = _
      rw [← hw]; rfl
    have e4 : Turn.expireAlarms { state := s.clock t } = { state := s.clock t } := by
      unfold Turn.expireAlarms
      show List.foldl _ ({ state := { s.clock t with alarms := s.alarms.filter _ } } : Turn lim)
        (s.alarms.filter _) = _
      rw [ha]
      show ({ state := { s.clock t with alarms := [] } } : Turn lim) = _
      rw [← ha]; rfl
    unfold Turn.expire
    rw [e3, e4]
    replace h1 : (s.clock t).linkDue = none := h1
    replace h2 : (s.clock t).writeDue = none := h2
    unfold Turn.expireLink
    simp only [h1, h2, Option.any_none, Bool.false_eq_true, ↓reduceIte]
  rw [s.step_eq t _ hc, e0, e1]
  show (Turn.mend (Turn.expire (Turn.mend { state := s.clock t }))).state = _ ∧
    (Turn.mend (Turn.expire (Turn.mend { state := s.clock t }))).ops = _ ∧
    (Turn.mend (Turn.expire (Turn.mend { state := s.clock t }))).fed = _
  rw [Turn.mend_calm (w := { state := s.clock t }) c, e2,
    Turn.mend_calm (w := { state := s.clock t }) c]
  exact ⟨rfl, rfl, rfl⟩

/-- A machine that is still waits for the server to say something, and for nothing else. -/
theorem State.Still.plan {s : State lim} (h : s.Still) (r : s.Resting) (f : Fits s) :
    s.plan = { read := s.link.isOpen } := by
  have hc : s.course ≠ .ended := by rw [h.running]; nofun
  obtain ⟨h1, h2, hw, ha⟩ := h.due r
  have hu : s.link.isOpen = true → s.unsentSize = 0 := by
    intro a
    rcases h.link with h | h | ⟨_, _, h⟩
    · rw [h] at a; cases a
    · rw [h] at a; cases a
    · exact h
  have h3 : s.tickDue = none := by
    unfold State.tickDue Audio.Null.Device.nextTick
    have : (s.device.lines.filter fun l => Audio.Null.wants s.play.session l.key) = [] :=
      List.filter_eq_nil_iff.mpr fun l hl => by rw [h.lines f l hl]; nofun
    rw [this]; rfl
  have h4 : s.endDue = none := by unfold State.endDue; rw [h.running]
  have hd : s.deadlines = [] := by
    unfold State.deadlines; rw [h1, h2, h3, h4, hw, ha]; rfl
  unfold State.plan
  rw [h.running, hd]
  cases ho : s.link.isOpen with
  | false => rfl
  | true => simp [hu ho]

end Rest

/-! ## The silent device has the streams that the server has not -/

section Falling

open Playback (Slot Channel Step Held find put drop)

variable {lim : Limits}

/-- One session comes from another by events of a device alone. -/
def Hears (a b : Audio.Session lim) : Prop :=
  ∃ evs : List Audio.Event, b = evs.foldl (fun s ev => (s.event ev).session) a

/-- Nothing. -/
theorem Hears.refl (a : Audio.Session lim) : Hears a a := ⟨[], rfl⟩

/-- One event more. -/
theorem Hears.more {a b : Audio.Session lim} (h : Hears a b) (ev : Audio.Event) :
    Hears a (b.event ev).session := by
  obtain ⟨evs, rfl⟩ := h
  exact ⟨evs ++ [ev], by rw [List.foldl_append]; rfl⟩

/-- One after the other. -/
theorem Hears.trans {a b c : Audio.Session lim} (h : Hears a b) (g : Hears b c) : Hears a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x ++ y, by rw [List.foldl_append]⟩

/-- The rate that belongs on the silent device for a stream. -/
def Proper (l : List Slot) (s : Audio.Session lim) (k : StreamKey) (r : Option Nat) : Prop :=
  (Held k l → r = none) ∧ (¬ Held k l → r = Audio.Null.openRate s k)

/-- Within a step of the playback machine: what the silent device has been told, starting from
the rates `d`, fits, and the session only heard events since `a`. -/
structure Fitting (d : StreamKey → Option Nat) (a : Audio.Session lim) (w : Step lim) : Prop where
  keys : (w.state.slots.map Slot.key).Nodup
  rate : ∀ k, Proper w.state.slots w.state.session k
    (w.silent.foldl (Audio.Null.Device.rateAfter k) (d k))
  heard : Hears a w.state.session

variable {d : StreamKey → Option Nat} {a : Audio.Session lim} {w : Step lim}

/-- The same streams on the server, the same session, the same orders. -/
theorem Fitting.same {v : Step lim} (f : Fitting d a w) (h1 : (v.state.slots.map Slot.key).Nodup)
    (h2 : ∀ k, Held k v.state.slots ↔ Held k w.state.slots)
    (h3 : v.state.session = w.state.session) (h4 : v.silent = w.silent) : Fitting d a v := by
  refine ⟨h1, fun k => ?_, by rw [h3]; exact f.heard⟩
  rw [h3, h4]
  exact ⟨fun h => (f.rate k).1 ((h2 k).mp h), fun h => (f.rate k).2 fun h' => h ((h2 k).mpr h')⟩

/-- A slot put in the place of one with the same key, forsaken or not as that. -/
theorem held_put_iff {l : List Slot} (hn : (l.map Slot.key).Nodup) {x y : Slot} (hx : x ∈ l)
    (hk : y.key = x.key) (hf : y.forsaken = x.forsaken) (k : StreamKey) :
    Held k (put l y) ↔ Held k l := by
  refine ⟨?_, Playback.held_put hn hx hk hf⟩
  rintro ⟨z, hz, h1, h2⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
  split at h1 <;> rename_i he
  · rw [ite_eq_left he] at h2
    exact ⟨x, hx, hk ▸ h1, hf ▸ h2⟩
  · rw [ite_eq_right he] at h2
    exact ⟨u, hu, h1, h2⟩

/-- Such a slot changes nothing. -/
theorem Fitting.slot (f : Fitting d a w) {x y : Slot} (hx : x ∈ w.state.slots)
    (hk : y.key = x.key) (hf : y.forsaken = x.forsaken) :
    Fitting d a (w.withSlots (put w.state.slots y)) :=
  f.same (Playback.Step.nodup_put f.keys y) (held_put_iff f.keys hx hk hf) rfl rfl

/-- Orders about a stream on the server go to its slot. -/
theorem passes_held {j : StreamKey} (l : List Audio.Action) (h : ∀ x ∈ l, x.key = j) (w : Step lim)
    (hn : (w.state.slots.map Slot.key).Nodup) (hj : Held j w.state.slots) :
    let v := l.foldl Step.pass w
    v.silent = w.silent ∧ v.state.session = w.state.session ∧
      (v.state.slots.map Slot.key).Nodup ∧ ∀ k, Held k v.state.slots ↔ Held k w.state.slots := by
  induction l generalizing w with
  | nil => exact ⟨rfl, rfl, hn, fun _ => .rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy, hk, hf⟩ := hj
    have hs : ∃ s, find w.state.slots x.key = some s ∧ s = y := by
      cases hc : find w.state.slots x.key with
      | none => exact absurd (hk.trans (h x List.mem_cons_self).symm) (Playback.find_none hc y hy)
      | some s =>
        obtain ⟨h1, h2⟩ := Playback.find_some hc
        exact ⟨s, rfl, Playback.eq_of_key hn h1 hy
          (h2.trans ((h x List.mem_cons_self).trans hk.symm))⟩
    obtain ⟨_, hs, rfl⟩ := hs
    rename_i s
    have e : w.pass x = w.withSlots (put w.state.slots (s.wish x)) := by
      unfold Step.pass; rw [hs]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w1, _, w3, _⟩ := Playback.wish_same s x
    have hh := held_put_iff hn hy w1 w3
    rw [List.foldl_cons, e]
    obtain ⟨a1, a2, a3, a4⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (w.withSlots (put w.state.slots (s.wish x))) (Playback.Step.nodup_put hn _)
      ((hh j).mpr ⟨s, hy, hk, hf⟩)
    exact ⟨a1, a2, a3, fun k => (a4 k).trans (hh k)⟩

/-- Orders about a stream that is not go to the silent device. -/
theorem passes_free {j : StreamKey} (l : List Audio.Action) (h : ∀ x ∈ l, x.key = j) (w : Step lim)
    (hj : ¬ Held j w.state.slots) :
    l.foldl Step.pass w = { w with silent := w.silent ++ l } := by
  induction l generalizing w with
  | nil => simp
  | cons x l ih =>
    have e : w.pass x = { w with silent := w.silent ++ [x] } := by
      unfold Step.pass
      split
      · rename_i s hs
        obtain ⟨h1, h2⟩ := Playback.find_some hs
        cases hf : s.forsaken with
        | true => rfl
        | false => exact absurd ⟨s, h1, h2.trans (h x List.mem_cons_self), hf⟩ hj
      · rfl
    rw [List.foldl_cons, e]
    exact (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) { w with silent := w.silent ++ [x] }
      hj).trans (by simp)

/-- Orders about one stream leave the rates of the others alone. -/
theorem rate_others {j k : StreamKey} {l : List Audio.Action} (h : ∀ x ∈ l, x.key = j)
    (hk : k ≠ j) (o : Option Nat) : l.foldl (Audio.Null.Device.rateAfter k) o = o :=
  Audio.Null.Device.foldl_rateAfter_fixed fun x hx =>
    Audio.Null.Device.rateAfter_of_ne fun e => hk (e.symm.trans (h x hx))

/-- An event of one stream leaves the rates of the others alone. -/
theorem openRate_others (s : Audio.Session lim) {ev : Audio.Event} {j k : StreamKey}
    (hj : ev.key? = some j) (hk : k ≠ j) :
    Audio.Null.openRate (s.event ev).session k = Audio.Null.openRate s k := by
  rw [show (s.event ev) = s.step (.device ev) from rfl, Audio.Null.openRate_step]
  exact rate_others (Playback.event_own s hj) hk _

/-- Whatever a line was, the failure of an open stream opens it at the stream's rate. -/
theorem rate_anew (e : Audio.Session.Entry lim) (r : String) (hc : e.stream.isClosed = false)
    (o o' : Option Nat) : (e.fail r).actions.foldl (Audio.Null.Device.rateAfter e.key) o =
      (e.fail r).actions.foldl (Audio.Null.Device.rateAfter e.key) o' := by
  unfold Audio.Session.Entry.fail
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact (Audio.Null.foldl_describe { e with stream := e.stream.deviceFailed r } o).trans
    (Audio.Null.foldl_describe { e with stream := e.stream.deviceFailed r } o').symm

/-- Without an open stream there is no rate. -/
theorem openRate_none {s : Audio.Session lim} {k : StreamKey}
    (h : ∀ e ∈ s.entries, e.key = k → e.stream.isClosed = true) :
    Audio.Null.openRate s k = none := by
  cases hr : Audio.Null.openRate s k with
  | none => rfl
  | some r =>
    obtain ⟨e, he, hk, hc, _⟩ := Audio.Null.openRate_eq_some.mp hr
    rw [h e he hk] at hc; cases hc

/-- The end of a stream on the server describes it to the silent device, whatever that has of
it: nothing, or already the stream. -/
theorem rate_end (s : Audio.Session lim) {ev : Audio.Event} {j : StreamKey}
    (h : (∃ r, ev = .failed j r) ∨ ev = .closed j) (o : Option Nat)
    (ho : o = none ∨ o = Audio.Null.openRate s j) :
    (s.event ev).actions.foldl (Audio.Null.Device.rateAfter j) o =
      Audio.Null.openRate (s.event ev).session j := by
  have hstep : Audio.Null.openRate (s.event ev).session j =
      (s.event ev).actions.foldl (Audio.Null.Device.rateAfter j) (Audio.Null.openRate s j) :=
    Audio.Null.openRate_step s (.device ev) j
  have hj : ev.key? = some j := by rcases h with ⟨_, rfl⟩ | rfl <;> rfl
  rcases ho with rfl | rfl
  · rw [hstep]
    rcases s.event_cases ev with ⟨r, rfl, _⟩ | ⟨k, hk, hn, _⟩ | ⟨e, he, hk, hc, e3⟩
    · cases hj
    · rw [openRate_none fun e he hk' => absurd (hk'.trans (Option.some.inj (hj.symm.trans hk)))
        (hn e he)]
    · have hkey : e.key = j := Option.some.inj (hk.symm.trans hj)
      subst hkey
      rw [(s.before_eq ev).1] at he
      cases hcl : e.stream.isClosed with
      | true =>
        rw [openRate_none fun x hx hk' => by
          rw [Audio.Session.eq_of_key s.wf.keys hx he hk']; exact hcl]
      | false =>
        rw [e3]
        rcases h with ⟨r, rfl⟩ | rfl <;> exact rate_anew e _ hcl _ _
  · exact hstep.symm

/-- The loss of the device describes every open stream to the silent one. -/
theorem rate_lost (s : Audio.Session lim) (r : String) (k : StreamKey) (o : Option Nat)
    (ho : o = none ∨ o = Audio.Null.openRate s k) :
    (s.event (.lost r)).actions.foldl (Audio.Null.Device.rateAfter k) o =
      Audio.Null.openRate (s.event (.lost r)).session k := by
  have hstep : Audio.Null.openRate (s.event (.lost r)).session k =
      (s.event (.lost r)).actions.foldl (Audio.Null.Device.rateAfter k) (Audio.Null.openRate s k) :=
    Audio.Null.openRate_step s (.device (.lost r)) k
  rcases ho with rfl | rfl
  · rw [hstep]
    cases hr : Audio.Null.openRate s k with
    | none => rfl
    | some ρ =>
      obtain ⟨e, he, hk, hc, _⟩ := Audio.Null.openRate_eq_some.mp hr
      show (s.entries.flatMap fun e => (e.fail r).actions).foldl _ none =
        (s.entries.flatMap fun e => (e.fail r).actions).foldl _ (some ρ)
      clear hstep hr
      generalize s.entries = es at he
      induction es with
      | nil => cases he
      | cons x es ih =>
        rw [List.flatMap_cons, List.foldl_append, List.foldl_append]
        by_cases hx : x.key = k ∧ x.stream.isClosed = false
        · obtain ⟨rfl, hxc⟩ := hx
          rw [rate_anew x r hxc none (some ρ)]
        · have hm : e ∈ es := (List.mem_cons.mp he).resolve_left fun h => hx (h ▸ ⟨hk, hc⟩)
          have same : ∀ o, (x.fail r).actions.foldl (Audio.Null.Device.rateAfter k) o = o := by
            intro o
            cases hxc : x.stream.isClosed with
            | true =>
              unfold Audio.Session.Entry.fail
              simp only [hxc, ↓reduceIte]; rfl
            | false =>
              exact rate_others (j := x.key) (Audio.Session.tells_fail x r).own
                (fun h => hx ⟨h.symm, hxc⟩) o
          rw [same, same]
          exact ih hm
  · exact hstep.symm

/-- The session has heard of a stream that stays on the server, and says what it wants. -/
theorem Fitting.passes (f : Fitting d a w) {ev : Audio.Event} {j : StreamKey}
    (hj : ev.key? = some j) (h : Held j w.state.slots) {u : Step lim}
    (h1 : u.state.slots = w.state.slots) (h2 : u.silent = w.silent)
    (h3 : u.state.session = (w.state.session.event ev).session) :
    Fitting d a ((w.state.session.event ev).actions.foldl Step.pass u) := by
  obtain ⟨e1, e2, e3, e4⟩ := passes_held _ (Playback.event_own w.state.session hj) u
    (h1 ▸ f.keys) (h1 ▸ h)
  rw [h1] at e4
  refine ⟨e3, fun k => ?_, ?_⟩
  · rw [e1, e2, h2, h3]
    refine ⟨fun hk => (f.rate k).1 ((e4 k).mp hk), fun hk => ?_⟩
    have hk' : ¬ Held k w.state.slots := fun h => hk ((e4 k).mpr h)
    have hne : k ≠ j := by rintro rfl; exact hk' h
    rw [openRate_others _ hj hne]
    exact (f.rate k).2 hk'
  · rw [e2, h3]
    exact f.heard.more ev

/-- The session hears of a stream that stays on the server. -/
theorem Fitting.tell_held (f : Fitting d a w) {ev : Audio.Event} {j : StreamKey}
    (hj : ev.key? = some j) (h : Held j w.state.slots) : Fitting d a (w.tell ev) :=
  f.passes hj h rfl rfl rfl

/-- The session hears of the end of a stream that is no longer on the server. -/
theorem Fitting.tell_end (f : Fitting d a w) {l : List Slot} {ev : Audio.Event} {j : StreamKey}
    (h : (∃ r, ev = .failed j r) ∨ ev = .closed j) (hn : (l.map Slot.key).Nodup)
    (h1 : ¬ Held j l) (h2 : ∀ k, k ≠ j → (Held k l ↔ Held k w.state.slots)) :
    Fitting d a ((w.withSlots l).tell ev) := by
  have hj : ev.key? = some j := by rcases h with ⟨_, rfl⟩ | rfl <;> rfl
  have e : (w.withSlots l).tell ev = { w with
      state := { w.state with session := (w.state.session.event ev).session, slots := l }
      silent := w.silent ++ (w.state.session.event ev).actions
      log := w.log ++ (w.state.session.event ev).log.toList } := by
    unfold Step.tell
    exact passes_free _ (Playback.event_own w.state.session hj) _ h1
  rw [e]
  refine ⟨hn, fun k => ?_, f.heard.more ev⟩
  show Proper l (w.state.session.event ev).session k (List.foldl _ (d k) (w.silent ++ _))
  rw [List.foldl_append]
  by_cases hk : k = j
  · subst hk
    refine ⟨fun h => absurd h h1, fun _ => rate_end _ h _ ?_⟩
    by_cases hh : Held k w.state.slots
    · exact .inl ((f.rate k).1 hh)
    · exact .inr ((f.rate k).2 hh)
  · rw [rate_others (Playback.event_own w.state.session hj) hk]
    refine ⟨fun h => (f.rate k).1 ((h2 k hk).mp h), fun h => ?_⟩
    rw [openRate_others _ hj hk]
    exact (f.rate k).2 fun h' => h ((h2 k hk).mpr h')

/-- Dropping a slot leaves the other streams. -/
theorem held_drop_iff {l : List Slot} {j k : StreamKey} (hk : k ≠ j) :
    Held k (drop l j) ↔ Held k l := by
  refine ⟨?_, Playback.held_drop hk⟩
  rintro ⟨x, hx, h⟩
  exact ⟨x, (Playback.mem_drop hx).1, h⟩

/-- A dropped stream is gone. -/
theorem not_held_drop (l : List Slot) (j : StreamKey) : ¬ Held j (drop l j) := by
  rintro ⟨x, hx, hk, _⟩
  exact (Playback.mem_drop hx).2 hk

/-- A slot taken off the table. -/
theorem Fitting.gone (f : Fitting d a w) {s : Slot} (hs : s ∈ w.state.slots) {ev : Audio.Event}
    (h : (∃ r, ev = .failed s.key r) ∨ ev = .closed s.key) : Fitting d a (w.gone s ev) := by
  have hn : ((drop w.state.slots s.key).map Slot.key).Nodup :=
    (List.filter_sublist.map _).nodup f.keys
  unfold Step.gone
  dsimp only
  split
  · rename_i hf
    refine f.same hn (fun k => ?_) rfl rfl
    by_cases hk : k = s.key
    · subst hk
      refine ⟨fun h => absurd h (not_held_drop _ _), ?_⟩
      rintro ⟨x, hx, h1, h2⟩
      rw [Playback.eq_of_key f.keys hx hs h1, hf] at h2; cases h2
    · exact held_drop_iff hk
  · exact f.tell_end h hn (not_held_drop _ _) fun _ hk => held_drop_iff hk

/-- A slot whose stream has failed. -/
theorem Fitting.forsake (f : Fitting d a w) {s : Slot} (r : String) :
    Fitting d a (w.forsake s r) := by
  unfold Step.forsake
  split
  · exact f
  · refine f.tell_end (.inl ⟨r, rfl⟩) (Playback.Step.nodup_put f.keys _) ?_ fun k hk => ?_
    · rintro ⟨x, hx, h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split at h1 <;> rename_i he
      · rw [ite_eq_left he] at h2; cases h2
      · exact he h1
    · constructor
      · rintro ⟨x, hx, h1, h2⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split at h1 <;> rename_i he
        · exact absurd h1.symm hk
        · rw [ite_eq_right he] at h2; exact ⟨y, hy, h1, h2⟩
      · rintro ⟨x, hx, h1, h2⟩
        exact ⟨x, List.mem_map.mpr ⟨x, hx, ite_eq_right (h1 ▸ hk)⟩, h1, h2⟩

/-- The loss of the device. -/
theorem Fitting.lose (f : Fitting d a w) (r : String) : Fitting d a (w.lose r) := by
  unfold Step.lose
  split
  · exact f
  · refine ⟨List.nodup_nil, fun k => ⟨fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil, fun _ => ?_⟩, f.heard.more _⟩
    show List.foldl _ (d k) (w.silent ++ _) = _
    rw [List.foldl_append]
    refine rate_lost _ r k _ ?_
    by_cases hh : Held k w.state.slots
    · exact .inl ((f.rate k).1 hh)
    · exact .inr ((f.rate k).2 hh)

/-- What the client says. -/
theorem Fitting.hear (f : Fitting d a w) (ev : Client.Event StreamKey) :
    Fitting d a (w.hear ev) := by
  have done (j : StreamKey) (c : Request.Command) : Fitting d a (w.done j c) := by
    unfold Step.done
    split
    · exact f
    · rename_i s h
      obtain ⟨hs, rfl⟩ := Playback.find_some h
      split
      · exact f.slot hs rfl rfl
      · split
        · exact f.gone hs (.inr rfl)
        · exact f
      · exact f
  unfold Step.hear
  split
  · exact f
  · cases ev with
    | authenticated v => exact f
    | ready i => exact f
    | reply e b =>
      cases b with
      | created c =>
        show Fitting d a (w.created e.key c)
        unfold Step.created
        split
        · rename_i s _ h
          obtain ⟨hs, hk⟩ := Playback.find_some h
          split
          · rename_i corked _
            let ch : Channel := { number := c.channel, credit := c.credit.toNat, corked }
            have g : Fitting d a (w.withSlots (put w.state.slots { s with phase := .live ch })) :=
              f.slot hs rfl rfl
            have hs' : ({ s with phase := .live ch } : Slot) ∈
              put w.state.slots { s with phase := .live ch } := Playback.Step.mem_put_self hs rfl
            dsimp only
            split
            · split
              · exact g
              · rename_i hf
                exact g.tell_held rfl ⟨_, hs', hk, by simpa using hf⟩
            · exact g.forsake _
          · exact f.lose _
        · exact f.lose _
      | latency p =>
        have := done e.key e.command
        exact this.same this.keys (fun _ => .rfl) rfl rfl
      | _ => exact done _ _
    | error e code =>
      show Fitting d a (w.refused e.key e.command code)
      unfold Step.refused
      split
      · exact f
      · rename_i s h
        obtain ⟨hs, hk⟩ := Playback.find_some h
        rw [← hk]
        repeat' split
        all_goals first
          | exact f | exact f.gone hs (.inl ⟨_, rfl⟩)
          | exact f.gone hs (.inr rfl) | exact f.forsake _
    | notice m =>
      show Fitting d a (w.notice m)
      unfold Step.notice
      split
      · split
        · rename_i s _ h
          exact f.slot (x := s) (Playback.onChannel_some h).1 rfl rfl
        · exact f
      · split
        · split
          · exact f
          · rename_i x ch h hf
            have hs := (Playback.onChannel_some h).1
            exact (f.slot (y := { x with phase := .live { ch with hold := true } }) hs rfl
              rfl).tell_held rfl ⟨_, Playback.Step.mem_put_self hs rfl, rfl, by simpa using hf⟩
        · exact f
      · split
        · exact f.same f.keys (fun _ => .rfl) rfl rfl
        · exact f
      · split
        · exact f.gone (Playback.onChannel_some ‹_›).1 (.inl ⟨_, rfl⟩)
        · exact f
      · split
        · rename_i s _ h
          exact f.slot (x := s) (Playback.onChannel_some h).1 rfl rfl
        · exact f
      all_goals exact f
    | failed r =>
      dsimp only
      split
      · exact f.same f.keys (fun _ => .rfl) rfl rfl
      · exact f.lose _

/-- One request to the server. -/
theorem Fitting.ask (f : Fitting d a w) {l : List Slot} (hn : (l.map Slot.key).Nodup)
    (h : ∀ k, Held k l ↔ Held k w.state.slots) (j : StreamKey) (r : Request) :
    Fitting d a (w.ask j r l) := by
  unfold Step.ask
  split
  · exact f.same hn h rfl rfl
  · exact f.lose _

/-- A request that changes one slot. -/
theorem Fitting.ask_put (f : Fitting d a w) {x y : Slot} (hx : x ∈ w.state.slots)
    (hk : y.key = x.key) (hf : y.forsaken = x.forsaken) (j : StreamKey) (r : Request) :
    Fitting d a (w.ask j r (put w.state.slots y)) :=
  f.ask (Playback.Step.nodup_put f.keys y) (held_put_iff f.keys hx hk hf) j r

/-- The deletion. -/
theorem Fitting.delete (f : Fitting d a w) {s : Slot} (hs : s ∈ w.state.slots) (ch : Channel) :
    Fitting d a (w.delete s ch) := by
  unfold Step.delete
  split
  · rename_i hf
    refine f.ask ((List.filter_sublist.map _).nodup f.keys) (fun k => ?_) _ _
    by_cases hk : k = s.key
    · subst hk
      refine ⟨fun h => absurd h (not_held_drop _ _), ?_⟩
      rintro ⟨x, hx, h1, h2⟩
      rw [Playback.eq_of_key f.keys hx hs h1, hf] at h2; cases h2
    · exact held_drop_iff hk
  · refine f.ask_put hs ?_ ?_ _ _ <;> rfl

/-- The sound of a stream. -/
theorem Fitting.pump (fuel : Nat) (j : StreamKey) {w : Step lim} (f : Fitting d a w) :
    Fitting d a (Step.pump fuel w j) := by
  induction fuel generalizing w with
  | zero => exact f
  | succ fuel ih =>
    rcases Playback.Step.pump_succ fuel w j with ⟨h, _⟩ | ⟨s, ch, p, b, h1, h2, h3, h4, h7, h5, h6, h⟩ <;>
      rw [h]
    · exact f
    · obtain ⟨hs, _⟩ := Playback.find_some h1
      let ch' : Channel :=
        { ch with credit := ch.credit - p.bytes.size, written := true, hold := false }
      have g : Fitting d a ({ w.withSlots (put w.state.slots { s with phase := .live ch' }) with
          packets := w.packets.push (.audio ch.number p.bytes), send := w.send ++ b }) :=
        (f.slot (y := { s with phase := .live ch' }) hs rfl rfl).same
          (Playback.Step.nodup_put f.keys _) (fun _ => .rfl) rfl rfl
      exact ih (g.passes (ev := .take s.key (Step.budget lim ch)) (j := s.key) rfl
        ⟨_, Playback.Step.mem_put_self hs rfl, rfl, h4⟩ (u := w.play s ch p b) rfl rfl rfl)

/-- What is due for one stream. -/
theorem Fitting.serve (f : Fitting d a w) (j : StreamKey) : Fitting d a (w.serve j) := by
  unfold Step.serve
  split
  · exact f
  · rename_i s h
    obtain ⟨hs, rfl⟩ := Playback.find_some h
    split
    · split
      · exact f.gone hs (.inr rfl)
      · split
        · unfold Step.create
          dsimp only
          split
          · exact f.same (Playback.Step.nodup_put f.keys _) (held_put_iff f.keys hs rfl rfl) rfl rfl
          · exact f.gone hs (.inl ⟨_, rfl⟩)
        · exact f
    · rename_i ch hp
      split
      · exact f.delete hs ch
      · have c : Fitting d a (w.control s ch) := by
          unfold Step.control
          dsimp only
          repeat' split
          all_goals first | exact f | (refine f.ask_put hs ?_ ?_ _ _ <;> rfl)
        have g := c.pump lim.audioQueue s.key
        unfold Step.finish
        split
        · exact g
        · rename_i y hy
          obtain ⟨hy, _⟩ := Playback.find_some hy
          split
          · split
            · split
              · refine g.ask_put hy ?_ ?_ _ _ <;> rfl
              · exact g.delete hy _
            · exact g
          · exact g
    · exact f

/-- What is due for every stream. -/
theorem Fitting.settle (f : Fitting d a w) : Fitting d a w.settle := by
  unfold Step.settle
  generalize w.state.slots.map Slot.key = l
  induction l generalizing w with
  | nil => exact f
  | cons j l ih => exact ih (f.serve j)

/-- An input that is no request. -/
theorem Fitting.takeIn {s : Playback.State lim} (g : Playback.State.Sound s)
    (f : ∀ k, Proper s.slots s.session k (d k)) (i : Input) (hi : i.request? = none) :
    Fitting d s.session (s.takeIn i) := by
  have still : Fitting d s.session ({ state := s } : Step lim) := ⟨g.owed.keys, f, .refl _⟩
  have hears : ∀ (evs : List (Client.Event StreamKey)) (w : Step lim), Fitting d s.session w →
      Fitting d s.session (evs.foldl Step.hear w) := by
    intro evs
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun w h => ih _ (h.hear ev)
  cases i with
  | request r => cases hi
  | receive b =>
    simp only [Playback.State.takeIn]
    split
    · exact still
    · exact hears _ _ ⟨g.owed.keys, f, .refl _⟩
  | disconnect => exact hears _ _ ⟨g.owed.keys, f, .refl _⟩
  | lose r => exact still.lose r
  | expire k r =>
    simp only [Playback.State.takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, rfl⟩ := Playback.find_some h
      split
      · exact still.gone hx (.inl ⟨r, rfl⟩)
      · exact still.gone hx (.inl ⟨r, rfl⟩)
      · exact still.forsake r
  | reconnect c =>
    simp only [Playback.State.takeIn]
    split
    · split
      · exact ⟨g.owed.keys, f, .refl _⟩
      · exact still.lose _
    · exact still
  | silent ev =>
    simp only [Playback.State.takeIn]
    split
    · exact still
    · rename_i j hj
      split
      · exact still
      · rename_i hh
        have hh : ¬ Held j s.slots := fun h => hh ((Playback.held_iff g.owed.keys).mpr h)
        refine ⟨g.owed.keys, fun k => ⟨fun h => ?_, fun h => ?_⟩, (Hears.refl _).more ev⟩
        · have hne : k ≠ j := by rintro rfl; exact hh h
          show (s.session.event ev).actions.foldl _ (d k) = none
          rw [rate_others (Playback.event_own s.session hj) hne]
          exact (f k).1 h
        · show (s.session.event ev).actions.foldl _ (d k) = _
          rw [(f k).2 h]
          exact (Audio.Null.openRate_step s.session (.device ev) k).symm
  | measure k =>
    simp only [Playback.State.takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, _⟩ := Playback.find_some h
      split
      · exact still.slot hx rfl rfl
      · exact still
  | release k =>
    simp only [Playback.State.takeIn]
    split
    · exact still
    · rename_i x h
      obtain ⟨hx, _⟩ := Playback.find_some h
      split
      · exact still.slot hx rfl rfl
      · exact still

/-- The orders that answer a request are about one stream. -/
theorem handle_own (s : Audio.Session lim) (r : Audio.Request) :
    ∃ j, ∀ x ∈ (s.handle r).actions, x.key = j := by
  rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
  · rw [h3]
    refine ⟨0, ?_⟩
    cases r with
    | start a b c => exact absurd rfl (h2 a b c)
    | _ => nofun
  · rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ |
      ⟨st0, _, _, _, _, _, _, _, _, _, h8, _⟩
    · rw [h3, h4]; exact ⟨0, nofun⟩
    · rw [h3, h8]
      refine ⟨s.nextKey, fun x hx => ?_⟩
      unfold Audio.Session.describe at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · rw [List.mem_singleton.mp hx]; rfl
          · cases hx
        · exact Audio.Session.key_readyFor x hx
  · rw [h3]
    exact ⟨e.key, (Audio.Session.tells_request e _ r).own⟩

/-- A request of the app. -/
theorem Fitting.request {s : Playback.State lim} (g : Playback.State.Sound s)
    (f : ∀ k, Proper s.slots s.session k (d k)) (r : Audio.Request) :
    Fitting d (s.session.handle r).session (s.takeIn (.request r)) := by
  obtain ⟨j, own⟩ := handle_own s.session r
  have rate : ∀ k, Audio.Null.openRate (s.session.handle r).session k =
      (s.session.handle r).actions.foldl (Audio.Null.Device.rateAfter k)
        (Audio.Null.openRate s.session k) := Audio.Null.openRate_step s.session (.request r)
  -- Orders for a table with the same streams.
  have orders : ∀ (l : List Audio.Action) (v : Step lim), (∀ x ∈ l, x.key = j) →
      v.state.session = (s.session.handle r).session → (v.state.slots.map Slot.key).Nodup →
      (∀ k, k ≠ j → Proper v.state.slots s.session k
        (v.silent.foldl (Audio.Null.Device.rateAfter k) (d k))) →
      (Held j v.state.slots → v.silent.foldl (Audio.Null.Device.rateAfter j) (d j) = none) →
      (¬ Held j v.state.slots → l.foldl (Audio.Null.Device.rateAfter j)
        (v.silent.foldl (Audio.Null.Device.rateAfter j) (d j)) =
          Audio.Null.openRate (s.session.handle r).session j) →
      Fitting d (s.session.handle r).session (l.foldl Step.pass v) := by
    intro l v hl hs hn h1 h2 h3
    have others : ∀ k, k ≠ j → Audio.Null.openRate (s.session.handle r).session k =
        Audio.Null.openRate s.session k := fun k hk => by rw [rate k, rate_others own hk]
    by_cases hh : Held j v.state.slots
    · obtain ⟨e1, e2, e3, e4⟩ := passes_held l hl v hn hh
      refine ⟨e3, fun k => ?_, by rw [e2, hs]; exact .refl _⟩
      rw [e1, e2, hs]
      by_cases hk : k = j
      · subst hk; exact ⟨fun _ => h2 hh, fun h => absurd ((e4 k).mpr hh) h⟩
      · unfold Proper
        rw [others k hk]
        exact ⟨fun h => (h1 k hk).1 ((e4 k).mp h), fun h => (h1 k hk).2 fun h' => h ((e4 k).mpr h')⟩
    · rw [passes_free l hl v hh]
      refine ⟨hn, fun k => ?_, by show Hears _ v.state.session; rw [hs]; exact .refl _⟩
      show Proper v.state.slots v.state.session k (List.foldl _ (d k) (v.silent ++ l))
      rw [List.foldl_append, hs]
      by_cases hk : k = j
      · subst hk; exact ⟨fun h => absurd h hh, h3⟩
      · unfold Proper; rw [rate_others hl hk, others k hk]; exact h1 k hk
  simp only [Playback.State.takeIn]
  rcases Playback.handle_actions s.session r with h | ⟨e, h1, h2, h3, h4⟩
  · have : ∀ (l : List Audio.Action) (v : Step lim),
        (∀ x ∈ l, ∀ k i f n c, x ≠ .open k i f n c) → l.foldl Step.order v = l.foldl Step.pass v := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons x l ih =>
        intro v hl
        rw [List.foldl_cons, List.foldl_cons, Playback.State.order_pass v x (hl x List.mem_cons_self)]
        exact ih _ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [this _ _ h]
    refine orders _ _ own rfl g.owed.keys (fun k _ => f k) (f j).1 fun hh => ?_
    show (s.session.handle r).actions.foldl _ (d j) = _
    rw [(f j).2 hh]; exact (rate j).symm
  · -- A new stream.
    have hd := h4
    unfold Audio.Session.describe at hd
    have hj : e.key = j := own (.open e.key e.id e.stream.deviceSpec e.stream.latency e.stream.cap)
      (by rw [hd]; exact List.mem_cons_self)
    have fresh : ¬ Held j s.slots := by
      rintro ⟨x, hx, hk, _⟩
      exact absurd (g.owed.given x hx) (by rw [hk, ← hj, h1]; exact Nat.lt_irrefl _)
    have none_j : Audio.Null.openRate s.session j = none := openRate_none fun x hx hk =>
      absurd (s.session.wf.keys_lt x hx) (by rw [hk, ← hj, h1]; exact Nat.lt_irrefl _)
    have rj := rate j
    have own' := own
    rw [hd] at rj own' ⊢
    rw [List.foldl_cons]
    generalize hrest : (if e.stream.paused then [Audio.Action.cork e.key true] else []) ++
      Audio.Session.readyFor e.key e.stream = rest at rj own' ⊢
    have open' : ∀ x ∈ rest, ∀ k i f n c, x ≠ .open k i f n c := by
      rw [← hrest]; exact Playback.State.describe_rest e
    have : ∀ (l : List Audio.Action) (v : Step lim),
        (∀ x ∈ l, ∀ k i f n c, x ≠ .open k i f n c) → l.foldl Step.order v = l.foldl Step.pass v := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons x l ih =>
        intro v hl
        rw [List.foldl_cons, List.foldl_cons, Playback.State.order_pass v x (hl x List.mem_cons_self)]
        exact ih _ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [this _ _ open']
    have ownr : ∀ x ∈ rest, x.key = j := fun x hx => own' x (List.mem_cons_of_mem _ hx)
    simp only [Step.order]
    split
    · refine orders _ _ ownr rfl g.owed.keys (fun k hk => ?_) (fun h => absurd h fresh) fun _ => ?_
      · have := Audio.Null.Device.rateAfter_of_ne (o := d k) (a := .open e.key e.id
          e.stream.deviceSpec e.stream.latency e.stream.cap) fun h => hk (h.symm.trans hj)
        show Proper s.slots s.session k (Audio.Null.Device.rateAfter k (d k) (.open e.key e.id
          e.stream.deviceSpec e.stream.latency e.stream.cap))
        rw [this]
        exact f k
      · rw [rj, none_j, ← none_j, ← (f j).2 fresh]; rfl
    · refine orders _ _ ownr rfl ?_ (fun k hk => ?_) (fun _ => ?_) fun h => ?_
      · show ((s.slots ++ [_]).map Slot.key).Nodup
        rw [List.map_append, List.nodup_append]
        refine ⟨g.owed.keys, by simp, ?_⟩
        intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hb : b = e.key := by simpa using hb
        exact absurd (g.owed.given x hx) (by rw [hab, hb, h1]; exact Nat.lt_irrefl _)
      · have : ∀ y : Slot, y.key = e.key → (Held k (s.slots ++ [y]) ↔ Held k s.slots) := by
          intro y hy
          constructor
          · rintro ⟨x, hx, h⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact ⟨x, hx, h⟩
            · rw [List.mem_singleton.mp hx] at h
              exact absurd (h.1.symm.trans (hy.trans hj)) hk
          · rintro ⟨x, hx, h⟩; exact ⟨x, List.mem_append_left _ hx, h⟩
        exact ⟨fun h => (f k).1 ((this _ rfl).mp h), fun h => (f k).2 fun h' => h ((this _ rfl).mpr h')⟩
      · exact ((f j).2 fresh).trans none_j
      · exact absurd ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hj, rfl⟩ h

/-- The session after an input of the app, or before an input of anybody else. -/
def asks (s : Audio.Session lim) : Input → Audio.Session lim
  | .request r => (s.handle r).session
  | _ => s

/-- One step of the playback machine. -/
theorem Fitting.step {s : Playback.State lim} (g : Playback.State.Sound s)
    (f : ∀ k, Proper s.slots s.session k (d k)) (i : Input) :
    Fitting d (asks s.session i) (s.step i) := by
  refine Fitting.settle ?_
  cases i with
  | request r => exact .request g f r
  | _ => exact .takeIn g f _ rfl

end Falling

/-! ## What falling back keeps -/

section Keeping

variable {lim : Limits}

/-- The device of a stream did something: some of the oldest frames were handed out, and counted.
Nothing was dropped, and the stream is still held or not, as the app said. -/
def Goes (st st' : Audio.Stream lim) : Prop :=
  st'.spec = st.spec ∧ st'.paused = st.paused ∧ st'.status.accepted = st.status.accepted ∧
    st'.status.dropped = st.status.dropped ∧
    ∃ n ≤ st.contents.length, st'.contents = st.contents.drop n ∧
      st'.status.delivered = st.status.delivered + n

/-- Nothing happened. -/
theorem Goes.refl (st : Audio.Stream lim) : Goes st st := ⟨rfl, rfl, rfl, rfl, 0, Nat.zero_le _, rfl, rfl⟩

/-- One after the other. -/
theorem Goes.trans {a b c : Audio.Stream lim} (h : Goes a b) (g : Goes b c) : Goes a c := by
  obtain ⟨h1, h2, h3, h4, n, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, m, g5, g6, g7⟩ := g
  refine ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, n + m, ?_, ?_, ?_⟩
  · rw [h6, List.length_drop] at g5; omega
  · rw [g6, h6, List.drop_drop]
  · rw [g7, h7, Nat.add_assoc]

/-- A handover. -/
theorem Goes.handed {st st' : Audio.Stream lim} {m : List (List UInt8)} {u : Nat}
    (h : Audio.Stream.Handed st st' m u) : Goes st st' := by
  refine ⟨h.config.1, h.config.2.2.2.2.1, h.accepted, h.dropped, m.length, ?_, ?_, h.delivered⟩
  · rw [← h.contents, List.length_append]; exact Nat.le_add_right _ _
  · rw [← h.contents, List.drop_left]

/-- Any event of a device. -/
theorem goes_device (e : Audio.Session.Entry lim) (ev : Audio.Event) :
    Goes e.stream (e.device ev).stream := by
  have fail : ∀ r, Goes e.stream (e.fail r).stream := fun r => by
    unfold Audio.Session.Entry.fail
    split
    · exact .refl _
    · exact ⟨rfl, rfl, rfl, rfl, 0, Nat.zero_le _, rfl, rfl⟩
  cases ev with
  | started _ => exact ⟨rfl, rfl, rfl, rfl, 0, Nat.zero_le _, rfl, rfl⟩
  | failed _ r => exact fail r
  | lost r => exact fail r
  | closed _ => exact fail _
  | underflow _ =>
    simp only [Audio.Session.Entry.device, Audio.Stream.deviceUnderflow]
    split <;> exact ⟨rfl, rfl, rfl, rfl, 0, Nat.zero_le _, rfl, rfl⟩
  | take _ c => exact .handed (e.stream.handed_take c)
  | demand _ n =>
    simp only [Audio.Session.Entry.device, Audio.Stream.demand]
    split
    · rename_i p st h
      split at h
      · rw [← show (e.stream.feed n).2 = st from congrArg Prod.snd (Except.ok.inj h)]
        exact .handed (e.stream.handed_feed n)
      · cases h
    · exact .refl _

/-- The streams of one session are those of another, later: the same in the same order, and each
went on. -/
def Later (a b : Audio.Session lim) : Prop :=
  b.entries.map (fun e => (e.id, e.key)) = a.entries.map (fun e => (e.id, e.key)) ∧
    ∀ e ∈ a.entries, ∃ e' ∈ b.entries, e'.id = e.id ∧ e'.key = e.key ∧ Goes e.stream e'.stream

/-- An event of a device ends no stream's sound and starts none. -/
theorem later_event (s : Audio.Session lim) (ev : Audio.Event) : Later s (s.event ev).session := by
  rcases s.event_cases ev with ⟨r, rfl, h⟩ | ⟨k, _, _, h⟩ | ⟨e, he, hk, hc, h⟩ <;> rw [h]
  · refine ⟨by
      show (List.map _ s.entries).map _ = _
      rw [List.map_map]; rfl, fun e he => ?_⟩
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl, goes_device e (.lost r)⟩
  · unfold Later
    rw [show ({ session := s.before ev } : Audio.Session.Step lim).session.entries = s.entries from
      (s.before_eq ev).1]
    exact ⟨rfl, fun e he => ⟨e, he, rfl, rfl, .refl _⟩⟩
  · have hb := (s.before_eq ev).1
    constructor
    · show ((s.before ev).entries.map _).map _ = _
      rw [hb, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]; split <;> rfl
    · intro x hx
      by_cases hxk : x.key = e.key
      · have : x = e := Audio.Session.eq_of_key s.wf.keys hx (hb ▸ he) hxk
        subst this
        exact ⟨_, Audio.Session.mem_setEntry_self _ _ he, rfl, rfl, goes_device x ev⟩
      · exact ⟨x, Audio.Session.mem_setEntry_of_ne _ _ (hb ▸ hx) hxk, rfl, rfl, .refl _⟩

/-- So do many events. -/
theorem Hears.later {a b : Audio.Session lim} (h : Hears a b) : Later a b := by
  obtain ⟨evs, rfl⟩ := h
  suffices H : ∀ (evs : List Audio.Event) (s : Audio.Session lim), Later a s →
      Later a (evs.foldl (fun s ev => (s.event ev).session) s) from
    H evs a ⟨rfl, fun e he => ⟨e, he, rfl, rfl, .refl _⟩⟩
  intro evs
  induction evs with
  | nil => exact fun _ h => h
  | cons ev evs ih =>
    intro s h
    refine ih _ ⟨(later_event s ev).1.trans h.1, fun e he => ?_⟩
    obtain ⟨x, hx, h1, h2, h3⟩ := h.2 e he
    obtain ⟨y, hy, g1, g2, g3⟩ := (later_event s ev).2 x hx
    exact ⟨y, hy, g1.trans h1, g2.trans h2, h3.trans g3⟩

/-- A stream that has ended, or plays without the server. -/
def Alone (st : Audio.Stream lim) : Prop :=
  st.isClosed = true ∨ st.started = true ∧ st.failure.isSome = true

/-- After the loss of the device no open stream counts on it. -/
def Parted (s : Audio.Session lim) : Prop :=
  s.lost.isSome = true → ∀ e ∈ s.entries, Alone e.stream

/-- An event keeps it. -/
theorem parted_event (s : Audio.Session lim) (h : Parted s) (ev : Audio.Event) :
    Parted (s.event ev).session := by
  have fail : ∀ (e : Audio.Session.Entry lim) (r : String), Alone (e.fail r).stream := by
    intro e r
    unfold Audio.Session.Entry.fail
    split
    · exact .inl ‹_›
    · exact .inr ⟨rfl, rfl⟩
  rcases s.event_cases ev with ⟨r, rfl, h3⟩ | ⟨k, _, _, h3⟩ | ⟨e, he, hk, hc, h3⟩ <;> rw [h3]
  · intro _ e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact fail x r
  · intro hl e he
    exact h ((s.before_eq ev).2.2.1 ▸ hl) e ((s.before_eq ev).1 ▸ he)
  · intro hl x hx
    replace h := h ((s.before_eq ev).2.2.1 ▸ hl)
    obtain ⟨y, hy, rfl⟩ := Audio.Session.mem_setEntry hx
    split
    · show Alone (e.device ev).stream
      rcases h e ((s.before_eq ev).1 ▸ he) with ha | ⟨h1, h2⟩
      · exact .inl (hc ha)
      · cases ev with
        | started _ => exact .inr ⟨rfl, h2⟩
        | failed _ r => exact fail e r
        | lost r => exact fail e r
        | closed _ => exact fail e _
        | underflow _ =>
          simp only [Audio.Session.Entry.device, Audio.Stream.deviceUnderflow]
          split <;> exact .inr ⟨h1, h2⟩
        | take _ c =>
          obtain ⟨_, _, _, _, _, h6, h7, _⟩ := (e.stream.handed_take c).config
          exact .inr ⟨h6.trans h1, by
            show (e.stream.take c).2.failure.isSome = true; rw [h7]; exact h2⟩
        | demand _ n =>
          simp only [Audio.Session.Entry.device, Audio.Stream.demand]
          split
          · rename_i p st h
            split at h
            · rw [← show (e.stream.feed n).2 = st from congrArg Prod.snd (Except.ok.inj h)]
              obtain ⟨_, _, _, _, _, h6, h7, _⟩ := (e.stream.handed_feed n).config
              exact .inr ⟨h6.trans h1, by
                show (e.stream.feed n).2.failure.isSome = true; rw [h7]; exact h2⟩
            · cases h
          · exact .inr ⟨h1, h2⟩
    · exact h y ((s.before_eq ev).1 ▸ hy)

/-- So does a request. -/
theorem parted_handle (s : Audio.Session lim) (h : Parted s) (r : Audio.Request) :
    Parted (s.handle r).session := by
  rcases s.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, hr, h3, _⟩
  · rw [h3, s.absent_session h2]; exact h
  · rw [h3]
    rcases s.openStream_cases id spec cfg with ⟨err, h4, _⟩ | ⟨st0, _, _, h6, _, _, h8, _⟩
    · rw [h4]; exact h
    · intro hl x hx
      rw [h8] at hl
      rw [h6] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h hl x ((Audio.Session.makeRoom_sublist _ _).subset hx)
      · rw [List.mem_singleton.mp hx]
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hl
        show Alone (Audio.Session.onDevice s.lost st0)
        rw [hr]; exact .inr ⟨rfl, rfl⟩
  · rw [h3]
    intro hl x hx
    replace h := h hl
    obtain ⟨y, hy, rfl⟩ := Audio.Session.mem_setEntry hx
    split
    · show Alone (e.request (s.leaving.contains e.key) r).stream
      rcases h e he with ha | ⟨h1, h2⟩
      · exact .inl ((e.follows_request _ r hr).closed ha)
      · refine .inr ?_
        cases r with
        | write i b =>
          simp only [Audio.Session.Entry.request]
          split
          · rename_i st hst
            have : st.started = e.stream.started ∧ st.failure = e.stream.failure := by
              unfold Audio.Stream.write at hst
              split at hst
              · split at hst
                · cases hst
                · cases hst; exact ⟨rfl, rfl⟩
              · cases hst
            exact ⟨this.1.trans h1, by show st.failure.isSome = true; rw [this.2]; exact h2⟩
          · exact ⟨h1, h2⟩
        | stop i d =>
          have : (e.stream.stop d).started = e.stream.started ∧
              (e.stream.stop d).failure = e.stream.failure := by
            unfold Audio.Stream.stop
            repeat' split
            all_goals exact ⟨rfl, rfl⟩
          exact ⟨this.1.trans h1, by
            show (e.stream.stop d).failure.isSome = true; rw [this.2]; exact h2⟩
        | _ => exact ⟨h1, h2⟩
    · exact h y hy

/-! ## The streams and the silent device between two turns -/

/-- The words of `Proper` and of `Fits` say the same. -/
theorem proper_iff {s : Playback.State lim} (g : Playback.State.Sound s) (k : StreamKey)
    (r : Option Nat) : Proper s.slots s.session k r ↔
      r = if s.holds k then none else Audio.Null.openRate s.session k := by
  have h := Playback.held_iff (k := k) g.owed.keys
  unfold Proper
  rw [← h]
  cases s.holds k <;> simp

/-- The parts of the machine that a fall back concerns, during a turn. -/
structure Whither (w : Turn lim) : Prop where
  fit : Fit w.state.play
  fits : Fits w.state
  parted : Parted w.state.play.session
  known : w.state.play.over = true → w.state.play.session.lost.isSome = true

/-- What an input does to the streams. -/
theorem fitting_take {w : Turn lim} (h : Whither w) (i : Input) :
    Fitting (fun k => (w.state.device.find k).map (·.rate)) (asks w.state.play.session i)
      (w.state.play.step i) :=
  .step h.fit.1 (fun k => (proper_iff h.fit.1 k _).mpr (h.fits k)) i

/-- An input keeps the parts together. -/
theorem Whither.take {w : Turn lim} (h : Whither w) (i : Input) : Whither (w.take i).1 := by
  have f := fitting_take h i
  have hd : (w.take i).1.state.device = w.state.device.perform (w.state.play.step i).silent := by
    show (w.state.push _).device.perform _ = _
    rw [(w.state.push_same _).2.2.2.2.1]
  refine ⟨h.fit.step i, fun k => ?_, ?_, ?_⟩
  · rw [hd, Audio.Null.Device.rate_perform]
    exact (proper_iff (h.fit.step i).1 k _).mp (f.rate k)
  · obtain ⟨evs, he⟩ := f.heard
    show Parted (w.state.play.step i).state.session
    rw [he]
    have h0 : Parted (asks w.state.play.session i) := by
      cases i with
      | request r => exact parted_handle _ h.parted r
      | _ => exact h.parted
    clear f he
    generalize asks w.state.play.session i = s at h0
    induction evs generalizing s with
    | nil => exact h0
    | cons ev evs ih => exact ih _ (parted_event s h0 ev)
  · show (w.state.play.step i).state.over = true → (w.state.play.step i).state.session.lost.isSome = true
    rcases w.state.play.onward_step i with ⟨h1, _, _, h4⟩ | ⟨_, _, _, h4, _⟩
    · exact fun ho => h4 (h.known (h1.symm.trans ho))
    · exact fun _ => h4

/-- The clocks of the silent device do not matter. -/
theorem Fits.advance {s : State lim} (h : Fits s) (wants : StreamKey → Bool) (d : Nat) :
    Fits { s with device := s.device.advance wants d } := by
  intro k
  rw [← h k]
  show ((s.device.advance wants d).find k).map _ = _
  rw [Audio.Null.Device.find_advance, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp]
  split <;> rfl

/-- The parts of a turn keep them together. -/
theorem kept_whither : Kept (lim := lim) Whither where
  feed := fun _ i _ _ h => Turn.feed_keeps (P := Whither) (fun _ i h => h.take i) h i
  mark := fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩
  pass := fun _ _ _ h => ⟨h.fit, h.fits.advance _ _, h.parted, h.known⟩
  connect := fun _ _ _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩
  rest := fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩
  part := fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩
  finish := fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩
  reread := fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩

/-- A turn keeps them together. -/
theorem Whither.step {s : State lim} (r : s.Resting) (h : Whither { state := s }) (t : Nat)
    (e : Event) : Whither (s.step t e) := by
  by_cases hc : s.course = .ended
  · have := (r.after hc t e).1
    generalize s.step t e = w at this
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2, by rw [this]; exact h3,
      by rw [this]; exact h4⟩
  · rw [s.step_eq t e hc]
    have k := kept_whither (lim := lim)
    obtain ⟨_, _, _, e4, e5, _⟩ := s.woken_same t e
    have hw : Whither { state := s.woken t e } := by
      refine ⟨by rw [e4]; exact h.fit, fun k => ?_, by rw [e4]; exact h.parted,
        by rw [e4]; exact h.known⟩
      show ((s.woken t e).device.find k).map _ = if (s.woken t e).play.holds k then _ else
        Audio.Null.openRate (s.woken t e).play.session k
      rw [e4, e5]; exact h.fits k
    have h0 := k.elapse hw (t - s.last)
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0
    have feed : ∀ (w : Turn lim) i, Whither w → Whither (w.feed i) := fun w i h =>
      Turn.feed_keeps (P := Whither) (fun _ i h => h.take i) h i
    refine k.mend (k.expire (k.mend (k.handle h0 e (fun r _ h => ?_) (fun _ h => ?_)
      (fun _ _ _ h => ⟨h.fit, h.fits, h.parted, h.known⟩)
      (fun _ h => ⟨h.fit, h.fits, h.parted, h.known⟩) (fun _ server cookie _ _ h => ?_))))
    · rcases request_eq w r with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e]
      · have := feed _ (.request r) h
        exact ⟨this.fit, this.fits, this.parted, this.known⟩
      · exact ⟨h.fit, h.fits, h.parted, h.known⟩
    · unfold Turn.shutdown
      split
      · exact feeds_requests (P := Whither) (fun w r => feed w _) _ (w := { w with state :=
          { w.state with course := .closing (w.state.now + shutdownLimit) } })
          ⟨h.fit, h.fits, h.parted, h.known⟩
      · exact h
    · have := feed { w with state := w.state.unlink w.state.link } (.reconnect cookie)
        ⟨h.fit, h.fits, h.parted, h.known⟩
      exact ⟨this.fit, this.fits, this.parted, this.known⟩

/-- The streams of a turn are those of `a`, later. -/
def Since (a : Audio.Session lim) (w : Turn lim) : Prop :=
  Whither w ∧ Hears a w.state.play.session

/-- Without a request the streams go on. -/
theorem since_feed {a : Audio.Session lim} {w : Turn lim} (h : Since a w) (i : Input)
    (hi : i.request? = none) : Since a (w.feed i) := by
  have step : ∀ (w : Turn lim) (i : Input), i.request? = none → Since a w →
      Since a (w.take i).1 := fun w i hi h => by
    refine ⟨h.1.take i, h.2.trans ?_⟩
    have := (fitting_take h.1 i).heard
    cases i with
    | request r => cases hi
    | _ => exact this
  have round : ∀ (evs : List Audio.Event) (w : Turn lim), Since a w → Since a (w.round evs).1 := by
    intro evs w h
    unfold Turn.round
    suffices H : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event), Since a x.1 →
        Since a (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
          ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1 from H evs (w, []) h
    intro evs
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun x h => ih _ (step _ _ rfl h)
  exact round _ _ (round _ _ (step w i hi h))

/-- The parts of a turn. -/
theorem kept_since (a : Audio.Session lim) : Kept (Since a) where
  feed := fun _ i hi _ h => since_feed h i hi
  mark := fun w l m h => ⟨kept_whither.mark w l m h.1, h.2⟩
  pass := fun w x d h => ⟨kept_whither.pass w x d h.1, h.2⟩
  connect := fun w s h1 h2 h3 h => ⟨kept_whither.connect w s h1 h2 h3 h.1, h.2⟩
  rest := fun w h1 h2 h => ⟨kept_whither.rest w h1 h2 h.1, h.2⟩
  part := fun w h1 h2 h => ⟨kept_whither.part w h1 h2 h.1, h.2⟩
  finish := fun w d h1 h => ⟨kept_whither.finish w d h1 h.1, h.2⟩
  reread := fun w d h1 h => ⟨kept_whither.reread w d h1 h.1, h.2⟩

/-- A turn in which the app asks nothing, or after the shutdown, keeps the streams. -/
theorem since_step {s : State lim} (r : s.Resting) (h : Whither { state := s }) (t : Nat)
    (e : Event) (he : s.course = .running → (∀ r, e ≠ .request r) ∧ e ≠ .shutdown) :
    Hears s.play.session (s.step t e).state.play.session := by
  by_cases hc : s.course = .ended
  · rw [(r.after hc t e).1]; exact .refl _
  · rw [s.step_eq t e hc]
    have k := kept_since s.play.session
    obtain ⟨_, _, _, e4, e5, _, _, _, e9⟩ := s.woken_same t e
    have hw : Since s.play.session { state := s.woken t e } := by
      refine ⟨⟨by rw [e4]; exact h.fit, fun k => ?_, by rw [e4]; exact h.parted,
        by rw [e4]; exact h.known⟩, by rw [e4]; exact .refl _⟩
      show ((s.woken t e).device.find k).map _ = if (s.woken t e).play.holds k then _ else
        Audio.Null.openRate (s.woken t e).play.session k
      rw [e4, e5]; exact h.fits k
    have h0 := k.elapse hw (t - s.last)
    have hx := (elapse_facts { state := s.woken t e } rfl (t - s.last)).2.2.trans e9
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0 hx
    refine (k.mend (k.expire (k.mend (k.handle h0 e (fun r hr h => ?_) (fun hr h => ?_)
      (fun _ _ _ h => ⟨⟨h.1.fit, h.1.fits, h.1.parted, h.1.known⟩, h.2⟩)
      (fun _ h => ⟨⟨h.1.fit, h.1.fits, h.1.parted, h.1.known⟩, h.2⟩)
      (fun _ server cookie _ _ h => ?_))))).2
    · unfold Turn.request
      split
      · rename_i hr'
        exact absurd hr ((he (hx.symm.trans hr')).1 r)
      · exact ⟨⟨h.1.fit, h.1.fits, h.1.parted, h.1.known⟩, h.2⟩
    · unfold Turn.shutdown
      split
      · rename_i hr'
        exact absurd hr (he (hx.symm.trans hr')).2
      · exact h
    · have := since_feed (w := { w with state := w.state.unlink w.state.link })
        ⟨⟨h.1.fit, h.1.fits, h.1.parted, h.1.known⟩, h.2⟩ (.reconnect cookie) rfl
      exact ⟨⟨this.1.fit, this.1.fits, this.1.parted, this.1.known⟩, this.2⟩

/-! ### How long queued sound waits -/

/-- One session comes from another: what was there keeps its rate and its latency target, and new
streams get new keys. -/
def Steady (a b : Audio.Session lim) : Prop :=
  a.nextKey ≤ b.nextKey ∧ ∀ x ∈ b.entries, a.nextKey ≤ x.key ∨
    ∃ e ∈ a.entries, e.key = x.key ∧ x.stream.spec = e.stream.spec ∧
      x.stream.latency = e.stream.latency

/-- One after the other. -/
theorem Steady.trans {a b c : Audio.Session lim} (h : Steady a b) (g : Steady b c) :
    Steady a c := by
  refine ⟨Nat.le_trans h.1 g.1, fun x hx => ?_⟩
  rcases g.2 x hx with h1 | ⟨y, hy, h1, h2, h3⟩
  · exact .inl (Nat.le_trans h.1 h1)
  · rcases h.2 y hy with g1 | ⟨z, hz, g1, g2, g3⟩
    · exact .inl (h1 ▸ g1)
    · exact .inr ⟨z, hz, g1.trans h1, h2.trans g2, h3.trans g3⟩

/-- One input of the session. -/
theorem steady_step (s : Audio.Session lim) (i : Audio.Input) : Steady s (s.step i).session := by
  refine ⟨s.step_nextKey i, fun x hx => ?_⟩
  rcases s.step_entry i x hx with ⟨e, he, _, hk, f⟩ | ⟨_, _, _, _, hk, _⟩
  · refine .inr ⟨e, he, hk, ?_⟩
    obtain ⟨h1, -⟩ := f { stream := e.stream } rfl
    obtain ⟨a, _, b, -⟩ := Audio.Stream.History.run_config { stream := e.stream }
      (Audio.Session.opsFor e i)
    rw [h1] at a b
    exact ⟨a, b⟩
  · exact .inl (Nat.le_of_eq hk.symm)

/-- Events of a device. -/
theorem Hears.steady {a b : Audio.Session lim} (h : Hears a b) : Steady a b := by
  obtain ⟨evs, rfl⟩ := h
  suffices H : ∀ (evs : List Audio.Event) (s : Audio.Session lim), Steady a s →
      Steady a (evs.foldl (fun s ev => (s.event ev).session) s) from
    H evs a ⟨Nat.le_refl _, fun x hx => .inr ⟨x, hx, rfl, rfl, rfl⟩⟩
  intro evs
  induction evs with
  | nil => exact fun _ h => h
  | cons ev evs ih => exact fun s h => ih _ (h.trans (steady_step s (.device ev)))

/-- One input of the machine. -/
theorem steady_take {w : Turn lim} (h : Whither w) (i : Input) :
    Steady w.state.play.session (w.take i).1.state.play.session := by
  have g := (fitting_take h i).heard.steady
  cases i with
  | request r => exact (steady_step _ (.request r)).trans g
  | _ => exact g

/-- What is known of queued sound that waits: since when, and when the wait ends at the latest,
which is `Wait.limit` and the latency target of the stream after that. -/
def Timely (s : Audio.Session lim) (now : Nat) (a : Alarm) : Prop :=
  a.since ≤ now ∧ a.since + a.what.2.limit ≤ a.due ∧ ∃ e ∈ s.entries, e.key = a.what.1 ∧
    a.due ≤ a.since + (a.what.2.limit +
      Audio.durationOfFrames e.stream.spec.rate e.stream.latency)

/-- More frames take no less time. -/
theorem duration_mono (rate : Nat) {m n : Nat} (h : m ≤ n) :
    Audio.durationOfFrames rate m ≤ Audio.durationOfFrames rate n :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Queued sound is given no more time than that. -/
theorem patience_le {s : State lim} {k : StreamKey} {v : Playback.Wait}
    (h : (k, v) ∈ s.play.waiting) : ∃ e ∈ s.play.session.entries, e.key = k ∧
      s.patience (k, v) ≤ v.limit +
        Audio.durationOfFrames e.stream.spec.rate e.stream.latency := by
  obtain ⟨x, _, rfl, hx⟩ := Playback.State.mem_waiting.mp h
  obtain ⟨_, _, _, _, e, he, hk, _, hv⟩ := Playback.Slot.waits_iff.mp hx
  refine ⟨e, he, hk, ?_⟩
  unfold State.patience
  dsimp only
  rw [← hk, Audio.Session.findKey_of_mem he]
  refine Nat.add_le_add_left (duration_mono _ ?_) _
  split
  · rename_i hm
    subst hm
    have ha := hv.2.2
    unfold Playback.ample Playback.cushion at ha
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha
    have := e.stream.latency_pos
    omega
  · exact Nat.le_refl _

/-- The streams fit together and queued sound waits in time. -/
def Timed (w : Turn lim) : Prop :=
  Whither w ∧ ∀ a ∈ w.state.alarms, Timely w.state.play.session w.state.now a

/-- An input keeps it. -/
theorem Timed.take {w : Turn lim} (h : Timed w) (i : Input) : Timed (w.take i).1 := by
  refine ⟨h.1.take i, fun a ha => ?_⟩
  have hn : (w.take i).1.state.now = w.state.now := (w.fed_take i).same.2.2.1
  have hs := steady_take h.1 i
  rw [hn]
  -- The state in which the waiting sound is looked at.
  let u : State lim := { w.state.push (w.state.play.step i).send with
    play := (w.state.play.step i).state
    device := (w.state.push (w.state.play.step i).send).device.perform (w.state.play.step i).silent }
  have hu : u.alarms = w.state.alarms := w.state.push_alarms _
  have hv : u.now = w.state.now := (w.state.push_same _).2.2.1
  replace ha : a ∈ u.rewatch.alarms := ha
  show Timely u.play.session _ a
  replace hs : Steady w.state.play.session u.play.session := hs
  obtain ⟨⟨k, v⟩, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, hk, hp⟩ := patience_le (s := u) hx
  split
  · rename_i b hb
    have hbx : b.what = (k, v) := by simpa using List.find?_some hb
    obtain ⟨h1, h2, y, hy, hyk, h3⟩ := h.2 b (hu ▸ List.mem_of_find?_eq_some hb)
    rw [hbx] at h2 h3 hyk
    refine ⟨h1, ?_, e, he, by rw [hbx]; exact hk, ?_⟩
    · show b.since + b.what.2.limit ≤ max b.due _
      rw [hbx]; exact Nat.le_trans h2 (Nat.le_max_left _ _)
    · show max b.due _ ≤ b.since + (b.what.2.limit + _)
      rw [hbx]
      rcases hs.2 e he with hf | ⟨z, hz, g1, g2, g3⟩
      · have := Audio.Session.WellFormed.keys_lt w.state.play.session.wf y hy
        rw [hyk, ← hk] at this
        exact absurd this (Nat.not_lt.mpr hf)
      · have : z = y := Audio.Session.eq_of_key w.state.play.session.wf.keys hz hy
          (g1.trans (hk.trans hyk.symm))
        subst this
        rw [← g2, ← g3] at h3
        exact Nat.max_le.mpr ⟨h3, Nat.add_le_add_left hp _⟩
  · refine ⟨Nat.le_of_eq hv, ?_, e, he, hk, ?_⟩
    · exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    · exact Nat.add_le_add_left hp _

/-- The parts of a turn keep it. -/
theorem walks_timed : Walks (lim := lim) Timed where
  feed := fun _ i _ _ _ h => Turn.feed_keeps (P := Timed) (fun _ i h => h.take i) h i
  mark := fun w l h => ⟨kept_whither.mark w l w.state.alarms h.1, h.2⟩
  ring := fun w h => Turn.feeds_keep (P := Timed) (fun _ i h => h.take i) Alarm.input _
    ⟨kept_whither.mark w w.state.watch _ h.1, fun a ha => h.2 a (List.mem_filter.mp ha).1⟩
  pass := fun w x d h => ⟨kept_whither.pass w x d h.1, h.2⟩
  connect := fun w s h1 h2 h3 h => ⟨kept_whither.connect w s h1 h2 h3 h.1, h.2⟩
  rest := fun w h1 h2 h => ⟨kept_whither.rest w h1 h2 h.1, h.2⟩
  part := fun w h1 h2 h => ⟨kept_whither.part w h1 h2 h.1, h.2⟩
  finish := fun w d h1 h => ⟨kept_whither.finish w d h1 h.1, nofun⟩
  reread := fun w d h1 h => ⟨kept_whither.reread w d h1 h.1, h.2⟩

/-- Why a stream was given up without credit, and since when sound waits: in a turn at the time `n`
from the state `s`, every wait began now or was there before; and a stream was given up for want of
credit only if its sound had waited for that before the turn, for `creditLimit` at least. -/
structure Rung (s : State lim) (n : Nat) (w : Turn lim) : Prop where
  now : w.state.now = n
  since : ∀ a ∈ w.state.alarms, a.since + a.what.2.limit ≤ a.due ∧
    (a.since = n ∨ ∃ b ∈ s.alarms, b.what = a.what ∧ b.since = a.since)
  fed : ∀ k, .expire k starved ∈ w.fed →
    ∃ b ∈ s.alarms, b.what = (k, .credit) ∧ b.since + creditLimit ≤ n

/-- An input keeps it, if it gives up no stream without cause. -/
theorem Rung.take {s : State lim} {n : Nat} {w : Turn lim} (h : Rung s n w) (i : Input)
    (hi : ∀ k, i = .expire k starved →
      ∃ b ∈ s.alarms, b.what = (k, .credit) ∧ b.since + creditLimit ≤ n) :
    Rung s n (w.take i).1 := by
  have hn : (w.take i).1.state.now = w.state.now := (w.fed_take i).same.2.2.1
  refine ⟨hn.trans h.now, fun a ha => ?_, fun k hk => ?_⟩
  · let u : State lim := { w.state.push (w.state.play.step i).send with
      play := (w.state.play.step i).state
      device := (w.state.push (w.state.play.step i).send).device.perform
        (w.state.play.step i).silent }
    have hu : u.alarms = w.state.alarms := w.state.push_alarms _
    have hv : u.now = w.state.now := (w.state.push_same _).2.2.1
    replace ha : a ∈ u.rewatch.alarms := ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    split
    · rename_i b hb
      obtain ⟨h1, h2⟩ := h.since b (hu ▸ List.mem_of_find?_eq_some hb)
      exact ⟨Nat.le_trans h1 (Nat.le_max_left _ _), h2⟩
    · exact ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _, .inl (hv.trans h.now)⟩
  · rcases List.mem_append.mp hk with hk | hk
    · exact h.fed k hk
    · exact hi k (List.mem_singleton.mp hk).symm

/-- An input with its answers. -/
theorem Rung.feed {s : State lim} {n : Nat} {w : Turn lim} (h : Rung s n w) (i : Input)
    (hi : ∀ k, i = .expire k starved →
      ∃ b ∈ s.alarms, b.what = (k, .credit) ∧ b.since + creditLimit ≤ n) :
    Rung s n (w.feed i) := by
  have round : ∀ (evs : List Audio.Event) (w : Turn lim), Rung s n w →
      Rung s n (w.round evs).1 := by
    intro evs w h
    unfold Turn.round
    suffices H : ∀ (evs : List Audio.Event) (x : Turn lim × List Audio.Event), Rung s n x.1 →
        Rung s n (evs.foldl (fun (x : Turn lim × List Audio.Event) ev =>
          ((x.1.take (.silent ev)).1, x.2 ++ (x.1.take (.silent ev)).2)) x).1 from H evs (w, []) h
    intro evs
    induction evs with
    | nil => exact fun _ h => h
    | cons ev evs ih => exact fun x h => ih _ (h.take _ nofun)
  exact round _ _ (round _ _ (h.take i hi))

/-- The parts of a turn keep it. -/
theorem walks_rung (s : State lim) (n : Nat) : Walks (Rung s n) where
  feed := fun _ i _ _ hs h => h.feed i fun k e => absurd e (hs k)
  mark := fun _ _ h => ⟨h.now, h.since, h.fed⟩
  ring := fun w h => by
    unfold Turn.expireAlarms
    have h0 : Rung s n { w with state := { w.state with
        alarms := w.state.alarms.filter fun x => w.state.now < x.due } } :=
      ⟨h.now, fun a ha => h.since a (List.mem_filter.mp ha).1, h.fed⟩
    have hl : ∀ a ∈ w.state.alarms.filter (·.due ≤ w.state.now), a ∈ w.state.alarms ∧ a.due ≤ n :=
      fun a ha => ⟨(List.mem_filter.mp ha).1, h.now ▸ of_decide_eq_true (List.mem_filter.mp ha).2⟩
    have hw := h.since
    generalize ({ w with state := _ } : Turn lim) = v at h0 ⊢
    generalize w.state.alarms.filter (·.due ≤ w.state.now) = l at hl ⊢
    induction l generalizing v with
    | nil => exact h0
    | cons a l ih =>
      refine ih _ (h0.feed _ fun k hk => ?_) fun b hb => hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨ha, hd⟩ := hl a List.mem_cons_self
      obtain ⟨h1, h2⟩ := hw a ha
      obtain ⟨⟨j, x⟩, due, since⟩ := a
      cases x with
      | more => cases hk
      | credit =>
        cases hk
        replace h1 : since + creditLimit ≤ due := h1
        replace hd : due ≤ n := hd
        rcases h2 with h2 | ⟨b, hb, h3, h4⟩
        · replace h2 : since = n := h2
          have : 0 < creditLimit := by decide
          omega
        · exact ⟨b, hb, h3, by rw [show b.since = since from h4]; omega⟩
  pass := fun _ _ _ h => ⟨h.now, h.since, h.fed⟩
  connect := fun _ _ _ _ _ h => ⟨h.now, h.since, h.fed⟩
  rest := fun _ _ _ h => ⟨h.now, h.since, h.fed⟩
  part := fun _ _ _ h => ⟨h.now, h.since, h.fed⟩
  finish := fun _ _ _ h => ⟨h.now, nofun, h.fed⟩
  reread := fun _ _ _ h => ⟨h.now, h.since, h.fed⟩

/-- A turn keeps a property that its parts keep, every input keeps, and that looks only at the
clock, the streams, the alarms and the inputs so far. -/
theorem Walks.turn {P : Turn lim → Prop} (k : Walks P)
    (same : ∀ w v : Turn lim, v.state.now = w.state.now → v.state.play = w.state.play →
      v.state.device = w.state.device → v.state.alarms = w.state.alarms → v.fed = w.fed →
      P w → P v)
    (request : ∀ w r, P w → P (w.feed (.request r)))
    (reconnect : ∀ w c, P w → P (w.feed (.reconnect c)))
    {s : State lim} (hc : s.course ≠ .ended) (t : Nat) (e : Event)
    (h : P { state := s.woken t e }) : P (s.step t e) := by
  rw [s.step_eq t e hc]
  have h0 := k.elapse h (t - s.last)
  generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0
  refine k.mend (k.expire (k.mend (k.handle h0 e (fun r _ h => ?_) (fun _ h => ?_)
    (fun _ _ _ h => same w _ rfl rfl rfl rfl rfl h) (fun _ h => same w _ rfl rfl rfl rfl rfl h)
    (fun _ server cookie _ _ h => ?_))))
  · rcases request_eq w r with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e]
    · exact same (w.feed (.request r)) _ rfl rfl rfl rfl rfl (request _ r h)
    · exact same w _ rfl rfl rfl rfl rfl h
  · unfold Turn.shutdown
    split
    · exact feeds_requests request _ (same w _ rfl rfl rfl rfl rfl h)
    · exact h
  · have := reconnect { w with state := w.state.unlink w.state.link } cookie
      (same w _ rfl rfl rfl rfl rfl h)
    exact same (Turn.feed { w with state := w.state.unlink w.state.link } (.reconnect cookie)) _
      rfl rfl rfl rfl rfl this

/-- A turn keeps the waits in time. -/
theorem Timed.step {s : State lim} (r : s.Resting) (h : Timed { state := s }) (t : Nat)
    (e : Event) : Timed { state := (s.step t e).state } := by
  have same : ∀ w v : Turn lim, v.state.now = w.state.now → v.state.play = w.state.play →
      v.state.device = w.state.device → v.state.alarms = w.state.alarms → Timed w → Timed v := by
    intro w v h1 h2 h3 h4 h
    refine ⟨⟨by rw [h2]; exact h.1.fit, fun k => ?_, by rw [h2]; exact h.1.parted,
      by rw [h2]; exact h.1.known⟩, by rw [h1, h2, h4]; exact h.2⟩
    rw [h2, h3]; exact h.1.fits k
  have later : ∀ {n m : Nat} (v : Audio.Session lim) (a : Alarm), n ≤ m → Timely v n a →
      Timely v m a := fun _ _ h ⟨h1, h2⟩ => ⟨Nat.le_trans h1 h, h2⟩
  by_cases hc : s.course = .ended
  · rw [(r.after hc t e).1]
    exact ⟨⟨h.1.fit, h.1.fits, h.1.parted, h.1.known⟩,
      fun a ha => later _ a (Nat.le_add_right _ _) (h.2 a ha)⟩
  · refine same (s.step t e) _ rfl rfl rfl rfl
      (walks_timed.turn (fun w v h1 h2 h3 h4 _ => same w v h1 h2 h3 h4)
        (fun w r h => Turn.feed_keeps (P := Timed) (fun _ i h => h.take i) h _)
        (fun w c h => Turn.feed_keeps (P := Timed) (fun _ i h => h.take i) h _) hc t e ?_)
    obtain ⟨_, _, e3, e4, e5, _⟩ := s.woken_same t e
    refine ⟨⟨by rw [e4]; exact h.1.fit, fun k => ?_, by rw [e4]; exact h.1.parted,
      by rw [e4]; exact h.1.known⟩, ?_⟩
    · show ((s.woken t e).device.find k).map _ = if (s.woken t e).play.holds k then _ else
        Audio.Null.openRate (s.woken t e).play.session k
      rw [e4, e5]; exact h.1.fits k
    · show ∀ a ∈ (s.woken t e).alarms, Timely (s.woken t e).play.session (s.woken t e).now a
      rw [s.woken_alarms, e3, e4]
      exact fun a ha => later _ a (Nat.le_add_right _ _) (h.2 a ha)

/-- What a turn says of the waits. -/
theorem rung_step {s : State lim} (r : s.Resting) (h : Timed { state := s }) (t : Nat)
    (e : Event) : Rung s (s.now + (t - s.last)) (s.step t e) := by
  by_cases hc : s.course = .ended
  · obtain ⟨h1, h2, _⟩ := r.after hc t e
    refine ⟨by rw [h1]; rfl, ?_, by rw [h2]; nofun⟩
    rw [h1]
    exact fun a ha => ⟨(h.2 a ha).2.1, .inr ⟨a, ha, rfl, rfl⟩⟩
  · refine (walks_rung s _).turn (fun w v h1 _ _ h4 h5 h => ⟨by rw [h1]; exact h.now,
      by rw [h4]; exact h.since, by rw [h5]; exact h.fed⟩) (fun w r h => h.feed _ nofun)
      (fun w c h => h.feed _ nofun) hc t e ?_
    refine ⟨(s.woken_same t e).2.2.1, ?_, nofun⟩
    show ∀ a ∈ (s.woken t e).alarms, _
    rw [s.woken_alarms]
    exact fun a ha => ⟨(h.2 a ha).2.1, .inr ⟨a, ha, rfl, rfl⟩⟩

end Keeping

/-! ## No sound, no connection -/

section Lazy

variable {lim : Limits}

/-- A turn in which no stream has ever been started on the server: no socket is asked for. -/
structure Unasked (w : Turn lim) : Prop where
  slots : w.state.play.slots = []
  link : w.state.link = .idle ∨ w.state.link = .gone
  ops : ∀ s, .connect s ∉ w.ops

/-- A request that starts nothing puts no stream on an empty table. -/
theorem slots_request (s : Playback.State lim) (h : s.slots = []) (r : Audio.Request)
    (hr : ∀ id spec cfg, r ≠ .start id spec cfg) : (s.step (.request r)).state.slots = [] := by
  have hn : (s.session.handle r).session.nextKey = s.session.nextKey := by
    rcases s.session.handle_cases r with ⟨_, h2, h3⟩ | ⟨id, spec, cfg, rfl, _, h3⟩ | ⟨e, he, _, h3, _⟩
    · rw [h3, s.session.absent_session h2]
    · exact absurd rfl (hr id spec cfg)
    · rw [h3]; rfl
  have ht : (s.takeIn (.request r)).state.slots = [] := by
    simp only [Playback.State.takeIn]
    rcases Playback.handle_actions s.session r with ho | ⟨_, _, _, h3, _⟩
    · suffices H : ∀ (l : List Audio.Action) (w : Playback.Step lim),
          (∀ x ∈ l, ∀ k i f n c, x ≠ .open k i f n c) → w.state.slots = [] →
          (l.foldl Playback.Step.order w).state.slots = [] from H _ _ ho h
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons x l ih =>
        intro w hl hw
        refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
        rw [Playback.State.order_pass w x (hl x List.mem_cons_self)]
        unfold Playback.Step.pass
        rw [hw]; exact hw
    · exact absurd (hn.symm.trans h3) (Nat.ne_of_lt (Nat.lt_succ_self _))
  unfold Playback.State.step
  rw [Playback.Step.settle_nil _ ht]; exact ht

/-- So does an input with its answers. -/
theorem Unasked.feed {w : Turn lim} (h : Unasked w) (i : Input)
    (hi : ∀ id spec cfg, i ≠ .request (.start id spec cfg)) : Unasked (w.feed i) := by
  have one : ∀ (s : Playback.State lim) (i : Input), s.slots = [] →
      (∀ id spec cfg, i ≠ .request (.start id spec cfg)) → (s.step i).state.slots = [] := by
    intro s i h hi
    by_cases hr : i.request? = none
    · have := Playback.State.no_streams h hr
      unfold Playback.State.step
      rw [Playback.Step.settle_nil _ this]; exact this
    · cases i with
      | request r => exact slots_request s h r fun a b c e => hi a b c (by rw [e])
      | _ => exact absurd rfl hr
  obtain ⟨evs, f⟩ := w.fed_feed i
  refine ⟨?_, by rw [f.same.2.2.2.1]; exact h.link, fun s hs => ?_⟩
  · rw [f.play]
    show (runs (w.state.play.step i).state (evs.map .silent)).slots = []
    have h0 := one _ i h.slots hi
    generalize (w.state.play.step i).state = s at h0
    clear f
    induction evs generalizing s with
    | nil => exact h0
    | cons ev evs ih => exact ih _ (one _ _ h0 nofun)
  · obtain ⟨l, hl, hn⟩ := f.ops
    rw [hl] at hs
    exact (List.mem_append.mp hs).elim (h.ops s) fun hm => nomatch hn _ hm

/-- No part of a turn asks for one. -/
theorem kept_unasked : Kept (lim := lim) Unasked where
  feed := fun _ i hi _ h => h.feed i (by rintro _ _ _ rfl; cases hi)
  mark := fun _ _ _ h => ⟨h.slots, h.link, h.ops⟩
  pass := fun _ _ _ h => ⟨h.slots, h.link, h.ops⟩
  connect := fun _ _ _ hs _ h => absurd h.slots hs
  rest := fun w hl _ h => by rcases h.link with h | h <;> rw [h] at hl <;> cases hl
  part := fun w _ _ h => ⟨h.slots, .inr rfl, fun s hs => by
    obtain hs | hs := List.mem_append.mp hs
    · obtain hs | hs := List.mem_append.mp hs
      · exact h.ops s hs
      · unfold Link.closing at hs
        split at hs
        · cases List.mem_singleton.mp hs
        · cases hs
    · cases List.mem_singleton.mp hs⟩
  finish := fun w _ _ h => ⟨h.slots, .inr rfl, fun s hs => by
    obtain hs | hs := List.mem_append.mp hs
    · obtain hs | hs := List.mem_append.mp hs
      · exact h.ops s hs
      · unfold Link.closing at hs
        split at hs
        · cases List.mem_singleton.mp hs
        · cases hs
    · cases List.mem_singleton.mp hs⟩
  reread := fun w _ hl h => by rcases h.link with h | h <;> rw [h] at hl <;> cases hl

/-- One operation more that is not a connection. -/
theorem Unasked.more {w : Turn lim} (h : Unasked w) (o : Op) (ho : ∀ s, o ≠ .connect s) :
    Unasked { w with ops := w.ops ++ [o] } :=
  ⟨h.slots, h.link, fun s hs => (List.mem_append.mp hs).elim (h.ops s) fun hm =>
    ho s (List.mem_singleton.mp hm).symm⟩

/-- A turn in which no stream is started. -/
theorem unasked_step {s : State lim} (r : s.Resting)
    (h : s.play.slots = [] ∧ (s.link = .idle ∨ s.link = .gone)) (t : Nat) (e : Event)
    (he : ∀ id spec cfg, e ≠ .request (.start id spec cfg)) : Unasked (s.step t e) := by
  by_cases hc : s.course = .ended
  · obtain ⟨h1, _, h3⟩ := r.after hc t e
    refine ⟨by rw [h1]; exact h.1, by rw [h1]; exact h.2, fun x hx => ?_⟩
    rw [h3] at hx
    cases e <;> first | (cases List.mem_singleton.mp hx) | cases hx
  · rw [s.step_eq t e hc]
    have k := kept_unasked (lim := lim)
    obtain ⟨_, _, _, e4, _, e6, _⟩ := s.woken_same t e
    have h0 := k.elapse (w := { state := s.woken t e })
      ⟨by rw [e4]; exact h.1, by rw [e6]; exact h.2, nofun⟩ (t - s.last)
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0
    refine k.mend (k.expire (k.mend (k.handle h0 e (fun r hr h => ?_) (fun _ h => ?_)
      (fun due _ hl h => ?_) (fun _ h => h.more _ nofun) (fun due _ _ hl _ h => ?_))))
    · rcases request_eq w r with ⟨a, e'⟩ | ⟨a, e'⟩ <;> rw [e']
      · exact (h.feed (.request r) fun a b c e' => he a b c (by cases e'; exact hr)).more _ nofun
      · exact h.more _ nofun
    · unfold Turn.shutdown
      split
      · suffices H : ∀ (l : List Audio.Request) (v : Turn lim),
            (∀ r ∈ l, ∃ id drain, r = .stop id drain) → Unasked v →
            Unasked (l.foldl (fun w r => w.feed (.request r)) v) from
          H _ _ (fun r hr => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) ⟨h.slots, h.link, h.ops⟩
        intro l
        induction l with
        | nil => exact fun _ _ h => h
        | cons r l ih =>
          intro v hl hv
          obtain ⟨_, _, rfl⟩ := hl r List.mem_cons_self
          exact ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr)) (hv.feed _ nofun)
      · exact h
    · rcases h.link with h | h <;> rw [h] at hl <;> cases hl
    · rcases h.link with h | h <;> rw [h] at hl <;> cases hl

end Lazy

/-! ## The loss is told -/

section Told

variable {lim : Limits}

/-- Without a connection for good, the driver has been told so; `a` are earlier operations. -/
def Told (a : List Op) (w : Turn lim) : Prop :=
  w.state.link = .gone → w.state.course = .ended ∨ ∃ r, .lost r ∈ a ++ w.ops

/-- The same with more operations. -/
theorem Told.more {a : List Op} {w v : Turn lim} (h : Told a w)
    (hl : v.state.link = .gone → w.state.link = .gone)
    (hc : w.state.course = .ended → v.state.course = .ended) (l : List Op)
    (ho : v.ops = w.ops ++ l) : Told a v := fun hg => (h (hl hg)).imp hc fun ⟨r, hr⟩ =>
  ⟨r, by rw [ho, ← List.append_assoc]; exact List.mem_append_left _ hr⟩

/-- An input keeps it. -/
theorem Told.feed {a : List Op} {w : Turn lim} (h : Told a w) (i : Input) : Told a (w.feed i) := by
  obtain ⟨_, f⟩ := w.fed_feed i
  obtain ⟨l, hl, _⟩ := f.ops
  exact h.more (fun hg => f.same.2.2.2.1 ▸ hg) (fun hc => f.same.2.2.2.2.2.trans hc) l hl

/-- The parts of a turn keep it. -/
theorem kept_told (a : List Op) : Kept (lim := lim) (Told a) where
  feed := fun _ i _ _ h => h.feed i
  mark := fun _ _ _ h => h
  pass := fun _ _ _ h => h
  connect := fun _ _ _ _ _ _ => nofun
  rest := fun _ _ _ _ => nofun
  part := fun _ _ _ _ _ => .inr ⟨_, List.mem_append_right _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  finish := fun _ _ _ _ _ => .inl rfl
  reread := fun _ _ _ _ => nofun

/-- A turn keeps it. -/
theorem told_step {s : State lim} (r : s.Resting) {a : List Op} (h : Told a { state := s })
    (t : Nat) (e : Event) : Told a (s.step t e) := by
  by_cases hc : s.course = .ended
  · intro _; rw [(r.after hc t e).1]; exact .inl hc
  · rw [s.step_eq t e hc]
    have k := kept_told (lim := lim) a
    obtain ⟨_, _, _, _, _, e6, _, _, e9⟩ := s.woken_same t e
    have h0 := k.elapse (w := { state := s.woken t e })
      (h.more (fun hg => e6.symm.trans hg) (fun hc => e9.trans hc) [] rfl) (t - s.last)
    generalize Turn.elapse { state := s.woken t e } (t - s.last) = w at h0
    refine k.mend (k.expire (k.mend (k.handle h0 e (fun r _ h => ?_) (fun _ h => ?_)
      (fun _ _ _ _ => nofun) (fun _ h => h.more id id _ rfl) (fun _ _ _ _ _ _ => nofun))))
    · rcases request_eq w r with ⟨b, e'⟩ | ⟨b, e'⟩ <;> rw [e']
      · exact (h.feed (.request r)).more id id _ rfl
      · exact h.more id id _ rfl
    · unfold Turn.shutdown
      split
      · rename_i hr
        refine feeds_requests (P := Told a) (fun _ r h => h.feed _) _ fun hg => ?_
        exact .inr ((h hg).resolve_left (by rw [hr]; nofun))
      · exact h

end Told

/-! ## Whole histories -/

section Whole

variable {lim : Limits}

/-- What holds after any events. -/
structure Kempt (p : Playback.State lim) (hello : List UInt8) (h : History lim) : Prop where
  resting : h.state.Resting
  whither : Whither { state := h.state }
  timed : ∀ a ∈ h.state.alarms, Timely h.state.play.session h.state.now a
  booked : Booked p hello h
  connects : count Op.connects h.ops +
    connectsLeft h.state.link h.state.again h.state.course ≤ 2
  losses : count Op.losses h.ops + lossesLeft h.state.link h.state.again h.state.course ≤ 1
  ends : count Op.ends h.ops + endsLeft h.state.link h.state.again h.state.course ≤ 1
  told : h.state.link = .gone → h.state.course = .ended ∨ ∃ r, .lost r ∈ h.ops

/-- One event more. -/
theorem Kempt.step {p : Playback.State lim} {hello : List UInt8} {h : History lim}
    (k : Kempt p hello h) (t : Nat) (e : Event) : Kempt p hello (h.step t e) := by
  have add {f : Op → Nat} {g : Link → Bool → Course → Nat} {n : Nat} (b : Budget f g)
      (hn : count f h.ops + g h.state.link h.state.again h.state.course ≤ n) :
      count f (h.step t e).ops + g (h.step t e).state.link (h.step t e).state.again
        (h.step t e).state.course ≤ n := by
    have := b.step k.resting t e
    unfold Within at this
    show count f (h.ops ++ (h.state.step t e).ops) + g (h.state.step t e).state.link _ _ ≤ n
    rw [count_append]
    show _ + _ + g (h.state.step t e).state.link (h.state.step t e).state.again
      (h.state.step t e).state.course ≤ n
    omega
  have w := k.whither.step k.resting t e
  exact ⟨k.resting.step t e, ⟨w.fit, w.fits, w.parted, w.known⟩,
    (Timed.step k.resting ⟨k.whither, k.timed⟩ t e).2, k.booked.step k.resting t e,
    add budget_connects k.connects, add budget_losses k.losses, add budget_ends k.ends,
    told_step (a := h.ops) k.resting (fun hg => (k.told hg).imp_right fun ⟨r, hr⟩ =>
      ⟨r, List.mem_append_left _ hr⟩) t e⟩

/-- Any events more. -/
theorem Kempt.run {p : Playback.State lim} {hello : List UInt8} {h : History lim}
    (k : Kempt p hello h) (es : List (Nat × Event)) : Kempt p hello (h.run es) := by
  induction es generalizing h with
  | nil => exact k
  | cons e es ih => exact ih (k.step e.1 e.2)

/-- A new session. -/
theorem kempt_start {config : Config} {reads : List (Option ByteArray)} {t : Nat} {s : State lim}
    (ok : State.start lim config reads t = .ok s) : ∃ hello,
      Playback.State.start lim config.playback (Address.chooseCookie reads) = .ok (s.play, hello) ∧
      Kempt s.play hello.data.toList { state := s } ∧ s.play.slots = [] ∧ s.link = .idle ∧
      s.play.session = .empty lim := by
  obtain ⟨r, play, hello, hp, e⟩ := State.resting_start ok
  have hs : play.slots = [] ∧ play.session = .empty lim ∧ play.over = false := by
    unfold Playback.State.start at hp
    split at hp
    · cases hp; exact ⟨rfl, rfl, rfl⟩
    · cases hp
    · cases hp
  subst e
  refine ⟨hello, hp, ⟨r, ⟨(r.whole nofun).fit, fun k => ?_, ?_, ?_⟩, nofun, ⟨rfl, fun _ => rfl, nofun,
    fun _ => rfl⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, nofun⟩, hs.1, rfl, hs.2.1⟩
  · show none = if play.holds k then none else Audio.Null.openRate play.session k
    rw [hs.2.1]; split <;> rfl
  · show Parted play.session
    rw [hs.2.1]; nofun
  · show play.over = true → _
    rw [hs.2.2]; nofun

/-- The events of a history one after the other. -/
theorem run_append (h : History lim) (a b : List (Nat × Event)) :
    h.run (a ++ b) = (h.run a).run b := List.foldl_append

/-- The playback machine's own record of these inputs ends in the same state. -/
theorem playback_run (h : Playback.History lim) (is : List Input) :
    (h.run is).state = runs h.state is := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih => exact ih (h.step i)

/-- Counting by 1 and 0 is the length of what is left by a filter. -/
theorem count_filter (f : Op → Nat) (q : Op → Bool) (h : ∀ o, f o = if q o then 1 else 0)
    (l : List Op) : count f l = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show f o + count f l = _
    rw [h, ih, List.filter_cons]
    split
    · rw [List.length_cons, Nat.add_comm]
    · exact Nat.zero_add _

/-- After a loss was told nothing connects any more. -/
theorem Kempt.lost {p : Playback.State lim} {hello : List UInt8} {h : History lim}
    (k : Kempt p hello h) {r : String} (hr : .lost r ∈ h.ops) :
    h.state.link = .gone ∧ ∀ t e s, .connect s ∉ (h.state.step t e).ops := by
  have pos : ∀ (f : Op → Nat) (o : Op) (l : List Op), o ∈ l → f o ≤ count f l := by
    intro f o l ho
    induction l with
    | nil => cases ho
    | cons x l ih =>
      show _ ≤ f x + count f l
      rcases List.mem_cons.mp ho with rfl | ho
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih ho) (Nat.le_add_left _ _)
  have h1 := pos Op.losses _ _ hr
  have h2 := k.losses
  have hg : h.state.link = .gone := by
    cases hl : h.state.link <;> first
      | rfl | (rw [hl] at h2; simp only [lossesLeft] at h2; simp only [Op.losses] at h1; omega)
  refine ⟨hg, fun t e s hs => ?_⟩
  have h3 := budget_connects.step k.resting t e
  unfold Within at h3
  rw [hg] at h3
  have h4 := pos Op.connects _ _ hs
  simp only [connectsLeft, Op.connects] at h3 h4
  omega

/-- The machine after the shutdown began at `t₀`: its clock follows the driver's from there. -/
structure Ending (due t₀ n₀ t : Nat) (s : State lim) : Prop where
  course : s.course = .closing due ∨ s.course = .ended
  last : s.last = t
  later : t₀ ≤ t
  now : s.now = n₀ + (t - t₀)

/-- It goes on so while the clock does not go back. -/
theorem Ending.run {p : Playback.State lim} {hello : List UInt8} {due t₀ n₀ t : Nat} {h : History lim}
    (k : Kempt p hello h) (i : Ending due t₀ n₀ t h.state) (es : List (Nat × Event))
    (hs : (t :: es.map (·.1)).Pairwise (· ≤ ·)) :
    Ending due t₀ n₀ ((es.getLast?.map (·.1)).getD t) (h.run es).state := by
  induction es generalizing h t with
  | nil => exact i
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have hle : t ≤ e.1 := h1 _ List.mem_cons_self
    obtain ⟨_, c2, c3⟩ := clock_step k.resting e.1 e.2
    have := ih (h := h.step e.1 e.2) (t := e.1) (k.step e.1 e.2)
      ⟨bound_step k.resting i.course e.1 e.2, c2, Nat.le_trans i.later hle, by
        show (h.state.step e.1 e.2).state.now = _
        rw [c3, i.now, i.last]
        have := i.later
        omega⟩ h2
    have e' : (((e :: es).getLast?.map (·.1)).getD t) = ((es.getLast?.map (·.1)).getD e.1) := by
      rw [List.getLast?_cons]; cases es.getLast? <;> rfl
    rw [e']; exact this

end Whole

end LeanGtk.Pulse.Loop

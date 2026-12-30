import LeanGtk.Backend.Pulse.Loop
import LeanGtk.Backend.Pulse.Wire.RequestModel
import LeanGtk.Test.Audio
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# The session loop under a scripted driver (Plan.md §4.15 M-10, M-7, M-8, M-11)

`World` is a driver without IO: it carries out the operations of the loop against a model server,
moves bytes in pieces of any size, and has a clock that the test moves. It waits exactly as the
plan of the loop says and counts how often it wakes up. The model server reads whole packets out of
the bytes that arrive, whatever their cuts, answers them, and keeps the sound of every channel.

After every event the driver checks what must always hold (`World.fire`): no deadline is due at
once, writing is only asked for while bytes wait, their number is bounded, a request has exactly
one answer and nothing else has one, and the server never sees a packet it cannot read or sound
beyond its credit.
-/

namespace Tests.Pulse.Loop
open LeanGtk LeanGtk.Pulse LeanGtk.Pulse.Wire LeanGtk.Pulse.Loop Tests.Kit
open LeanGtk.Pulse.Wire.Request (Packet Cookie)

private abbrev Req := LeanGtk.Pulse.Wire.Request
private abbrev App := LeanGtk.Audio.Request

private def lim : Limits := .default

private def mono : Audio.Spec := { rate := 48000, channels := .mono, format := .s16le }

@[noinline] private def ms : Nat := 1000000
@[noinline] private def second : Nat := 1000000000
@[noinline] private def hour : Nat := 3600000000000

/-! ## The model server -/

/-- How a server behaves. -/
private structure Manner where
  /-- There is one. -/
  present : Bool := true
  /-- It takes a connection but the driver never hears of it. -/
  hangs : Bool := false
  /-- It answers these requests. -/
  answers : Req → Bool := fun _ => true
  /-- How many connections it refuses for their cookie. -/
  denies : Nat := 0
  /-- It takes this many bytes in all, then no more. -/
  takes : Option Nat := none
  /-- The first credit of a stream. -/
  credit : UInt32 := 0
  /-- The most bytes that pass at once, each way. -/
  piece : Nat := 65536

/-- A channel, as the server sees it. -/
private structure Voice where
  channel : UInt32
  /-- The synchronisation group: the order in which the streams were started. -/
  group : Nat
  spec : Audio.Spec
  credit : Nat
  got : ByteArray := .empty
  live : Bool := true

private structure Server where
  voices : List Voice := []
  /-- Bytes that are not a whole packet yet. -/
  partly : ByteArray := .empty
  /-- What it says; not yet delivered. -/
  says : ByteArray := .empty
  /-- Every request, the newest first. -/
  log : List Req := []
  /-- The cookies it was shown, the newest first. -/
  cookies : List ByteArray := []
  taken : Nat := 0
  /-- The first thing the client did that it may not do. -/
  fault : Option String := none

private def Server.accuse (s : Server) (what : String) : Server :=
  { s with fault := s.fault <|> some what }

private def framed (payload : Result ByteArray) : ByteArray :=
  match payload with
  | .ok p => (Frame.encodeControl lim p).toOption.getD .empty
  | .error _ => .empty

private def message (m : ServerMessage) : ByteArray := framed (m.encode lim)

private def Server.say (s : Server) (b : ByteArray) : Server := { s with says := s.says ++ b }

private def Server.setVoice (s : Server) (c : UInt32) (f : Voice → Voice) : Server :=
  { s with voices := s.voices.map fun v => if v.channel == c then f v else v }

private def Server.packet (m : Manner) (s : Server) : Packet → Server
  | .audio c d =>
    match s.voices.find? fun v => v.channel == c && v.live with
    | none => s.accuse "sound for a channel that is not open"
    | some v =>
      if d.size > v.credit then s.accuse "more sound than credit"
      else s.setVoice c fun v => { v with credit := v.credit - d.size, got := v.got ++ d }
  | .control tag r =>
    let s := { s with log := r :: s.log }
    let answer (s : Server) (a : Reply) : Server :=
      if m.answers r then s.say (framed (a.encode lim tag)) else s
    match r with
    | .auth cookie =>
      let s := { s with cookies := cookie.bytes :: s.cookies }
      if s.cookies.length ≤ m.denies then s.say (message (.error tag 1)) else answer s (.auth 35)
    | .setClientName _ => answer s (.clientName 7)
    | .create x =>
      if m.answers r then
        let c := UInt32.ofNat (40 + s.voices.length)
        let v : Voice :=
          { channel := c, group := x.syncId, spec := x.spec, credit := m.credit.toNat }
        answer { s with voices := s.voices ++ [v] }
          (.created ⟨c, 7, m.credit, ⟨4194304, 7680, 2, 960⟩, Playback.wireSpec x.spec⟩)
      else s
    | .delete c => answer (s.setVoice c ({ · with live := false })) .ack
    | .latency _ => answer s (.latency ⟨true, 4096, 1024⟩)
    | _ => answer s .ack

/-- The length of the packet at the start, if it is whole. -/
private def whole (b : ByteArray) : Option Nat :=
  if b.size < 20 then none
  else
    let at_ (i : Nat) : Nat := (b[i]?.getD 0).toNat
    let n := 20 + ((at_ 0 * 256 + at_ 1) * 256 + at_ 2) * 256 + at_ 3
    if b.size < n then none else some n

private def Server.read (m : Manner) (s : Server) : Nat → Server
  | 0 => s.accuse "too many packets"
  | fuel + 1 =>
    match whole s.partly with
    | none => s
    | some n =>
      match Packet.decodeAt lim (s.partly.extract 0 n) 0 with
      | .error _ => s.accuse "bytes that are no packet"
      | .ok (p, _) =>
        (Server.packet m { s with partly := s.partly.extract n s.partly.size } p).read m fuel

/-! ## The driver -/

private structure World where
  manner : Manner
  loop : State lim
  clock : Nat
  server : Server := {}
  /-- Events that follow from operations, oldest first. -/
  next : List Event := []
  answers : List (Nat × Answer) := []
  /-- What was reported lost. -/
  lost : List String := []
  positions : Nat := 0
  connects : Nat := 0
  closes : Nat := 0
  ended : Nat := 0
  /-- How often the driver woke up because time was up. -/
  wakes : Nat := 0
  /-- The first broken rule. -/
  wrong : Option String := none
  /-- The cookies the files hold now. -/
  files : List (Option ByteArray) := []

private def isAnswer : Op → Bool
  | .answer _ _ => true
  | _ => false

private def World.op (w : World) : Op → World
  | .connect _ =>
    let w := { w with connects := w.connects + 1 }
    if w.manner.hangs then w
    else { w with next := w.next ++ [if w.manner.present then .opened else .refused "no server"] }
  | .readCookies _ _ => { w with next := w.next ++ [.cookies w.files] }
  | .close =>
    { w with closes := w.closes + 1, next := []
             server := { w.server with says := .empty, partly := .empty } }
  | .answer id a => { w with answers := w.answers ++ [(id, a)] }
  | .position _ _ => { w with positions := w.positions + 1 }
  | .lost r => { w with lost := w.lost ++ [r] }
  | .log _ => w
  | .ended => { w with ended := w.ended + 1 }

/-- One event, and what must hold after any. -/
private def World.fire (w : World) (e : Event) : World :=
  let r := w.loop.step w.clock e
  let plan := r.state.plan
  let count := (r.ops.filter isAnswer).length
  let broken : Option String :=
    if plan.wait = some 0 then some "a deadline that is due at once"
    else if plan.write ∧ r.state.unsentSize = 0 then some "waits to write nothing"
    else if maxUnsent lim < r.state.unsentSize then some "too much waits to be written"
    else if 2 * r.state.unsentSize < r.state.offer.1.size then some "too much is kept that was written"
    else if count ≠ (match e with | .request _ => 1 | _ => 0) then some "number of answers"
    else w.server.fault
  r.ops.foldl World.op { w with loop := r.state, wrong := w.wrong <|> broken }

/-- Moves bytes and events until everybody waits. -/
private def World.move : Nat → World → World
  | 0, w => { w with wrong := w.wrong <|> some "never comes to rest" }
  | fuel + 1, w =>
    match w.next with
    | e :: rest => ({ w with next := rest }.fire e).move fuel
    | [] =>
      let (b, off) := w.loop.offer
      let room := match w.manner.takes with
        | some n => n - w.server.taken
        | none => b.size
      let n := min (min w.manner.piece room) (b.size - off)
      if w.loop.plan.write ∧ n ≠ 0 then
        let s := { w.server with
          partly := w.server.partly ++ b.extract off (off + n), taken := w.server.taken + n }
        ({ w with server := s.read w.manner 1000 }.fire (.wrote n)).move fuel
      else if w.loop.plan.read ∧ w.server.says.size ≠ 0 then
        let n := min w.manner.piece w.server.says.size
        let b := w.server.says.extract 0 n
        let says := w.server.says.extract n w.server.says.size
        ({ w with server := { w.server with says } }.fire (.received b)).move fuel
      else w

private def World.event (w : World) (e : Event) : World := (w.fire e).move 100000

private def World.app (w : World) (r : App) : World := w.event (.request r)

/-- Lets `d` nanoseconds pass, waking up when the plan says. -/
private def World.pass (w : World) (d : Nat) (fuel : Nat := 10000) : World :=
  match fuel with
  | 0 => { w with wrong := w.wrong <|> some "wakes up too often" }
  | fuel + 1 =>
    match w.loop.plan.wait with
    | some n =>
      if n ≤ d then
        ({ w with clock := w.clock + n, wakes := w.wakes + 1 }.event .tick).pass (d - n) fuel
      else { w with clock := w.clock + d }
    | none => { w with clock := w.clock + d }

/-- The server gives credit on a channel. -/
private def World.grant (w : World) (c n : UInt32) : World :=
  let server := w.server.setVoice c fun v => { v with credit := v.credit + n.toNat }
  { w with server := server.say (message (.request c n)) }.move 100000

private def World.got (w : World) (c : UInt32) : ByteArray :=
  match w.server.voices.find? fun v => v.channel == c with
  | some v => v.got
  | none => .empty

private def World.status (w : World) (id : Nat) : Audio.Status :=
  match (w.app (.query id)).answers.getLast? with
  | some (_, .status s) => s
  | _ => {}

private def World.failed (w : World) (id : Nat) (reason : String) : Bool :=
  (w.status id).state == .failed reason

private def cookieBytes : ByteArray := ⟨Array.replicate 256 7⟩

private def config (server : Result Address.Server) : Config :=
  { playback := { client := "demo", stream := "test" }, server, cookiePaths := ["/c"] }

private def server : Result Address.Server := Address.Server.ofPath "/run/pulse/native"

private def begun (manner : Manner) (server : Result Address.Server := server)
    (cookie : Option ByteArray := some cookieBytes) : Option World :=
  match State.start lim (config server) [cookie] (5 * second) with
  | .ok loop => some { manner, loop, clock := 5 * second, files := [cookie] }
  | .error _ => none

private def withWorld (w : Option World) (test : World → Bool) : Bool :=
  match w with
  | some w => test w
  | none => false

private def World.good (w : World) : Bool := w.wrong.isNone && w.server.fault.isNone

/-- `n` frames of 16-bit mono, numbered from `from_`. -/
private def tone (from_ n : Nat) : ByteArray :=
  n.fold (fun i _ b => (b.push (UInt8.ofNat ((from_ + i) % 256))).push
    (UInt8.ofNat ((from_ + i) / 256 % 256))) .empty

/-- A latency target of one frame, so that no sound is held back until there is more. -/
private def prompt : Audio.StreamConfig := { latency := 22676 }

/-! ## Scripted sessions -/

/-- The usual course, whatever the size of the reads and writes. -/
private def honest (piece : Nat) : Bool :=
  withWorld (begun { credit := 1000, piece }) fun w =>
    let quiet := (w.pass hour)
    let lazy_ := quiet.connects == 0 && quiet.wakes == 0 && quiet.loop.plan == {}
    let w := (w.app (.start 1 mono prompt)).app (.write 1 (tone 0 1000))
    let first := w.got 40 == tone 0 500 && w.connects == 1 && (w.status 1).state == .playing
    let w := w.grant 40 400
    let still := w.pass hour
    -- The stream plays and waits for credit: the server wakes us, not the clock.
    let sleeps := still.wakes == 0 && still.loop.plan == { read := true }
    let w := (w.event (.measure 1)).grant 40 4000
    let w := w.app (.stop 1)
    let over := w.pass hour
    lazy_ && first && sleeps && w.positions == 1 && w.got 40 == tone 0 1000 && w.good &&
      (w.status 1).state == .closed && (w.status 1).delivered == 1000 && w.lost.isEmpty &&
      w.server.log.take 2 == [.delete 40, .drain 40] && w.loop.play.slots.isEmpty &&
      over.wakes == 0 && over.loop.plan == { read := true } && over.good

/-- A silent stream: started, written, and played by nobody at its own pace. -/
private def World.playsOn (w : World) (id : Nat) (reason : String) : Bool :=
  let before := w.status id
  let after := (w.pass (10 * ms)).status id
  let done := w.pass second
  let quiet := done.app (.pause id true)
  let rest := quiet.pass hour
  before.queued ≥ 480 && after.accepted == before.accepted && after.queued < before.queued &&
    after.delivered + after.queued == before.delivered + before.queued &&
    (done.status id).queued == 0 && done.failed id reason && done.lost == [reason] &&
    done.wakes ≤ w.wakes + 60 && rest.wakes == quiet.wakes && rest.loop.plan == {} && done.good

private def noServer : Bool :=
  withWorld (begun { present := false }) (fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 2000))
    w.playsOn 1 "no server" && w.connects == 1 &&
      -- A later stream does not connect again.
      ((w.app (.start 2 mono)).connects == 1 && (w.app (.start 2 mono)).failed 2 "no server")) &&
  withWorld (begun {} (.error (.notFound "server"))) fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 2000))
    w.playsOn 1 "not found: server" && w.connects == 0 && w.closes == 0

/-- A server that takes the connection and says nothing, and one that never takes it. -/
private def silentServer : Bool :=
  [({ answers := fun _ => false } : Manner), { hangs := true }].all fun manner =>
    withWorld (begun manner) fun w =>
      let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 2000))
      let early := w.pass (connectLimit - 1)
      let w := w.pass connectLimit
      early.lost.isEmpty && early.wakes == 0 && (early.status 1).queued == 2000 &&
        (early.status 1).state == .starting && w.closes == 1 && w.playsOn 1 unanswered

/-- A server that stops reading: the loop waits, then gives it up. -/
private def stopsReading : Bool :=
  withWorld (begun { credit := 100000, takes := some 1500 }) fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 6000))
    let waits := w.loop.plan.write && w.loop.plan.read && w.loop.unsentSize ≠ 0
    let early := w.pass (writeLimit - 1)
    let w := w.pass writeLimit
    waits && early.wakes == 0 && early.lost.isEmpty && w.lost == [stuck] && w.closes == 1 &&
      w.loop.unsentSize == 0 && w.loop.link == .gone && w.failed 1 stuck && w.good

/-! ### A stalled server at the limit (Plan.md §4.1 S-7, review/PLAN.md §7c) -/

private def tight : Limits := { lim with audioQueue := 100, audioStreams := 1 }

/-- A session with one open stream and much credit. The server has read all so far. -/
private def fresh : Option (State tight) := do
  let s ← (State.start tight (config server) [some cookieBytes] 0).toOption
  let spec : Audio.Spec := { mono with rate := 8000,format := .u8 }
  let step (s : State tight) (e : Event) := (s.step 0 e).state
  let all (s : State tight) := step s (.wrote s.unsentSize)
  let reply (tag : UInt32) (r : Reply) := Event.received (framed (r.encode lim tag))
  let s := step (step s (.request (.start 0 spec { latency := 2000000, maxQueue := 10000000 }))) .opened
  let s := step (all s) (reply 1 (.auth 35))
  let s := step (all s) (reply 2 (.clientName 1))
  let s := all (step s (reply 3
    (.created ⟨40, 7, 4000000000, ⟨4194304, 7680, 2, 960⟩, Playback.wireSpec spec⟩)))
  if s.unsentSize = 0 ∧ s.link.isOpen then some s else none

/-- What a server got that read these bytes: the sound, if all of it is whole packets. -/
private def heard (b : ByteArray) : Nat → ByteArray → Option ByteArray
  | 0, _ => none
  | fuel + 1, sound =>
    if b.isEmpty then some sound
    else do
      let (p, rest) ← match whole b with
        | some n => (Packet.decodeAt tight (b.extract 0 n) 0).toOption.map fun r => (r.1, b.extract n b.size)
        | none => none
      heard rest fuel (match p with | .audio _ d => sound ++ d | .control _ _ => sound)

/-- Sound of one byte for each frame. -/
private def ramp (from_ n : Nat) : ByteArray := ⟨((List.range n).map fun i => UInt8.ofNat ((from_+i)%251)).toArray⟩

/-- The program writes sound that nobody reads, until exactly `goal` bytes would wait. The result has the state, the
last operations and the number of frames. A packet has 20 bytes beside its sound. -/
private def fillTo (s : State tight) (goal : Nat) : State tight × List Op × Nat :=
  let write (s : State tight) (from_ n : Nat) := s.step 0 (.request (.write 0 (ramp from_ n)))
  let count := goal/100 - 1
  let s := count.fold (fun i _ s => (write s (80*i) 80).state) s
  -- The rest is between one and two packets of 80 frames.
  let frames := goal - s.unsentSize - 40
  let half := frames/2
  let s := (write s (80*count) half).state
  let r := write s (80*count+half) (frames-half)
  (r.state,r.ops,80*count+frames)

private def reported : List Op → List String
  | [] => []
  | .lost r :: rest => r :: reported rest
  | _ :: rest => reported rest

/-- The server takes nothing while `maxUnsent + 1 - below` bytes gather. Up to the limit the session waits. The
server then takes a few bytes just before the time is up, which gives it the whole time again, and then takes the
rest: it has every byte in order. If it takes nothing more, the session ends when the time is up. One byte over the
limit ends the session at once, and nothing is kept.
Mutations: a limit of one byte more or less, and a deadline that a few bytes do not move. -/
private def stalled (below : Nat) : Bool := Option.isSome do
  let s ← fresh
  let goal := maxUnsent tight + 1 - below
  let (s, ops, frames) := fillTo s goal
  if below = 0 then
    guard (s.link == .gone && s.unsentSize == 0 && s.offer.1.isEmpty && reported ops == [stuck])
  else
    guard (s.link.isOpen && s.unsentSize == goal && s.plan.write && (reported ops).isEmpty)
    let offered (s : State tight) := s.offer.1.extract s.offer.2 s.offer.1.size
    let few := 7
    let first := (offered s).extract 0 few
    let s := (s.step (writeLimit - 1) (.wrote few)).state
    guard (s.link.isOpen && s.unsentSize == goal - few)
    -- The time runs anew from the bytes that were taken.
    let late := s.step (2 * writeLimit - 2) .tick
    guard (late.state.link.isOpen && late.state.unsentSize == goal - few)
    let over := s.step (2 * writeLimit - 1) .tick
    guard (over.state.link == .gone && over.state.unsentSize == 0 && reported over.ops == [stuck])
    let rest := offered late.state
    let done := (late.state.step (2 * writeLimit - 2) (.wrote rest.size)).state
    guard (done.link.isOpen && done.unsentSize == 0 && !done.plan.write)
    guard ((first ++ rest).size == goal && heard (first ++ rest) 1000 .empty == some (ramp 0 frames))
    -- It goes on: the next sound waits to be written.
    let more := (done.step (2 * writeLimit - 2) (.request (.write 0 (ramp 0 80)))).state
    guard (more.unsentSize == 100 && more.link.isOpen)

/-- A small limit on what waits, and a server that reads nothing after the handshake. -/
private def tooMuch : Bool :=
  let small : Limits := { lim with audioQueue := 100, audioStreams := 1 }
  match State.start small (config server) [some cookieBytes] 0 with
  | .error _ => false
  | .ok s =>
    let spec : Audio.Spec := { mono with rate := 8000 }
    let hear (s : State small) (b : ByteArray) := (s.step 0 (.received b)).state
    let s := (s.step 0 (.request (.start 0 spec { latency := 2000000, maxQueue := 10000000 }))).state
    let s := (s.step 0 .opened).state
    let reply (tag : UInt32) (r : Reply) := framed (r.encode lim tag)
    let s := hear s (reply 1 (.auth 35) ++ reply 2 (.clientName 1))
    let s := hear s (reply 3
      (.created ⟨40, 7, 4000000000, ⟨4194304, 7680, 2, 960⟩, Playback.wireSpec spec⟩))
    let step (x : State small × Nat) (_ : Nat) : State small × Nat :=
      let r := x.1.step 0 (.request (.write 0 (tone 0 80)))
      (r.state, max x.2 r.state.unsentSize)
    let (s, most) := (List.range 500).foldl step (s, 0)
    maxUnsent small == 66336 && 60000 < most && most ≤ maxUnsent small &&
      s.link == .gone && s.unsentSize == 0 && s.play.session.lost == some stuck

/-- The connection breaks while a stream plays: the queue and the counters go on. -/
private def breaks : Bool :=
  withWorld (begun { credit := 1000 }) fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 5000))
    let w := (w.app (.start 2 mono)).app (.pause 2 true)
    [(none, "the sound server closed the connection"), (some "broken pipe", "broken pipe")].all
      fun (error, reason) =>
        let x := w.event (.closed error)
        let s := x.status 1
        s.accepted == 5000 && s.delivered == 500 && s.queued == 4500 && s.dropped == 0 &&
          x.playsOn 1 reason && x.closes == 1 && x.failed 2 reason &&
          -- Late events of the driver do nothing.
          ([.opened, .received (message (.killed 40)), .closed none, .refused "x", .wrote 9,
            .cookies [], .tick] : List Event).all fun e =>
              (x.event e).lost == [reason] && (x.event e).failed 1 reason && (x.event e).good

private def bothCookies (w : World) (second_ : ByteArray) : Bool :=
  w.server.cookies == [second_, ⟨Array.replicate 256 0⟩]

private def deniedOnce : Bool :=
  withWorld (begun { denies := 1, credit := 1000 } (cookie := none)) (fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 500))
    let waits := w.connects == 1 && w.closes == 1 && w.lost.isEmpty &&
      (w.status 1).state == .starting && w.loop.plan == { wait := some retryWait }
    -- The server has written its cookie file in the meantime.
    let a := w.pass second
    let b := { w with files := [some cookieBytes] }.pass second
    waits && a.connects == 2 && a.got 40 == tone 0 500 && a.lost.isEmpty && a.good &&
      bothCookies a ⟨Array.replicate 256 0⟩ && b.got 40 == tone 0 500 && b.good &&
      bothCookies b cookieBytes) &&
  withWorld (begun { denies := 2 } (cookie := none)) (fun w =>
    let w := ((w.app (.start 1 mono)).app (.write 1 (tone 0 2000))).pass retryWait
    w.connects == 2 && w.closes == 2 && w.lost.length == 1 && w.playsOn 1 (w.lost.headD "")) &&
  -- With a real cookie there is no second attempt.
  withWorld (begun { denies := 1 }) fun w =>
    let w := w.app (.start 1 mono)
    w.connects == 1 && w.lost.length == 1 && w.good

/-- A stream whose request is not answered is given up; the others go on. -/
private def giveUp : Bool :=
  withWorld (begun { answers := fun | .create _ => false | _ => true }) (fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 2000))
    let early := w.pass (answerLimit - 1)
    let w := w.pass answerLimit
    let reason := late .create
    early.wakes == 0 && (early.status 1).state == .starting && w.failed 1 reason &&
      w.lost.isEmpty && w.closes == 0 && w.good &&
      ((w.pass second).status 1).queued == 0 &&
      -- It is given up once, and then nobody waits.
      (((w.app (.pause 1 true)).pass hour).loop.plan == { read := true })) &&
  withWorld (begun { credit := 1000, answers := fun | .drain _ => false | _ => true }) fun w =>
    let w := ((w.app (.start 1 mono)).app (.write 1 (tone 0 300))).app (.stop 1)
    let limit := drainLimit + 80 * ms
    let early := w.pass (limit - 1)
    let w := w.pass limit
    early.wakes == 0 && early.loop.play.slots.length == 1 && w.loop.play.slots.isEmpty &&
      w.server.log.head? == some (.delete 40) && w.lost.isEmpty && w.good &&
      w.loop.play.session.deviceStreams == 0

/-- After the end: nothing to wait for, and every request is refused. -/
private def World.isOver (w : World) : Bool :=
  let requests : List App := [.start 5 mono, .write 1 (tone 0 5), .query 1, .stop 1, .flush 1]
  let after := requests.foldl World.app { w with answers := [] }
  let after := (after.event (.measure 1)).event .shutdown
  w.ended == 1 && w.loop.plan == {} && w.good && after.good && after.loop.plan == {} &&
    after.ended == 1 && after.connects == w.connects &&
    after.answers == requests.map fun r => (r.id, .refused shutDown)

private def shutting : Bool :=
  -- Nothing was ever started.
  withWorld (begun {}) (fun w => (w.event .shutdown).isOver && w.connects == 0) &&
  -- During playback: the rest is played, then the socket is closed.
  withWorld (begun { credit := 1000 }) (fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 800))
    let w := ((w.app (.start 2 mono)).app (.write 2 (tone 0 800))).app (.pause 2 true)
    let w := w.event .shutdown
    let going := w.ended == 0 && !w.loop.plan.write && w.loop.plan.wait == some shutdownLimit &&
      (w.app (.query 1)).answers.getLast? == some (1, .refused shutDown)
    let done := w.grant 40 1000
    going && done.isOver && done.got 40 == tone 0 800 && done.closes == 1 &&
      -- Without more credit the time runs out.
      (w.pass (shutdownLimit - 1)).ended == 0 && (w.pass shutdownLimit).isOver &&
      (w.pass shutdownLimit).closes == 1) &&
  -- During the handshake: a server that says nothing cannot hold the app.
  withWorld (begun { answers := fun _ => false }) (fun w =>
    let w := ((w.app (.start 1 mono)).app (.write 1 (tone 0 800))).event .shutdown
    w.ended == 0 && (w.pass (shutdownLimit - 1)).ended == 0 && (w.pass shutdownLimit).isOver) &&
  withWorld (begun { answers := fun _ => false }) (fun w =>
    ((w.app (.start 1 mono)).event .shutdown).isOver) &&
  -- On the silent device there is nothing to wait for.
  withWorld (begun { present := false }) fun w =>
    (((w.app (.start 1 mono)).app (.write 1 (tone 0 800))).event .shutdown).isOver

/-- A clock that jumps. -/
private def clocks : Bool :=
  withWorld (begun { credit := 1000 }) (fun w =>
    let w := (w.app (.start 1 mono prompt)).app (.write 1 (tone 0 800))
    let jumped := { w with clock := w.clock + hour }.event .tick
    let back := { w with clock := 0 }.event .tick
    jumped.lost.isEmpty && jumped.good && jumped.wakes == 0 && (jumped.status 1).queued == 300 &&
      back.lost.isEmpty && back.good && (back.grant 40 1000).got 40 == tone 0 800) &&
  -- Backwards during the handshake: the deadline comes all the same.
  withWorld (begun { answers := fun _ => false }) (fun w =>
    let w := ((w.app (.start 1 mono prompt)).pass second).event .tick
    let w := { w with clock := 0 }.event .tick
    w.loop.plan.wait == some (connectLimit - second) && w.lost.isEmpty &&
      (w.pass (connectLimit - second)).lost == [unanswered]) &&
  -- An hour on the silent device is one underrun, and no sound is lost.
  withWorld (begun { present := false }) fun w =>
    let w := (w.app (.start 1 mono prompt)).app (.write 1 (tone 0 800))
    let w := { w with clock := w.clock + hour }.event .tick
    let s := w.status 1
    s.delivered == 800 && s.queued == 0 && s.underruns == 1 && w.good

/-- Sound shorter than the latency target is sent after its own length and 10 ms; an app that
writes at the pace of the sound is not cut short; and with no frame queued nobody wakes. -/
private def held : Bool :=
  withWorld (begun { credit := 20000 }) (fun w =>
    let w := w.app (.start 1 mono)
    let idle := w.pass hour
    let w := w.app (.write 1 (tone 0 960))
    let wait := 20 * ms + holdMargin
    let early := w.pass (wait - 1)
    let done := w.pass wait
    idle.wakes == 0 && w.loop.plan.wait == some wait && (early.got 40).size == 0 &&
      done.got 40 == tone 0 960 && done.wakes == 1 && (done.pass hour).wakes == 1 && done.good) &&
  withWorld (begun { credit := 20000 }) fun w =>
    -- Display frames: 800 frames every sixtieth of a second. The fifth write is enough.
    let (w, got) := (List.range 8).foldl (init := (w.app (.start 1 mono), []))
      fun (w, got) k =>
        let w := w.app (.write 1 (tone (800 * k) 800))
        (w.pass (second / 60), got ++ [(w.got 40).size / 1600])
    got == [0, 0, 0, 0, 5, 6, 7, 8] && w.wakes == 0 && w.good

/-- A server that never gives credit loses the stream after 5 s and the latency target. A pause, and
a server that took some sound and then no more, are no reason. -/
private def noCredit : Bool :=
  withWorld (begun { credit := 0 }) (fun w =>
    let w := (w.app (.start 1 mono)).app (.write 1 (tone 0 4000))
    let limit := creditLimit + 80 * ms
    let early := w.pass (limit - 1)
    let gone := w.pass limit
    let done := gone.pass second
    let paused := ((w.pass second).app (.pause 1 true)).pass hour
    -- The time begins anew with the pause.
    let again := paused.app (.pause 1 false)
    early.wakes == 0 && (early.status 1).state == .playing && gone.failed 1 starved &&
      gone.lost.isEmpty && gone.closes == 0 && gone.server.log.head? == some (.delete 40) &&
      (done.status 1).delivered == 4000 && (done.status 1).underruns == 1 &&
      (done.pass hour).wakes == done.wakes && paused.wakes == 0 &&
      (paused.status 1).state == .paused && ((again.pass (limit - 1)).status 1).state == .playing &&
      (again.pass limit).failed 1 starved && done.good) &&
  withWorld (begun { credit := 1000 }) fun w =>
    let w := ((w.app (.start 1 mono prompt)).app (.write 1 (tone 0 2000))).pass hour
    w.wakes == 0 && (w.status 1).state == .playing

/-- An open stream on the silent device that the app does not feed: one underrun, then rest. -/
private def unfed : Bool :=
  withWorld (begun { credit := 1000 }) fun w =>
    let w := (w.app (.start 1 mono prompt)).app (.write 1 (tone 0 1500))
    let w := (w.event (.closed none)).pass second
    let rest := w.pass hour
    let more := (rest.app (.write 1 (tone 0 480))).pass second
    (w.status 1).queued == 0 && (w.status 1).underruns == 1 && rest.wakes == w.wakes &&
      rest.loop.plan == {} && (rest.status 1).underruns == 1 &&
      (more.status 1).delivered == 1980 && (more.status 1).underruns == 2 &&
      (more.pass hour).wakes == more.wakes && more.good

/-! ## Conformance (M-11) -/

/-- The scripts of the conformance suite through the loop and the model server, which grants
what the device of the script wants. The sound is that of the script and of the capture
device. -/
private def conforms (piece : Nat) : Bool :=
  LeanGtk.Test.Audio.Script.all.all fun script =>
    withWorld (begun { piece }) fun w =>
      let start := w.clock
      let w := script.cues.foldl (init := w) fun w (t, cue) =>
        let w := w.pass (start + t - w.clock)
        match cue with
        | .ask q => w.app q
        | .want id frames =>
          match w.loop.play.session.find id with
          | none => { w with wrong := some "no such stream" }
          | some e =>
            match w.server.voices.find? fun v => v.group == e.key with
            | some v => w.grant v.channel (UInt32.ofNat (v.spec.bytesOfFrames frames))
            | none => { w with wrong := some "no such channel" }
      let sound := script.sound.map fun (id, want) =>
        -- The script starts its streams in the order of their ids.
        match w.server.voices.find? fun v => v.group == id with
        | some v => v.got == want
        | none => false
      let same := match LeanGtk.Test.Audio.replay .credit script.cues with
        | .error _ => false
        | .ok o => script.sound.all fun (id, _) =>
          match o.pcm id, w.server.voices.find? fun v => v.group == id with
          | .ok p, some v => p.bytes == v.got
          | _, _ => false
      w.good && w.lost.isEmpty && sound.all id && same &&
        script.final.all fun (id, want) => w.status id == want

/-! ## Random schedules -/

private abbrev Move := Nat × Nat × Nat

/-- Any app, any server, any clock. `World.fire` checks the rules after every event; at the end
the session shuts down in time whatever the server does. -/
private def schedule (input : (Nat × Nat) × List Move) : Bool :=
  let ((kind, piece), moves) := input
  let manner : Manner := match kind with
    | 0 => { credit := 3000 }
    | 1 => { credit := 500, denies := 1 }
    | 2 => { credit := 500, takes := some (400 + 20 * piece) }
    | 3 => { answers := fun | .create _ => false | _ => true }
    | 4 => { credit := 2000, answers := fun | .drain _ | .cork _ _ => false | _ => true }
    | 5 => { present := false }
    | _ => { credit := 700 }
  let manner := { manner with piece := piece + 1 }
  withWorld (begun manner (cookie := if kind = 1 then none else some cookieBytes)) fun w =>
    let w := moves.foldl (init := w) fun w (kind, a, b) =>
      let id := a % 3
      match kind with
      | 0 => w.app (.start id mono (if b % 2 == 0 then {} else prompt))
      | 1 | 2 => w.app (.write id (tone 0 (b % 900)))
      | 3 => w.grant (UInt32.ofNat (40 + a)) (UInt32.ofNat b)
      | 4 => w.pass (b * ms)
      | 5 => w.pass (b * 1000)
      | 6 => w.app (.pause id (b % 2 == 0))
      | 7 => w.app (.stop id (b % 2 == 0))
      | 8 => if b % 7 == 0 then w.event (.closed none) else w.event (.measure id)
      | 9 => { w with clock := w.clock - b * ms }.event .tick
      | _ => w.app (.flush id)
    let ended := (w.event .shutdown).pass shutdownLimit
    w.good && ended.isOver && ended.lost.length ≤ 1 && ended.connects ≤ 2

private def genSchedule : Gen ((Nat × Nat) × List Move) := do
  return ((← Gen.nat 6, ← Gen.nat 300),
    ← Gen.listOf 40 (do return (← Gen.nat 10, ← Gen.nat 3, ← Gen.nat 3000)))

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let fixed : List (String × (Unit → Bool)) := [
    ("start, play, drain, delete", fun _ => honest 65536),
    ("one byte at a time", fun _ => honest 1),
    ("no server", fun _ => noServer),
    ("a server that says nothing", fun _ => silentServer),
    ("a server that stops reading", fun _ => stopsReading),
    ("more waits than allowed", fun _ => tooMuch),
    ("a stalled server, one byte below the limit", fun _ => stalled 2),
    ("a stalled server, at the limit", fun _ => stalled 1),
    ("a stalled server, one byte over the limit", fun _ => stalled 0),
    ("the connection breaks", fun _ => breaks),
    ("access denied", fun _ => deniedOnce),
    ("a stream without an answer", fun _ => giveUp),
    ("shutdown", fun _ => shutting),
    ("a clock that jumps", fun _ => clocks),
    ("sound held back", fun _ => held),
    ("a server without credit", fun _ => noCredit),
    ("a stream that is not fed", fun _ => unfed),
    ("conformance", fun _ => conforms 65536),
    ("conformance in small pieces", fun _ => conforms 13)]
  let mut n := 0
  for (label, ok) in fixed do
    n := n + (← expect label (ok ()))
  let a ← check "random schedules keep the rules" genSchedule schedule trials
  return n + a

/-- The session loop under a scripted driver: scripts and a property. -/
def suite : Suite where
  name := "pulse.loop"
  run := checks 40

end Tests.Pulse.Loop

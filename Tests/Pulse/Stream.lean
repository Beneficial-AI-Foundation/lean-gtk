import LeanGtk.Backend.Pulse.Stream
import LeanGtk.Backend.Pulse.Wire.RequestModel
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Playback streams against a model server (Plan.md §4.15 M-7 (b)–(d), M-8, M-10)

The model server reads what the machine sends with `Request.Packet.decodeAt` and answers with
`ServerMessage.encode` and `Reply.encode`. It keeps its own account of every channel: the credit
it gave, whether the channel is open, and the sound that arrived; it notes the first thing a
client may not do (`Server.fault`). The scripted sessions cover creation, credit of every size,
pause, flush, drain, kills, refusals and the loss of the device; the random ones compare the
sound that arrived with a queue of frames kept by the test.
-/

namespace Tests.Pulse.Stream
open LeanGtk LeanGtk.Pulse.Wire LeanGtk.Pulse.Playback Tests.Kit
open LeanGtk.Pulse.Wire.Request (Packet Cookie)

private abbrev Req := LeanGtk.Pulse.Wire.Request
private abbrev App := LeanGtk.Audio.Request
private abbrev Act := LeanGtk.Audio.Action

private def lim : Limits := .default

private def mono : Audio.Spec := { rate := 48000, channels := .mono, format := .s16le }
private def stereo : Audio.Spec := { rate := 44100, channels := .stereo, format := .s16le }

/-- A latency target of one frame, so that no sound is held back until there is more. -/
private def prompt : Audio.StreamConfig := { latency := 22676 }

/-! ## The model server -/

/-- A stream as the server sees it. -/
private structure Voice where
  channel : UInt32
  spec : Audio.Spec
  asked : Request.Stream
  credit : Nat
  got : ByteArray := .empty
  open_ : Bool := true

private structure Server where
  voices : List Voice := []
  /-- Requests not answered, oldest first. -/
  pending : List (UInt32 × Req) := []
  /-- Every request, oldest first. -/
  log : List Req := []
  next : UInt32 := 40
  /-- The first thing the client did that it may not do. -/
  fault : Option String := none

private def Server.accuse (s : Server) (what : String) : Server :=
  { s with fault := s.fault <|> some what }

private def Server.voice? (s : Server) (c : UInt32) : Option Voice :=
  s.voices.find? fun v => v.channel == c && v.open_

private def Server.setVoice (s : Server) (c : UInt32) (f : Voice → Voice) : Server :=
  { s with voices := s.voices.map fun v => if v.channel == c && v.open_ then f v else v }

private def channelOf : Req → Option UInt32
  | .delete c | .cork c _ | .flush c | .drain c | .latency c => some c
  | _ => none

private def Server.packet (s : Server) : Packet → Server
  | .audio c d =>
    match s.voice? c with
    | none => s.accuse "audio for a channel that is not open"
    | some v =>
      if d.size > v.credit then s.accuse "more audio than credit"
      else if d.size % v.spec.frameBytes ≠ 0 then s.accuse "part of a frame"
      else if d.size = 0 ∨ d.size > 65536 then s.accuse "size of an audio packet"
      else s.setVoice c fun v => { v with credit := v.credit - d.size, got := v.got ++ d }
  | .control tag r =>
    let s := { s with pending := s.pending ++ [(tag, r)], log := s.log ++ [r] }
    match channelOf r with
    | none => s
    | some c =>
      if (s.voice? c).isNone then s.accuse "a request for a channel that is not open"
      else match r with
        | .delete _ => s.setVoice c ({ · with open_ := false })
        | _ => s

private def Server.read (s : Server) (b : ByteArray) (start fuel : Nat) : Server :=
  match fuel with
  | 0 => s.accuse "too many packets"
  | fuel + 1 =>
    if start ≥ b.size then s
    else match Packet.decodeAt lim b start with
      | .error _ => s.accuse "bytes that are no packet"
      | .ok (p, next) => (s.packet p).read b next fuel

private def framed (payload : Result ByteArray) : ByteArray :=
  match payload with
  | .ok p => (Frame.encodeControl lim p).toOption.getD .empty
  | .error _ => .empty

private def says (m : ServerMessage) : ByteArray := framed (m.encode lim)

private def replies (tag : UInt32) (r : Reply) : ByteArray := framed (r.encode lim tag)

private def createdOn (c : UInt32) (spec : SampleSpec) (credit : UInt32) : Reply :=
  .created ⟨c, 7, credit, ⟨4194304, 7680, 2, 960⟩, spec⟩

private def position : Reply := .latency ⟨true, 4096, 1024⟩

/-! ## The machine and the server together -/

private structure Sim where
  state : State lim
  server : Server := {}
  answers : List Audio.Status := []
  silent : List Act := []
  positions : List PlaybackPosition := []
  lost : Option String := none
  retry : Bool := false
  /-- The most requests that were outstanding at once. -/
  most : Nat := 0
  /-- What the packets of the steps say was sent, compared with the bytes. -/
  faithful : Bool := true
  /-- Bytes of the last step. -/
  last : ByteArray := .empty

private def Sim.input (m : Sim) (i : Input) : Sim :=
  let r := m.state.step i
  let body := r.packets.foldl (fun b p => b ++ (p.encode lim).toOption.getD .empty) r.hello
  { state := r.state, server := m.server.read (r.send.extract r.hello.size r.send.size) 0 1000
    answers := m.answers ++ r.answer.toList, silent := m.silent ++ r.silent
    positions := m.positions ++ r.positions.map (·.2), lost := m.lost <|> r.lost
    retry := r.retry, most := max m.most r.state.client.outstanding
    faithful := m.faithful && body == r.send, last := r.send }

private def Sim.app (m : Sim) (r : App) : Sim := m.input (.request r)
private def Sim.hear (m : Sim) (b : ByteArray) : Sim := m.input (.receive b)

/-- Gives credit on a channel; the server's account and the machine hear of it. -/
private def Sim.grant (m : Sim) (c n : UInt32) : Sim :=
  { m with server := m.server.setVoice c fun v => { v with credit := v.credit + n.toNat } }.hear
    (says (.request c n))

/-- Takes the oldest unanswered request that `which` accepts. -/
private def Sim.pick (m : Sim) (which : Req → Bool) : Option (UInt32 × Req × Sim) :=
  match m.server.pending.find? fun x => which x.2 with
  | none => none
  | some (tag, r) =>
    let pending := m.server.pending.eraseP (·.1 == tag)
    some (tag, r, { m with server := { m.server with pending } })

private def any : Req → Bool := fun _ => true

/-- The server carries out a request; a new stream gets `credit`. -/
private def Sim.answer (m : Sim) (credit : UInt32 := 0) (which : Req → Bool := any) : Sim :=
  match m.pick which with
  | none => m
  | some (tag, r, m) =>
    match r with
    | .create s =>
      let c := m.server.next
      let v : Voice := { channel := c, spec := s.spec, asked := s, credit := credit.toNat }
      { m with server := { m.server with voices := m.server.voices ++ [v], next := c + 1 } }.hear
        (replies tag (createdOn c (wireSpec s.spec) credit))
    | .latency _ => m.hear (replies tag position)
    | _ => m.hear (replies tag .ack)

/-- The server refuses a request. -/
private def Sim.refuse (m : Sim) (code : UInt32) (which : Req → Bool := any) : Sim :=
  match m.pick which with
  | none => m
  | some (tag, _, m) => m.hear (says (.error tag code))

/-- The server ends a stream by itself, and may say so. -/
private def Sim.kill (m : Sim) (c : UInt32) (tell : Bool := true) : Sim :=
  let m := { m with server := m.server.setVoice c ({ · with open_ := false }) }
  if tell then m.hear (says (.killed c)) else m

private def Sim.answerAll (m : Sim) (credit : UInt32 := 0) : Nat → Sim
  | 0 => m
  | n + 1 => if m.server.pending.isEmpty then m else (m.answer credit).answerAll credit n

private def Sim.good (m : Sim) : Bool := m.server.fault.isNone && m.faithful

private def config : Config := { client := "demo", stream := "test" }

private def cookie : Cookie :=
  match Cookie.ofBytes ⟨Array.replicate 256 7⟩ with
  | .ok c => c
  | .error _ => .zero

private def begun (cookie : Cookie := cookie) : Option Sim :=
  match State.start lim config cookie with
  | .ok (state, _) => some { state }
  | .error _ => none

private def greeting : ByteArray := replies 1 (.auth 35) ++ replies 2 (.clientName 77)

private def ready : Option Sim := begun.map (·.hear greeting)

private def withSim (m : Option Sim) (test : Sim → Bool) : Bool :=
  match m with
  | some m => test m
  | none => false

/-- `n` frames of 16-bit mono, numbered from `from_`. -/
private def tone (from_ n : Nat) : ByteArray :=
  n.fold (fun i _ b => (b.push (UInt8.ofNat ((from_ + i) % 256))).push
    (UInt8.ofNat ((from_ + i) / 256 % 256))) .empty

private def Sim.got (m : Sim) (c : UInt32) : ByteArray :=
  (m.server.voices.filter (·.channel == c)).foldl (fun b v => b ++ v.got) .empty

private def Sim.status (m : Sim) (id : Nat) : Audio.Status :=
  ((m.app (.query id)).answers.getLast?).getD {}

private def failedState : Audio.StreamState → Bool
  | .failed _ => true
  | _ => false

private def Sim.playing (m : Sim) (id : Nat) : Bool := (m.status id).state == .playing

/-- Ready, with stream 1 open on channel 40. -/
private def opened (credit : UInt32) : Option Sim :=
  ready.map fun m => (m.app (.start 1 mono prompt)).answer credit

/-! ## Scripted sessions -/

/-- The usual course: create, play, more credit, drain, delete, closed. -/
private def honest : Bool :=
  withSim ready fun m =>
    let m := m.app (.start 1 mono prompt)
    let asked := match m.server.log with
      | [.create s] => s.name == "test" && s.spec == mono && !s.corked && s.syncId == 0 &&
          s.buffer == { target := 2, prebuffer := some 2 }
      | _ => false
    let m := (m.app (.write 1 (tone 0 1000))).answer 500
    let first := m.got 40 == tone 0 250 && m.playing 1
    let m := m.grant 40 1000
    let second := m.got 40 == tone 0 750
    let m := (m.app (.stop 1)).grant 40 5000
    let all := m.got 40 == tone 0 1000 && m.server.log.getLast? == some (.drain 40)
    let m := m.answer
    let deletes := m.server.log.getLast? == some (.delete 40) && m.state.slots.length == 1
    let m := m.answer
    asked && first && second && all && deletes && m.good && m.state.slots.isEmpty &&
      m.state.session.deviceStreams == 0 && m.silent.isEmpty && m.server.log.length == 3

/-- Everything the app asks before the connection is ready waits for it. -/
private def early : Bool :=
  withSim begun fun m =>
    let m := ((m.app (.start 1 mono prompt)).app (.write 1 (tone 0 10))).app (.pause 1 true)
    let m := (m.app (.start 2 stereo prompt)).app (.stop 2)
    let quiet := m.server.log.isEmpty && m.state.slots.length == 1 && m.last.size == 0
    let m := m.hear (replies 1 (.auth 35))
    let named := m.last.size > 0 && m.server.log.isEmpty
    let m := m.hear (replies 2 (.clientName 1))
    let corked := match m.server.log with
      | [.create s] => s.corked
      | _ => false
    let m := (m.answer 100).app (.pause 1 false)
    quiet && named && corked && m.server.log.getLast? == some (.cork 40 false) &&
      m.got 40 == tone 0 10 && m.good

@[noinline] private def huge : UInt32 := 0xFFFFFFFF

private def credits : Bool :=
  withSim (opened 0) (fun m =>
    let m := m.app (.write 1 (tone 0 3000))
    let none_ := (m.got 40).size == 0 && m.playing 1
    -- Odd amounts: one byte is no frame, but it counts.
    let m1 := m.grant 40 1
    let m2 := m1.grant 40 1
    let m3 := m2.grant 40 7
    let m4 := m3.grant 40 1
    none_ && (m1.got 40).size == 0 && (m2.got 40).size == 2 && (m3.got 40).size == 8 &&
      (m4.got 40).size == 10 && (m4.got 40) == tone 0 5 && m4.good) &&
  withSim (opened huge) fun m =>
    let m := (m.grant 40 huge).grant 40 huge
    let more := m.app (.write 1 (tone 0 12000))
    (more.got 40) == tone 0 12000 && more.good &&
      -- The sum of three grants of 2³² − 1, less what was sent.
      (more.state.slots.head?.bind Slot.channel?).map (·.credit + 24000) == some (3 * huge.toNat)

/-- Large writes are cut into packets of whole frames; so are they under a small limit. -/
private def chunks : Bool :=
  let sizes (m : Sim) (r : App) : List Nat := (m.state.step (.request r)).packets.toList.filterMap
    fun
      | .audio _ d => some d.size
      | _ => none
  let cfg : Audio.StreamConfig := { prompt with maxQueue := 2000000000 }
  withSim (ready.map fun m => (m.app (.start 1 stereo cfg)).answer 1000000) (fun m =>
    let b : ByteArray := ⟨Array.replicate 200000 5⟩
    sizes m (.write 1 b) == [65536, 65536, 65536, 3392] && (m.app (.write 1 b)).good) &&
  withSim (opened 600) fun m =>
    let m := m.app (.write 1 (tone 0 1000))
    (m.got 40).size == 600 && m.good

private def twoStreams : Bool :=
  withSim ready fun m =>
    let m := ((m.app (.start 1 mono prompt)).app (.start 2 mono prompt)).app (.write 2 (tone 500 100))
    let ids := m.server.log.filterMap fun
      | .create s => some s.syncId
      | _ => none
    -- The second creation is answered first: it gets channel 40.
    let m := m.answer 100 (fun | .create s => s.syncId == 1 | _ => false)
    let m := (m.answer 1000).app (.write 1 (tone 0 300))
    let split := m.got 40 == tone 500 50 && m.got 41 == tone 0 300
    let m := (m.kill 41).grant 40 100
    ids == [0, 1] && split && m.got 40 == tone 500 100 && m.good &&
      failedState (m.status 1).state && m.playing 2 &&
      m.silent.map Audio.Action.key == [0]

private def kills : Bool :=
  -- A kill of a channel nobody has been told about yet: the next request finds out.
  withSim (ready.map (·.app (.start 1 mono prompt))) (fun m =>
    let m := (m.hear (says (.killed 40))).answer 10
    let m := (m.kill 40 false).app (.pause 1 true)
    let m := { m with server := { m.server with fault := none } }.refuse 5
    failedState (m.status 1).state && m.state.slots.isEmpty && m.good) &&
  -- A kill while the stream drains and while it is being deleted.
  withSim (opened 100) (fun m =>
    let draining := (m.app (.write 1 (tone 0 10))).app (.stop 1)
    let a := (draining.kill 40).answer
    let b := ((draining.answer).kill 40).refuse 5
    a.state.slots.isEmpty && b.state.slots.isEmpty && a.good && b.good &&
      a.state.session.deviceStreams == 0 && b.state.session.deviceStreams == 0) &&
  -- Killed and refused in one read: the deletion is not sent.
  withSim (opened 100) fun m =>
    match (m.app (.pause 1 true)).pick any with
    | none => false
    | some (tag, _, m) =>
      let m := { m with server := m.server.setVoice 40 ({ · with open_ := false }) }
      let m := m.hear (says (.error tag 3) ++ says (.killed 40))
      m.good && m.state.slots.isEmpty && failedState (m.status 1).state

/-- Late messages for a deleted channel, for unknown ones and for none. -/
private def strays : Bool :=
  let all : List ServerMessage := [.request 40 1000, .request 9 huge, .overflow 40, .overflow 9,
    .underflow none, .underflow (some 40), .started none, .started (some 40), .killed 40,
    .suspended 40 true, .moved 40, .other 94, .other huge]
  withSim (opened 100) (fun m =>
    let m := (m.app (.write 1 (tone 0 200))).app (.stop 1 false)
    let deleting := m.server.log.getLast? == some (.delete 40)
    let after := all.foldl (fun m x => m.hear (says x)) m
    deleting && after.state.slots == m.state.slots && after.good && after.state.overflows == 0 &&
      after.server.log == m.server.log && after.answer.state.slots.isEmpty) &&
  -- On an open stream they count, and none makes it send.
  withSim (opened 0) fun m =>
    let m := m.app (.write 1 (tone 0 5))
    let m := (m.hear (says (.overflow 40))).hear (says (.underflow (some 40)))
    let m := (m.hear (says (.underflow (some 41)))).hear (says (.suspended 40 true))
    let m := (m.hear (says (.started (some 40)))).hear (says (.moved 40))
    m.state.overflows == 1 && (m.status 1).underruns == 1 && m.last.size == 0 && m.good &&
      (m.state.slots.head?.bind Slot.channel?).map (·.suspended) == some true

/-- An error reply for each request. -/
private def refusals : Bool :=
  withSim (ready.map (·.app (.start 1 mono prompt))) (fun m =>
    let m := m.refuse 3
    failedState (m.status 1).state && m.state.slots.isEmpty && m.good && m.lost.isNone) &&
  withSim (opened 100) fun m =>
    let playing := m.app (.write 1 (tone 0 10))
    let cases := [playing.app (.pause 1 true), playing.app (.flush 1), playing.input (.measure 0),
      playing.app (.stop 1)]
    cases.all (fun m =>
      -- Error 5: the stream is gone, nothing more is sent.
      let gone := ({ m with server := m.server.setVoice 40 ({ · with open_ := false }) }).refuse 5
      -- Any other error: the stream is deleted, and the answer to that does not matter.
      let other := m.refuse 3
      gone.good && gone.state.slots.isEmpty && gone.server.log == m.server.log &&
        other.good && other.server.log == m.server.log ++ [.delete 40] &&
        other.state.slots.isEmpty && (other.refuse 5).good && other.answer.good &&
        gone.lost.isNone && other.lost.isNone) &&
      ([5, 3] : List UInt32).all fun code =>
        let m := (playing.app (.stop 1 false)).refuse code
        m.good && m.state.slots.isEmpty && m.state.session.deviceStreams == 0

/-- The server opened something else than was asked for. -/
private def otherSpec : Bool :=
  withSim (ready.map fun m => (m.app (.start 1 mono prompt)).app (.write 1 (tone 0 10))) fun m =>
    match m.pick any with
    | some (tag, .create s, m) =>
      let v : Voice := { channel := 40, spec := s.spec, asked := s, credit := 100 }
      let m := { m with server := { m.server with voices := [v] } }
      let m := m.hear (replies tag (createdOn 40 ⟨3, 2, 48000⟩ 100))
      failedState (m.status 1).state && m.server.log.getLast? == some (.delete 40) &&
        (m.got 40).size == 0 && m.good && m.answer.state.slots.isEmpty &&
        -- The silent device takes over and gets the sound.
        (m.input (.silent (.demand 0 10))).state.session.waiting == []
    | _ => false

/-- Two streams on one channel: the server is confused, and the device is given up. -/
private def sameChannel : Bool :=
  withSim (ready.map fun m => (m.app (.start 1 mono prompt)).app (.start 2 mono prompt)) fun m =>
    let m := m.answer 100
    let m := { m with server := { m.server with next := 40 } }.answer 100
    m.lost.isSome && m.last.size == 0 && m.state.slots.isEmpty && m.good

private def pausing : Bool :=
  -- While creating: only the last wish counts.
  withSim (ready.map (·.app (.start 1 mono prompt))) (fun m =>
    let m := ((m.app (.pause 1 true)).app (.pause 1 false)).app (.write 1 (tone 0 10))
    let same := m.answer 100
    let held := (m.app (.pause 1 true)).answer 100
    same.server.log.length == 1 && same.got 40 == tone 0 10 && same.good &&
      held.server.log.getLast? == some (.cork 40 true) && (held.got 40).size == 0 && held.good) &&
  -- A thousand toggles: one request is outstanding, and the last wish is sent after it.
  withSim (opened 100) fun m =>
    let m := (List.range 1001).foldl (fun m i => m.app (.pause 1 (i % 2 == 0))) m
    let one := m.most == 1 && m.server.log.length == 2
    let m := m.answer
    let settled := m.server.log.length == 2
    let m := (m.app (.pause 1 false)).answer
    one && settled && m.server.log.getLast? == some (.cork 40 false) && m.good &&
      m.server.pending.isEmpty

private def flushing : Bool :=
  withSim (opened 100) fun m =>
    let m := (m.app (.write 1 (tone 0 100))).app (.flush 1)
    -- 50 frames went out; the other 50 are dropped; the credit of 0 stays.
    let dropped := (m.status 1).dropped == 50 && m.server.log.getLast? == some (.flush 40)
    let m := m.app (.write 1 (tone 200 20))
    let none_ := (m.got 40).size == 100
    let m := m.grant 40 30
    let after := m.got 40 == tone 0 50 ++ tone 200 15
    -- A flush that waits for a cork holds the sound back until it is sent.
    let m := (((m.answer.app (.pause 1 true)).app (.pause 1 false)).app (.flush 1)).app
      (.write 1 (tone 300 10))
    let held := m.grant 40 100
    let sent := held.answer
    dropped && none_ && after && held.got 40 == m.got 40 &&
      held.server.log.getLast? == some (.cork 40 true) &&
      sent.server.log.getLast? == some (.flush 40) &&
      sent.got 40 == tone 0 50 ++ tone 200 15 ++ tone 300 10 && sent.good

private def draining : Bool :=
  -- A few frames play at once: the prebuffer is one frame.
  withSim (opened 7680) (fun m =>
    let m := m.app (.write 1 (tone 0 3))
    let short := m.got 40 == tone 0 3
    let m := m.app (.stop 1)
    short && m.server.log.getLast? == some (.drain 40) && m.answer.answer.state.slots.isEmpty) &&
  -- Nothing on the server: no drain. Stopped while creating: opened, then deleted.
  withSim (opened 100) (fun m => (m.app (.stop 1)).server.log.getLast? == some (.delete 40)) &&
  ([true, false].all fun drain =>
    withSim (ready.map (·.app (.start 1 mono prompt))) fun m =>
      let m := m.app (.stop 1 drain)
      let waits := m.server.log.length == 1 && m.state.slots.length == 1
      let m := m.answer 100
      waits && m.server.log.getLast? == some (.delete 40) && m.answer.state.slots.isEmpty &&
        m.answer.state.session.deviceStreams == 0 && m.good) &&
  -- A stop without drain does not wait for a drain or any other request.
  withSim (opened 100) fun m =>
    let m := ((m.app (.write 1 (tone 0 3))).app (.stop 1)).app (.stop 1 false)
    let deletes := m.server.log.drop 1 == [.drain 40, .delete 40]
    deletes && m.answer.answer.state.slots.isEmpty && m.good

private def losing : Bool :=
  withSim (opened 100) (fun m =>
    let m := (m.app (.start 2 stereo prompt)).app (.write 1 (tone 0 100))
    [m.input .disconnect, m.input (.lose "no answer"), m.hear ⟨Array.replicate 20 0⟩,
      m.hear (replies 99 .ack)].all fun m =>
      let after := (m.app (.start 3 mono prompt)).app (.write 3 (tone 0 10))
      m.lost.isSome && m.state.over && m.state.slots.isEmpty && m.last.size == 0 && m.good &&
        failedState (m.status 1).state && failedState (m.status 2).state &&
        failedState (after.status 3).state && after.last.size == 0 && after.state.slots.isEmpty &&
        -- The silent device gets the rest of the sound and the new stream.
        ((after.state.step (.silent (.demand 0 50))).pcm.map (·.bytes)) == some (tone 50 50) &&
        after.silent.any (fun | .open 2 _ _ _ _ => true | _ => false) &&
        (after.input (.receive greeting)).last.size == 0 && !(after.input .disconnect).retry) &&
  -- An event of the silent device for a stream on the server does nothing.
  withSim (opened 0) fun m =>
    let m := m.app (.write 1 (tone 0 10))
    let r := m.state.step (.silent (.demand 0 10))
    r.pcm.isNone && r.state.session.waiting == [0]

private def reconnecting : Bool :=
  withSim (begun .zero) fun m =>
    let m := (m.app (.start 1 mono prompt)).hear (says (.error 1 1))
    let waits := m.retry && m.lost.isNone && m.state.slots.length == 1 &&
      (m.status 1).state == .starting
    let again := m.input (.reconnect cookie)
    let ok := (again.hear greeting).answer 100
    let no := again.hear (says (.error 1 1))
    let up := m.input (.lose "refused")
    waits && ok.good && ok.playing 1 && no.lost.isSome && !no.retry && up.lost.isSome &&
      -- Only a failed connection is replaced.
      (ok.input (.reconnect cookie)).last.size == 0

private def expiring : Bool :=
  withSim (opened 100) (fun m =>
    let m := (m.app (.write 1 (tone 0 10))).app (.stop 1)
    let m := m.input (.expire 0 "drain")
    m.server.log.getLast? == some (.delete 40) && m.state.session.deviceStreams == 0 &&
      m.state.slots.isEmpty && m.good && m.answer.answer.good) &&
  withSim (ready.map (·.app (.start 1 mono prompt))) fun m =>
    let m := m.input (.expire 0 "creation")
    let told := failedState (m.status 1).state && m.state.slots.length == 1
    let m := m.answer 100
    told && m.server.log.getLast? == some (.delete 40) && m.state.slots.isEmpty && m.good

private def measuring : Bool :=
  withSim (opened 100) fun m =>
    let m := (m.input (.measure 0)).input (.measure 0)
    let one := m.server.log.drop 1 == [.latency 40]
    let m := m.answer.answer
    one && m.positions.map (·.buffered) == [3072, 3072] && m.good &&
      (m.input (.measure 7)).last.size == 0

private def starting : Bool :=
  (match State.start lim { config with stream := "a\x00b" } cookie with
    | .ok _ => false
    | .error _ => true) &&
  (match State.start lim { config with client := "a\x00b" } cookie with
    | .ok _ => false
    | .error _ => true) &&
  -- A rate the server does not take fails that stream only.
  (let high : Limits := { lim with audioRate := 1000000 }
    match State.start high config cookie with
    | .error _ => false
    | .ok (s, _) =>
      let s := (s.step (.receive greeting)).state
      let r := s.step (.request (.start 1 { mono with rate := 800000 } { maxQueue := 100000000 }))
      r.packets.isEmpty && r.lost.isNone && r.state.slots.isEmpty && !r.silent.isEmpty)

/-- The channel of stream 1. -/
private def Sim.channel? (m : Sim) : Option Channel := m.state.slots.head?.bind Slot.channel?

/-- Sound is held back until the latency target of 80 ms (3840 frames) is queued, the wait is over
or no more will come; again after an underrun and after a flush, and not in between. -/
private def holding : Bool :=
  withSim (ready.map fun m => ((m.app (.start 1 mono)).answer 20000)) fun m =>
    let asked := match m.server.log with
      | [.create s] => s.buffer == { target := 7680, prebuffer := some 2 }
      | _ => false
    let m := m.app (.write 1 (tone 0 1000))
    let held := (m.got 40).size == 0 && m.state.waiting == [(0, .more)] && m.playing 1
    let almost := m.app (.write 1 (tone 1000 2839))
    let full := almost.app (.write 1 (tone 3839 1))
    let ends := m.app (.stop 1)
    let paused := m.app (.pause 1 true)
    let gone := (m.input (.release 7)).input (.release 0)
    let ways := (almost.got 40).size == 0 && full.got 40 == tone 0 3840 &&
      full.state.waiting == [] && ends.got 40 == tone 0 1000 && paused.state.waiting == [] &&
      (paused.input (.release 0)).got 40 == .empty && gone.got 40 == tone 0 1000
    -- Then the server has sound, and more goes at once.
    let m := gone.app (.write 1 (tone 1000 10))
    let on := m.got 40 == tone 0 1010
    let dry := (m.hear (says (.underflow (some 40)))).app (.write 1 (tone 1010 10))
    let flushed := (m.app (.flush 1)).app (.write 1 (tone 1010 10))
    asked && held && ways && on && [dry, flushed].all (fun m =>
      m.got 40 == tone 0 1010 && m.state.waiting == [(0, .more)] &&
        (m.input (.release 0)).got 40 == tone 0 1020) && (dry.status 1).underruns == 1 &&
      [full, ends, gone, dry, flushed].all Sim.good

/-- When sound waits for its first credit, and what is no reason. -/
private def unpaid : Bool :=
  withSim (opened 1) fun m =>
    let none_ := m.state.waiting == []
    let m := m.app (.write 1 (tone 0 100))
    let waits := m.state.waiting == [(0, .credit)]
    let paused := m.app (.pause 1 true)
    let asleep := m.hear (says (.suspended 40 true))
    let paid := m.grant 40 1
    -- After a flush the server has nothing again.
    let flushed := (paid.app (.flush 1)).app (.write 1 (tone 0 5))
    none_ && waits && paused.state.waiting == [] && asleep.state.waiting == [] &&
      (asleep.hear (says (.suspended 40 false))).state.waiting == [(0, .credit)] &&
      paid.state.waiting == [] && (paid.got 40).size == 2 &&
      paid.channel?.map (·.credit) == some 0 && flushed.state.waiting == [(0, .credit)] &&
      flushed.good

/-! ## Random schedules -/

/-- One event of a schedule: what, and two numbers. -/
private abbrev Move := Nat × Nat × Nat

/-- The sound the app has queued for a stream, as the test keeps it. -/
private structure Model where
  queue : List Nat := []
  heard : Nat := 0
  next : Nat := 0
  ended : Bool := false

private def frameAt (b : ByteArray) (i : Nat) : Nat :=
  (b[2 * i]?.getD 0).toNat + 256 * (b[2 * i + 1]?.getD 0).toNat

/-- Compares the sound that arrived for a stream with the front of its queue. -/
private def Model.follow (x : Model) (got : ByteArray) : Option Model :=
  let new := (List.range' x.heard (got.size / 2 - x.heard)).map (frameAt got)
  if new.isPrefixOf x.queue then
    some { x with queue := x.queue.drop new.length, heard := x.heard + new.length }
  else none

/-- Two streams under a random schedule. After each move: the server has no complaint, the
sound of each stream is the front of its queue in order, few requests are outstanding, and a
second look sends nothing. At the end the server becomes generous and everything finishes. -/
private def schedule (moves : List Move) : Bool :=
  withSim (ready.map fun m => (m.app (.start 0 mono prompt)).app (.start 1 mono)) fun m =>
    let channelFor (m : Sim) (id : Nat) : Option UInt32 :=
      (m.server.voices.find? fun v => v.asked.syncId == id).map (·.channel)
    let check (m : Sim) (xs : List Model) : Option (Sim × List Model) := do
      let xs ← (xs.zipIdx).mapM fun (x, id) =>
        match channelFor m id with
        | none => some x
        | some c => x.follow (m.got c)
      let idle := (m.hear (says (.other 94)))
      if m.good ∧ m.most ≤ 4 ∧ idle.last.size = 0 ∧ m.lost.isNone then some (m, xs) else none
    let result := moves.foldl (init := some (m, [{}, {}])) fun acc (kind, a, b) =>
      acc.bind fun (m, xs) =>
        let id := a % 2
        let x := xs.getD id {}
        let (m, x) := match kind with
          | 0 | 1 =>
            let n := b % 400
            if x.ended ∨ x.queue.length + n > 12000 then (m, x)
            else (m.app (.write id (tone x.next n)),
              { x with next := x.next + n, queue := x.queue ++ List.range' x.next n })
          | 2 => (m.answer (UInt32.ofNat (b % 700)), x)
          | 3 => (m.answer (UInt32.ofNat b) (fun | .create _ => false | _ => true), x)
          | 4 | 5 =>
            match channelFor m id with
            | some c => (m.grant c (UInt32.ofNat (b % 900)), x)
            | none => (m.grant 77 5000, x)
          | 6 => (m.app (.pause id (b % 2 == 0)), x)
          | 7 => if b % 4 == 0 then (m.app (.flush id), { x with queue := [] }) else (m, x)
          | 8 => (m.input (.measure id), x)
          | 9 => if b % 8 == 0 then (m.app (.stop id), { x with ended := true }) else (m, x)
          | 10 => (m.hear (says (.underflow (some 40))), x)
          | _ => (m.input (.release id), x)
        check m (xs.set id x)
    match result with
    | none => false
    | some (m, xs) =>
      -- Let everything go on, answer all, and give plenty of credit.
      let m := [0, 1].foldl (fun m id => (m.app (.pause id false)).app (.stop id)) m
      let m := m.answerAll 100000 40
      let m := [40, 41].foldl (fun m c => m.grant c 100000) m
      let m := m.answerAll 0 40
      match check m xs with
      | none => false
      | some (m, xs) => m.state.slots.isEmpty && m.server.pending.isEmpty &&
          m.state.session.deviceStreams == 0 && m.silent.isEmpty && xs.all (·.queue.isEmpty)

private def genSchedule : Gen (List Move) :=
  Gen.listOf 60 (do return (← Gen.nat 11, ← Gen.nat 1, ← Gen.nat 5000))

/-- A hostile server: kills, errors, wrong channels and noise at any time. Whatever it does, the
client keeps to the credit and to open channels, and in the end holds nothing. -/
private def hostile (moves : List Move) : Bool :=
  withSim ready fun m =>
    let m := moves.foldl (init := m) fun m (kind, a, b) =>
      let id := a % 3
      let c := UInt32.ofNat (40 + b % 4)
      match kind with
      | 0 => m.app (.start id (if b % 2 == 0 then mono else stereo)
        (if b % 3 == 0 then {} else prompt))
      | 1 | 2 => m.app (.write id (tone 0 (2 * (b % 300))))
      | 3 => m.answer (UInt32.ofNat b)
      | 4 => (match m.pick any with
        | some (tag, r, m) =>
          -- Error 5 means that the stream is gone.
          let m := match b % 3, channelOf r with
            | 0, some c => { m with server := m.server.setVoice c ({ · with open_ := false }) }
            | _, _ => m
          m.hear (says (.error tag (if b % 3 == 0 then 5 else 3)))
        | none => m)
      | 5 => m.grant c (UInt32.ofNat b)
      | 6 => if b % 3 == 0 then m.kill c else m
      | 7 => m.app (.pause id (b % 2 == 0))
      | 8 => m.app (.flush id)
      | 9 => m.app (.stop id (b % 2 == 0))
      | 10 => if b % 5 == 0 then m.input (.expire (b % 6) "late") else m
      | _ => m.input (.release (b % 6))
    let stopped := ([0, 1, 2].foldl (fun m id => m.app (.stop id false)) m).answerAll 0 60
    m.good && stopped.good && stopped.state.slots.isEmpty && stopped.lost.isNone &&
      m.most ≤ 24

private def genHostile : Gen (List Move) :=
  Gen.listOf 60 (do return (← Gen.nat 11, ← Gen.nat 2, ← Gen.nat 5000))

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let fixed : List (String × Bool) := [
    ("create, play, drain, delete", honest),
    ("requests before the connection is ready", early),
    ("credit: none, odd, huge", credits),
    ("large writes in packets", chunks),
    ("two streams", twoStreams),
    ("kills at every stage", kills),
    ("late and unknown messages", strays),
    ("an error for each request", refusals),
    ("another sample format", otherSpec),
    ("one channel twice", sameChannel),
    ("pause and resume", pausing),
    ("flush", flushing),
    ("drain and stop", draining),
    ("loss of the device", losing),
    ("a second connection", reconnecting),
    ("streams given up", expiring),
    ("positions", measuring),
    ("sound held back", holding),
    ("sound without credit", unpaid),
    ("start", starting)]
  let mut n := 0
  for (label, ok) in fixed do
    n := n + (← expect label ok)
  let a ← check "random schedules deliver the queue in order" genSchedule schedule trials
  let b ← check "a hostile server gets nothing it may not" genHostile hostile trials
  return n + a + b

/-- Playback streams against a model server: scripts and two properties. -/
def suite : Suite where
  name := "pulse.stream"
  run := checks 60

end Tests.Pulse.Stream

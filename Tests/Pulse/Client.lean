import LeanGtk.Backend.Pulse.Client
import LeanGtk.Backend.Pulse.Wire.RequestModel
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# The sound-server client against a scripted server (Plan.md §4.15 M-7 (a), (d))

The model encoders of `Wire/Message.lean` play the server and the model decoder of
`Wire/RequestModel.lean` reads what the client sends: the handshake and its refusals, answers
in another order, unknown and repeated tags, malformed and oversized frames, every way to cut a
session in two and byte by byte, wrap-around of the tags, the bound on outstanding requests,
and random sessions, cut and damaged at random.
-/

namespace Tests.Pulse.Client
open LeanGtk LeanGtk.Pulse.Wire LeanGtk.Pulse.Client Tests.Kit
open LeanGtk.Pulse.Wire.Request (Packet Cookie)

private abbrev Req := LeanGtk.Pulse.Wire.Request
private abbrev St := State Limits.default Nat
private abbrev Ev := Event Nat

private def lim : Limits := .default

/-! ## The scripted server -/

private def framed (payload : Result ByteArray) : ByteArray :=
  match payload with
  | .ok p => (Frame.encodeControl lim p).toOption.getD .empty
  | .error _ => .empty

private def says (m : ServerMessage) : ByteArray := framed (m.encode lim)

private def replies (tag : UInt32) (r : Reply) : ByteArray := framed (r.encode lim tag)

private def bytes (xs : List Nat) : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩

private def join (parts : List ByteArray) : ByteArray := parts.foldl (· ++ ·) .empty

private def realCookie : Cookie :=
  match Cookie.ofBytes ⟨Array.replicate 256 7⟩ with
  | .ok c => c
  | .error _ => .zero

private def created : Reply :=
  .created ⟨4, 40, 9600, ⟨4194304, 9600, 7200, 2400⟩, ⟨3, 2, 48000⟩⟩

private def position : Reply := .latency ⟨true, 4096, 1024⟩

private def stream : Request.Stream :=
  { spec := {}, name := "x", buffer := { target := 9600 }, syncId := 0 }

/-- What the server answers to a command. -/
private def answerTo : Request.Command → Reply
  | .create => created
  | .latency => position
  | _ => .ack

/-! ## The client in tests -/

/-- State, all events, all bytes sent. -/
private structure Run where
  state : St
  events : List Ev := []
  sent : ByteArray := .empty

private def Run.feed (r : Run) (input : ByteArray) : Run :=
  let s := r.state.receive input
  ⟨s.state, r.events ++ s.events.toList, r.sent ++ s.send⟩

/-- Every byte in a read of its own. -/
private def Run.trickle (r : Run) (input : ByteArray) : Run :=
  input.data.foldl (fun r x => r.feed ⟨#[x]⟩) r

private def Run.same (a b : Run) : Bool :=
  a.state.phase == b.state.phase && a.state.buffer == b.state.buffer && a.events == b.events &&
    a.sent == b.sent

private def begin (cookie : Cookie) : Option Run :=
  match start lim "demo" cookie with
  | .ok (s, b) => some { state := s, sent := b }
  | .error _ => none

private def withRun (r : Option Run) (test : Run → Bool) : Bool :=
  match r with
  | some r => test r
  | none => false

private def greeting : ByteArray := join [replies 1 (.auth 35), replies 2 (.clientName 77)]

/-- A client that is ready, with nothing recorded. -/
private def ready : Option Run :=
  (begin realCookie).map fun r => { state := (r.feed greeting).state }

/-- Makes a request; the tag it got. -/
private def Run.ask (r : Run) (key : Nat) (request : Req) : Option (Run × UInt32) :=
  match r.state.request key request with
  | .ok sent => some ({ r with state := sent.state, sent := r.sent ++ sent.bytes }, sent.entry.tag)
  | .error _ => none

private def askAll (r : Run) (requests : List (Nat × Req)) : Option Run :=
  requests.foldlM (fun r (key, q) => (r.ask key q).map (·.1)) r

private def failure (r : Run) : Option Failure :=
  match r.state.phase with
  | .failed reason => some reason
  | _ => none

private def brokeProtocol : Option Failure → Bool
  | some (.peer (.protocol s _)) => s == "sound server"
  | _ => false

private def malformed : Option Failure → Bool
  | some (.peer (.malformed s _ _)) => s == "sound server"
  | _ => false

/-! ## Handshake -/

private def handshake : Bool :=
  withRun (begin realCookie) fun r0 =>
    let r1 := { r0 with sent := .empty }.feed (replies 1 (.auth 35))
    let r2 := { r1 with sent := .empty }.feed (replies 2 (.clientName 77))
    (Packet.decode lim r0.sent).toOption == some (.control 1 (.auth realCookie)) &&
      r1.events == [.authenticated 35] &&
      (Packet.decode lim r1.sent).toOption == some (.control 2 (.setClientName "demo")) &&
      r2.events == [.authenticated 35, .ready 77] && r2.sent == .empty &&
      r2.state.phase == .ready 3 [] &&
      -- Nothing but the handshake is sent before the client is ready.
      [r0, r1].all (fun r => (r.ask 1 (.drain 0)).isNone && !(r.state.audio 0 (bytes [1])).isOk) &&
      (r2.ask 1 (.drain 0)).isSome && (r2.state.audio 0 (bytes [1])).isOk &&
      !(start (κ := Nat) lim "a\x00b" realCookie).isOk &&
      !(start (κ := Nat) { lim with audioReply := 275 } "a" realCookie).isOk &&
      (start (κ := Nat) { lim with audioReply := 276 } "a" realCookie).isOk

private def refusals : Bool :=
  let deny (cookie : Cookie) (code : UInt32) := (begin cookie).bind fun r =>
    failure (r.feed (says (.error 1 code)))
  deny .zero 1 == some (.denied 1 true) && deny realCookie 1 == some (.denied 1 false) &&
    deny .zero 7 == some (.denied 7 true) &&
    ((deny .zero 1).map (·.reconnect)) == some true &&
    ((deny realCookie 1).map (·.reconnect)) == some false &&
    ((deny .zero 7).map (·.reconnect)) == some false &&
    withRun (begin .zero) (fun r =>
      let named := r.feed (join [replies 1 (.auth 13), says (.error 2 3)])
      failure named == some (.unnamed 3) &&
        named.events == [.authenticated 13, .failed (.unnamed 3)] &&
      -- Answers with a tag of the other step, or read in the wrong step.
      brokeProtocol (failure (r.feed (replies 2 (.auth 35)))) &&
      brokeProtocol (failure (r.feed (says (.error 2 1)))) &&
      brokeProtocol (failure (r.feed (join [replies 1 (.auth 35), replies 1 (.auth 35)]))) &&
      -- A version below 13.
      brokeProtocol (failure (r.feed (framed (Value.encodeAll lim [.u32 2, .u32 1, .u32 12])))) &&
      -- After a failure nothing counts any more.
      ((r.feed (says (.error 1 1))).feed greeting).events == [.failed (.denied 1 true)] &&
      failure { state := r.state.disconnect.state } == some .closed)

/-! ## Answers -/

private def requests : List (Nat × Req) :=
  [(10, .create stream), (11, .cork 4 true), (12, .latency 4), (13, .drain 4), (14, .delete 4)]

private def entry (tag : UInt32) (command : Request.Command) (key : Nat) : Entry Nat :=
  ⟨tag, command, key⟩

/-- Answers in another order, with notices between them, each with its own shape. -/
private def matched : Bool :=
  withRun (ready.bind (askAll · requests)) fun r =>
    let input := join [says (.request 4 512), replies 5 position, says (.error 6 5),
      replies 3 created, says (.other 94), replies 7 .ack, says (.underflow (some 4))]
    let expected : List Ev :=
      [.notice (.request 4 512), .reply (entry 5 .latency 12) position,
        .error (entry 6 .drain 13) 5, .reply (entry 3 .create 10) created, .notice (.other 94),
        .reply (entry 7 .delete 14) .ack, .notice (.underflow (some 4))]
    let after := r.feed input
    after.events == expected && after.state.phase == .ready 8 [entry 4 .cork 11] &&
      (r.trickle input).same after &&
      (List.range (input.size + 1)).all fun n =>
        ((r.feed (input.extract 0 n)).feed (input.extract n input.size)).same after

private def strays : Bool :=
  withRun ready fun r =>
    let stray (r : Run) (input : ByteArray) : Bool := brokeProtocol (failure (r.feed input))
    stray r (replies 3 .ack) && stray r (says (.error 3 5)) &&
      stray r (replies 2 (.clientName 7)) &&
      withRun (askAll r [(1, .drain 4), (2, .latency 4)]) fun r =>
        stray r (replies 5 .ack) && stray r (says (.error 0xFFFFFFFF 1)) &&
          -- The second answer to one request.
          stray (r.feed (replies 3 .ack)) (replies 3 .ack) &&
          stray (r.feed (says (.error 3 5))) (replies 3 .ack) &&
          -- A reply of the wrong shape for its request.
          stray r (replies 4 .ack) && (failure (r.feed (replies 3 position))).isNone

/-- Every message that answers nothing, in every phase that is not over. -/
private def notices : Bool :=
  let all : List ServerMessage := [.request 4 0, .request 9 0xFFFFFFFF, .overflow 1,
    .underflow none, .underflow (some 2), .started none, .started (some 3), .killed 4,
    .suspended 5 true, .suspended 5 false, .moved 6, .other 94, .other 0xFFFFFFFF]
  let audio := (Frame.encodeAudio lim 3 (bytes [1, 2, 3, 4])).toOption.getD .empty
  [begin .zero, (begin .zero).map (·.feed (replies 1 (.auth 35))), ready].all fun r =>
    withRun r fun r =>
      let r := { r with events := [], sent := .empty }
      let after := r.feed (join (all.map says ++ [audio]))
      after.events == all.map .notice && after.sent == .empty &&
        after.state.phase == r.state.phase && after.state.buffer == .empty

/-! ## Broken input -/

private def descriptor (length : List Nat) (channel flags : Nat) : ByteArray :=
  bytes (length ++ List.replicate 4 channel ++ List.replicate 8 0 ++ [0, 0, 0, flags])

private def broken : Bool :=
  withRun (ready.bind (askAll · [(1, .drain 4)])) fun r =>
    -- One byte above the limit: refused from the descriptor alone.
    failure (r.feed (descriptor [0, 1, 0, 1] 255 0)) ==
        some (.peer (.limitExceeded .audioReply 65537 65536)) &&
      failure (r.feed (descriptor [255, 255, 255, 255] 255 0)) ==
        some (.peer (.limitExceeded .audioReply 4294967295 65536)) &&
      malformed (failure (r.feed (descriptor [0, 0, 0, 0] 255 0))) &&
      malformed (failure (r.feed (descriptor [0, 0, 0, 5] 255 1))) &&
      malformed (failure (r.feed (descriptor [0, 0, 0, 5] 0 128))) &&
      -- A payload that is no tagged value, and one without a tag.
      malformed (failure (r.feed (descriptor [0, 0, 0, 2] 255 0 ++ bytes [90, 1]))) &&
      brokeProtocol (failure (r.feed (descriptor [0, 0, 0, 5] 255 0 ++ bytes [76, 0, 0, 0, 2]))) &&
      -- What came before the broken frame counts, what comes after does not.
      (let input := join [replies 3 .ack, says (.moved 4), descriptor [0, 0, 0, 0] 255 0,
          says (.moved 5)];
        let after := r.feed input;
        after.events.take 2 == [.reply (entry 3 .drain 1) .ack, .notice (.moved 4)] &&
          after.events.length == 3 && malformed (failure after) && after.state.buffer == .empty &&
          (r.trickle input).same after && (after.ask 1 (.drain 4)).isNone &&
          !(after.state.audio 4 (bytes [1])).isOk)

/-- The largest frame but one byte is kept; the last byte completes it. -/
private def largest : Bool :=
  withRun ready fun r =>
    let payload := bytes ([76, 0, 0, 0, 94, 76, 0, 0, 0, 0] ++ List.replicate 65526 255)
    let input := descriptor [0, 1, 0, 0] 255 0 ++ payload
    let kept := r.feed (input.extract 0 (input.size - 1))
    kept.events == [] && kept.state.buffer.size == lim.audioReply + 19 &&
      let after := kept.feed (input.extract (input.size - 1) input.size)
      after.events == [.notice (.other 94)] && after.state.buffer == .empty

/-! ## Tags and the bound -/

/-- A ready client whose next tag is `next`. -/
private def readyAt (next : UInt32) : Run :=
  { state := ⟨.ready next [], .empty,
      ⟨List.nodup_nil, List.not_mem_nil, Nat.zero_le _⟩, by decide, fun _ => rfl⟩ }

/-- Tags given to `n` requests, one after the other. -/
private def tagsOf (r : Run) : Nat → List UInt32 → List UInt32 × Run
  | 0, tags => (tags.reverse, r)
  | n + 1, tags =>
    match r.ask n (.drain 4) with
    | some (r, tag) => tagsOf r n (tag :: tags)
    | none => (tags.reverse, r)

private def wrapAround : Bool :=
  let (tags, r) := tagsOf (readyAt 0xFFFFFFFC) 6 []
  tags == [0xFFFFFFFC, 0xFFFFFFFD, 0xFFFFFFFE, 0, 1, 2] &&
    -- The numbers come round again while 0 and 1 are outstanding.
    (let held := (tagsOf (readyAt 0) 2 []).2;
      withRun (match held.state with
        | ⟨.ready _ pending, b, wf, small, idle⟩ =>
          some { state := ⟨.ready 0xFFFFFFFE pending, b, wf, small, idle⟩ }
        | _ => none) (fun late => (tagsOf late 3 []).1 == [0xFFFFFFFE, 2, 3])) &&
    (r.feed (replies 0 .ack)).events == [.reply (entry 0 .drain 2) .ack]

private def bound : Bool :=
  withRun ready fun r =>
    let (tags, full) := tagsOf r 100 []
    tags.length == 64 && maxOutstanding lim == 64 && full.state.outstanding == 64 &&
      (full.ask 1 (.drain 4)).isNone && ((full.feed (replies 9 .ack)).ask 1 (.drain 4)).isSome &&
      maxOutstanding { lim with audioStreams := 0 } == 1 &&
      -- Requests that are refused whatever the room.
      [Request.auth realCookie, .setClientName "x", .drain 0xFFFFFFFF,
        .create { stream with buffer := { target := 0 } }].all fun q => (r.ask 1 q).isNone

/-! ## Random sessions -/

/-- One thing a session does: which, and two numbers it uses. -/
private abbrev Act := Nat × Nat × Nat

/-- What the server says when it answers the `i`-th outstanding request. -/
private def answer (h : History lim Nat) (i kind : Nat) : ByteArray :=
  let pending := h.state.phase.pending
  match pending[i % max 1 pending.length]? with
  | none => says (.other 100)
  | some e => if kind % 3 == 0 then says (.error e.tag 5) else replies e.tag (answerTo e.command)

/-- Runs a session twice, whole and with every input cut, and checks after each act that both
agree, that the tags are distinct and few, and that every request is accounted for. -/
private def session (acts : List Act) : Bool :=
  withRun ready fun r =>
    let begun : History lim Nat := { state := r.state }
    let result := acts.foldl (init := some (begun, begun)) fun hs (kind, a, b) =>
      hs.bind fun (h, g) =>
        let input : Option ByteArray := match kind with
          | 0 | 1 | 2 => none
          | 3 | 4 => some (answer h a b)
          | 5 => some (answer h a b ++ says (.request 4 (UInt32.ofNat b)))
          | 6 => some (join [says (.moved 4), answer h a b])
          | _ => some (says (.started none))
        let (h, g) := match input with
          | none =>
            let q := (requests.getD (a % 5) (0, .drain 4)).2
            (h.step (.request b q), g.step (.request b q))
          | some input =>
            let n := a % (input.size + 1)
            (h.step (.receive input),
              g.run [.receive (input.extract 0 n), .receive (input.extract n input.size)])
        let tags := h.state.phase.tags
        let answers := answered h.events
        let all := answers ++ h.state.phase.pending
        if h.state.phase == g.state.phase && h.events == g.events && h.asked == g.asked &&
            tags.eraseDups.length == tags.length && tags.length ≤ 64 &&
            !h.state.phase.isFailed && all.length == h.asked.length &&
            h.asked.all all.contains then some (h, g)
        else none
    result.isSome

private def genSession : Gen (List Act) :=
  Gen.listOf 40 (do return (← Gen.nat 7, ← Gen.nat 200, ← Gen.nat 1000))

/-- A session's bytes with some changed: whole, cut in two and byte by byte, the client ends in
the same state, which goes on or has failed with exactly one event, the last. -/
private def damaged (c : List (Nat × Nat) × Nat) : Bool :=
  withRun (ready.bind (askAll · requests)) fun r =>
    let input := join [replies 3 created, says (.request 4 512), replies 5 position,
      says (.error 6 5), says (.other 94), replies 7 .ack]
    let input := c.1.foldl (fun b (i, x) =>
      let i := i % b.size
      b.extract 0 i ++ bytes [x] ++ b.extract (i + 1) b.size) input
    let after := r.feed input
    let n := c.2 % (input.size + 1)
    let failures := (after.events.filter Event.isFailed).length
    (r.trickle input).same after &&
      ((r.feed (input.extract 0 n)).feed (input.extract n input.size)).same after &&
      after.state.buffer.size < lim.audioReply + 20 &&
      match failure after with
      | none => failures == 0
      | some reason => failures == 1 && after.events.getLast? == some (.failed reason)

private def genDamage : Gen (List (Nat × Nat) × Nat) :=
  Gen.pair (Gen.listOf 4 (Gen.pair (Gen.nat 1000)
    (Gen.frequency (Gen.nat 255) [(1, Gen.pure 0), (2, Gen.nat 255)]))) (Gen.nat 1000)

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "handshake, packet by packet" handshake
  let b ← expect "refusals during the handshake" refusals
  let c ← expect "answers in another order, cut everywhere" matched
  let d ← expect "unknown, repeated and mismatched answers" strays
  let e ← expect "messages that answer nothing" notices
  let f ← expect "malformed and oversized frames" broken
  let g ← expect "the largest frame, one byte short" largest
  let h ← expect "tags wrap around" wrapAround
  let i ← expect "the bound on outstanding requests" bound
  let j ← check "random sessions account for every request" genSession session trials
  let k ← check "damaged sessions end the same however cut" genDamage damaged trials
  return a + b + c + d + e + f + g + h + i + j + k

/-- The sound client against a scripted server: tables and two properties. -/
def suite : Suite where
  name := "pulse.client"
  run := checks 100

end Tests.Pulse.Client

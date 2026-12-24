import LeanGtk.Backend.X11.Session
import Tests.Kit.Gen

/-! # Offline server-stream replay (Plan.md §3.4, §4.10 B-1, B-3, B-6, §9)

Replay the original conversation once to recover the immutable connection
state at every packet boundary. Mutate a bounded suffix at that checkpoint.
All writes after capture are simulated. No generated data reaches a socket.
Sizes refer to retained wire bytes and logical payloads including padding,
not to the Lean heap representation of the decoded objects.
-/

namespace Tests.Fuzz.X11
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire Tests.Kit

/-- Lowered bounds. Every recorded server packet fits individually. -/
def limits := {Limits.default with displayReply := 8192, eventQueue := 64}

/-- The recorded conversation is longer than a single receive buffer. -/
def fixtureLimit : Nat := 32768

private def config : Startup.Config := {title := "Fixture",size := ⟨200,100⟩}
private abbrev Connection := Option (Session.State limits)

/-- A real server frame and the state just before receiving it. -/
structure Sample where
  private conn : Connection
  private bytes : ByteArray
  private first : Nat

/-- Exclusive outcomes for streams and cumulative packet counts and peaks. -/
structure Stats where
  complete : Nat := 0
  truncated : Nat := 0
  rejected : Nat := 0
  oversized : Nat := 0
  setups : Nat := 0
  replies : Nat := 0
  errors : Nat := 0
  events : Nat := 0
  translated : Nat := 0
  needs : Nat := 0
  maxBuffer : Nat := 0
  maxPacket : Nat := 0
  maxBatch : Nat := 0
  maxPending : Nat := 0
  deriving Repr

/-- Require a mix of successful and negative results in the full campaign. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.complete + s.truncated + s.rejected + s.oversized == count &&
  (count < 100000 || ([s.complete,s.truncated,s.rejected,s.oversized,s.setups,
    s.replies,s.errors,s.events,s.translated,s.needs].all (· > 0) &&
    s.maxPacket == limits.displayReply))

private inductive Step where
  | reject (e : Error)
  | need (n : Nat)
  | frame (conn : Session.State limits) (next : Reader) (stats : Stats)

-- Keep expected peer rejection distinct from a failed test assertion.
private def step (conn : Connection) (r : Reader) (stats : Stats) : Except String Step := do
  let mut updated := stats
  let (state,next,size) ← match conn with
    | none =>
      match Startup.connect limits config r with
      | .error e => return .reject e
      | .ok (.need n) => return .need n
      | .ok (.ready s next) =>
        let .ok (reply,_) := Setup.read limits r | throw "setup decoder disagreed"
        updated := {stats with setups := stats.setups+1}
        pure (s,next,reply.wireSize)
    | some s =>
      match s.receive r with
      | .error e => return .reject e
      | .ok (.need n) => return .need n
      | .ok (.ready t msg batch next) =>
        if batch.length > limits.eventQueue then throw "unbounded translation batch"
        updated := {stats with
                       translated := stats.translated + batch.length,
                       maxBatch := max stats.maxBatch batch.length}
        let size ← match msg with
          | .response d =>
            if d.response.sequence != d.state.acknowledged.toUInt16 ||
                d.state.acknowledged ≤ s.client.seq.acknowledged ||
                d.state.acknowledged ≥ s.client.seq.next then throw "response correlation"
            match d.response with
            | .reply reply =>
              updated := {updated with replies := stats.replies+1}
              pure reply.size
            | .error _ =>
              if !t.client.closed then throw "nonterminal server error"
              updated := {updated with errors := stats.errors+1}
              pure 32
          | _ =>
            let .ok (event,_) := ServerEvent.read limits r | throw "event decoder disagreed"
            if t.client.seq.acknowledged != s.client.seq.acknowledged then
              throw "event acknowledged request"
            updated := {updated with events := stats.events+1}
            pure event.size
        pure (t,next,size)
  if size == 0 || size > limits.displayReply || next.pos != r.pos + size ||
      next.stop != r.stop || next.remaining + size != r.remaining then
    throw "invalid consumption or payload size"
  updated := {updated with maxPacket := max updated.maxPacket size}
  let mut s := state
  for _ in [:limits.eventQueue+1] do
    if s.pending > limits.eventQueue || s.client.seq.count > limits.eventQueue then
      throw "session queue overflow"
    updated := {updated with maxPending := max updated.maxPending s.client.seq.count}
    if !s.writable then return .frame s next updated
    match s.poll with
    | .error e => return .reject e
    | .ok none => throw "writable session stalled"
    | .ok (some w) =>
      if w.bytes.isEmpty || w.bytes.size > limits.displayReply then throw "invalid startup write"
      s := w.state
  throw "unbounded startup writes"

/-- Check every original packet and the resulting mapped window before
testing mutations. Keep only whole packets in each bounded suffix. -/
def corpus (input : ByteArray) : Except String (Array Sample) := do
  if input.size > fixtureLimit then throw "oversized recording"
  let mut conn := none
  let mut i := 0
  let mut stats : Stats := {}
  let mut out := #[]
  for _ in [:input.size] do
    if i == input.size then break
    let bytes := input.extract i (i + limits.displayReply)
    let .frame next r updated ← step conn (Reader.ofBytes bytes) stats
      | throw s!"recording rejected at byte {i}"
    out := out.push (conn,i,r.pos)
    stats := updated
    conn := some next
    i := i + r.pos
  if i != input.size || !conn.any (·.ready) || stats.setups != 1 || stats.replies != 16 ||
      stats.events != 18 || stats.translated == 0 then throw "incomplete recording"
  return out.map fun (c,start,n) =>
    let stop := out.foldl (fun endPos (_,j,len) =>
      if j + len ≤ start + limits.displayReply then j + len else endPos) (start+n)
    ⟨c,input.extract start stop,n⟩

private def flip (b : ByteArray) (i : Nat) (mask : UInt8) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ mask) else b

-- Concentrate some trials on framing and boundaries, while keeping others
-- inside valid frames to exercise the setup lists, typed replies and events.
private def mutate (x : Sample) : Gen (ByteArray × Nat) := do
  let b := x.bytes
  let i ← Gen.nat (x.first-1)
  let mask := (← Gen.natRange 1 255).toUInt8
  let op ← Gen.nat 15
  let changed ← match op with
    | 0 => pure (b.extract 0 (max 1 i))
    | 1 => pure (b.extract 0 i ++ b.extract (i+1) b.size)
    | 2 => pure (flip b (← Gen.nat 7) mask)
    | 3 => pure (flip b 2 mask)
    | 4 => pure (flip b 0 128)
    | 5 =>
      let k := if x.conn.isNone then 6 else 4
      pure (b.extract 0 k ++ ⟨Array.replicate (8-k) 255⟩ ++ b.extract 8 b.size)
    | 6 | 7 =>
      -- Generic event exactly at the cap or one word beyond it.
      let words := (limits.displayReply - 32) / 4 + (op-6)
      let h : ByteArray := ⟨#[35,mask,0,0,words.toUInt8,(words/256).toUInt8,0,0]⟩
      pure (h ++ b.extract 8 b.size ++ ⟨Array.replicate (limits.displayReply-b.size) mask⟩)
    | 8 =>
      if let some s := x.conn then
        if let some pending := s.client.seq.pending.head? then
          let n := s.client.seq.acknowledged + 1
          let h : ByteArray := ⟨#[0,mask,n.toUInt8,(n/256).toUInt8,0,0,0,0,0,0,pending.opcode]⟩
          pure (h ++ b.extract 11 b.size)
        else pure (flip b i mask)
      else pure (flip b i mask)
    | 9 =>
      let n ← Gen.natRange 1 (min 32 (b.size-i))
      pure (b.extract 0 i ++ ⟨Array.replicate n mask⟩ ++ b.extract (i+n) b.size)
    | _ => pure (flip b i mask)
  let bytes := if changed == b then flip b i mask else changed
  return (bytes,← Gen.natRange 1 (min x.first bytes.size))

/-- The changed stream of one case and the size of its first read. -/
def input (samples : Array Sample) (seed index : Nat) : Except String (ByteArray × Nat) := do
  let some x := samples[index % samples.size]? | throw "missing checkpoint"
  let (bytes,cut) := (mutate x).sample (mix64 (seed.toUInt64 + index.toUInt64 * goldenGamma)).toNat
  if bytes.size > limits.displayReply || bytes == x.bytes then throw "invalid mutation"
  return (bytes,cut)

/-- Give these bytes in two reads to the connection as it was before packet
`at_` of the recording. A read prefix can contain complete frames, a fragment
or both. Feed back just the unread suffix using the same append function as
the runtime. -/
def run (samples : Array Sample) (at_ : Nat) (bytes : ByteArray) (cut : Nat) (stats : Stats) :
    Except String Stats := do
  let some x := samples[at_]? | throw "missing checkpoint"
  let mut conn := x.conn
  let mut r := Reader.ofBytes .empty
  let mut acc := stats
  for part in [bytes.extract 0 cut,bytes.extract cut bytes.size] do
    if part.isEmpty then continue
    let .ok joined := Client.append limits r part | throw "valid fragment refused"
    if joined.remaining != r.remaining + part.size || joined.bytes.size > limits.displayReply then
      throw "invalid fragment retention"
    r := joined
    acc := {acc with maxBuffer := max acc.maxBuffer r.bytes.size}
    for _ in [:r.remaining] do
      if r.atEnd then break
      match ← step conn r acc with
      | .reject (.limitExceeded .displayReply size bound) =>
        if bound != limits.displayReply || size ≤ bound then throw "incorrect limit diagnostic"
        return {acc with oversized := acc.oversized+1}
      | .reject _ => return {acc with rejected := acc.rejected+1}
      | .need n =>
        if n == 0 || n+r.remaining > limits.displayReply then throw "invalid read demand"
        acc := {acc with needs := acc.needs+1}
        break
      | .frame state next updated =>
        r := next
        acc := updated
        if state.client.closed then return {acc with complete := acc.complete+1}
        conn := some state
  if r.atEnd then return {acc with complete := acc.complete+1}
  return {acc with truncated := acc.truncated+1}

/-- Process one independently reproducible stream. -/
def trial (samples : Array Sample) (seed index : Nat) (stats : Stats) : Except String Stats := do
  let (bytes,cut) ← input samples seed index
  run samples (index % samples.size) bytes cut stats

end Tests.Fuzz.X11

import LeanGtk.Driver.Posix
import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.X11.Wire.Xauth
import Tests.Kit.Suite

/-! # Linux transport checks (Plan.md §3.4, §4.11 C-0)

Ordinary tests never connect to a display. Exercise the private Xvfb branch with
```sh
scripts/with-xvfb.sh sh -c 'LGTK_TEST_DISPLAY="$DISPLAY" LGTK_TEST_AUTH="$XAUTHORITY" lake exe tests'
```
The harness passes both values explicitly. No fallback to the user's display or
authority database is permitted.
-/

namespace Tests.Driver.Posix

open LeanGtk LeanGtk.Driver.Posix LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.Bytes

private def fails {α : Type} (op : IO α) : IO Bool := do
  try
    let _ ← op
    return false
  catch _ => return true

private def check (b : Bool) (reason : String) : IO Unit := do
  unless b do throw (.userError reason)

private def receive (s : Socket) (size : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  for _ in [:size + 1] do
    if buf.size == size then return buf
    let ready ← s.poll false (some 2000)
    check ready.readable "expected readable socket"
    let some b ← s.read (min 257 (size - buf.size)) | throw (.userError "spurious read")
    check (!b.isEmpty && b.size ≤ size - buf.size) "invalid response size"
    buf := buf ++ b
  throw (.userError "incomplete response")

-- A zero return or an unrelated socket error must never count as a refusal.
private def refused (action : IO Nat) (expected : String) : IO Unit := do
  match ← action.toBaseIO with
  | .error (.userError message) => check (message == expected) s!"unexpected refusal: {message}"
  | .error other => throw other
  | .ok n => throw (.userError s!"expected {expected}, write returned {n}")

private def denied := "service write no longer authorized"

private abbrev Writer := Socket → ByteArray → Nat → (Nat → Bool) → IO Nat

-- Run all the count-only controls against the production writer too.
-- Check the timestamp as data returned by the writer, including on zero.
private def reported : Writer := fun tx bytes off permit => do
  let before ← now
  let r ← tx.writeReported bytes off permit
  let after ← now
  check (off + r.count ≤ bytes.size) "invalid reported count"
  if off == 0 then
    let some t := r.sample | throw (.userError "missing first-byte sample")
    check (before ≤ t && t ≤ after && permit t) "invalid first-byte sample"
  else
    check r.sample.isNone "a continuation reported a fresh start"
  return r.count

-- The writer for a claim answers a denial instead of failing. Check the denied sample and that the
-- check really failed there, then use the same controls as for the other writers.
private def guarded : Writer := fun tx bytes off permit => do
  let before ← now
  let r ← tx.writeGuarded bytes off permit
  let after ← now
  match r with
  | .refused t _ _ =>
    check (off == 0 && before ≤ t && t ≤ after && !permit t) "invalid refusal"
    throw (.userError denied)
  | .sent r =>
    check (off + r.count ≤ bytes.size) "invalid guarded count"
    check (r.sample.isSome == (off == 0) && r.sample.all fun t => before ≤ t && t ≤ after && permit t)
      "invalid guarded sample"
    return r.count

-- Fill the private stream with whole one-byte messages. Stop only after
-- observing both an actual zero and backpressure, independent of capacity.
private def zeroRetry (send : Writer) : IO Unit := withPair fun tx rx => do
  let marker : ByteArray := ⟨#[0x5a]⟩
  let start ← now
  let mut count := 0
  let mut full := false
  for _ in [:1000000] do
    let n ← send tx marker 0 (start ≤ ·)
    check (n ≤ 1) "bad single-byte count"
    count := count + n
    if n == 0 then
      unless (← tx.poll true (some 0)).writable do
        full := true
        break
  check (full && count > 0) "no checked write returned zero under backpressure"
  -- The same offset-zero retry must fail even while the socket is full.
  -- Once drained, an unchecked retry would put an extra byte on the wire.
  refused (send tx marker 0 (fun _ => false)) denied
  check ((← receive rx count) == ⟨Array.replicate count 0x5a⟩) "backpressure prefix changed"
  check (← tx.poll true (some 2000)).writable "pair did not drain"
  refused (send tx marker 0 (fun _ => false)) denied
  check (← rx.read 1).isNone "denied retry leaked a byte"
  check ((← send tx marker 0 (start ≤ ·)) == 1) "authorized retry made no progress"
  check ((← receive rx 1) == marker) "retry delivered a different byte"
  check (← rx.read 1).isNone "duplicate retry"

-- Match each acknowledged range against its absolute position, even
-- if a single native write requires multiple reads.
private def drainRange (rx : Socket) (frame : ByteArray) (lo hi : Nat) : IO Unit := do
  let mut pos := lo
  -- The shim maps an interrupted read to none. Allow bounded retries.
  for _ in [:hi - lo + 8] do
    if pos == hi then return
    let some chunk ← rx.read (hi - pos) | continue
    check (!chunk.isEmpty && pos + chunk.size ≤ hi) "invalid checked read size"
    check (chunk == frame.extract pos (pos + chunk.size)) "checked suffix changed"
    pos := pos + chunk.size
  throw (.userError "incomplete checked range")

-- Grow the frame until the kernel really accepts a proper prefix.
-- The unique first and final bytes distinguish a restart from a suffix.
private def continuation (send : Writer) : IO Unit := withPair fun tx rx => do
  let mut body : ByteArray := ⟨Array.replicate 65536 0x77⟩
  while body.size ≤ Limits.default.displayReply do
    let frame := (body.set! 0 0x11).set! (body.size - 1) 0xfe
    let mut offset := 0
    let mut partialSeen := false
    for _ in [:65536] do
      check (← tx.poll true (some 2000)).writable "stalled private pair"
      let n ← send tx frame offset (fun _ => offset == 0)
      check (offset + n ≤ frame.size) "checked send exceeded buffer"
      drainRange rx frame offset (offset + n)
      offset := offset + n
      if offset == frame.size then break
      if offset > 0 then partialSeen := true
    check (offset == frame.size) "incomplete checked send"
    check (← rx.read 1).isNone "trailing continuation bytes"
    if partialSeen then
      refused (send tx frame 0 (fun _ => false)) denied
      check (← rx.read 1).isNone "continuation authorized a new frame"
      return
    if 2 * body.size > Limits.default.displayReply then break
    body := body ++ body
  throw (.userError "no partial checked send within the display limit")

-- A peer that is gone is an error of the writer, at a continuation and at a permitted first byte.
-- It never becomes a count. The control is the same write before the peer goes.
private def peerLost (send : Writer) : IO Unit := withPair fun tx rx => do
  let frame : ByteArray := ⟨#[0x31,0x32,0x33]⟩
  let start ← now
  check ((← send tx (frame.extract 0 1) 0 (start ≤ ·)) == 1) "no write before the peer went"
  check ((← receive rx 1) == frame.extract 0 1) "wrong byte before the peer went"
  rx.close
  check (← fails (send tx frame 1 (fun _ => false))) "a continuation without a peer was counted"
  check (← fails (send tx frame 0 (start ≤ ·))) "a start without a peer was counted"

private def checkedWrites : IO Unit := do
  if System.Platform.isWindows then
    -- This target has no POSIX pair. Check the platform refusal itself.
    let .error (.unsupportedOperation ..) ← (withPair fun _ _ => pure ()).toBaseIO
      | throw (.userError "unexpected Windows socket-pair result")
    return
  for send in [Socket.writeChecked,reported,guarded] do
    withPair fun tx rx => do
      let frame : ByteArray := ⟨#[0,0x41,0xff,0x42,0]⟩
      let start ← now
      refused (send tx frame 0 (· < start)) denied
      refused (send tx frame (frame.size + 1) (fun _ => true)) "invalid write offset"
      check (← rx.read 1).isNone "bytes after fresh denial or invalid offset"
      check ((← send tx frame 0 (start ≤ ·)) == frame.size) "short permitted frame"
      check ((← receive rx frame.size) == frame) "wrong permitted bytes"
      check (← rx.read 1).isNone "extra permitted bytes"
    zeroRetry send
    continuation send
    peerLost send

private def handshake (s : Socket) (request : ByteArray) : IO ByteArray := do
  check (← s.read 1).isNone "read should initially block"
  check (← s.poll true (some 500)).writable "expected writable socket"
  check ((← s.poll false (some 1)) == ⟨false,false,false,false,false⟩) "expected poll timeout"
  check (← fails (s.read 0)) "zero read accepted"
  check (← fails (s.write request (request.size + 1))) "invalid offset accepted"
  check (← fails (s.poll true (some 0x80000000))) "poll timeout overflow"
  check ((← s.write request request.size) == 0) "nonzero empty write"
  check ((← s.write (request.extract 0 4)) == 4) "short setup header write"
  check ((← s.write request 4) == request.size - 4) "short setup suffix write"
  let header ← receive s 8
  let .ok remaining := Client.setupNeed .default (Reader.ofBytes header)
    | throw (.userError "invalid setup header")
  return header ++ (← receive s remaining)

private def exercise (display : Nat) (authority : ByteArray) : IO Unit := do
  let name := "MIT-MAGIC-COOKIE-1".toUTF8
  let number := (toString display).toUTF8
  let .ok (some token) := Xauth.fold .default authority (none : Option ByteArray) fun acc r =>
      if r.number == number && r.name == name then some r.data else acc
    | throw (.userError "missing private Xvfb authorization")
  let .ok req := Setup.request .default name token | throw (.userError "invalid setup")
  let s ← withSocket display fun s => do
    let bytes ← handshake s req
    let .ok (state,r) := Client.connect .default (Reader.ofBytes bytes)
      | throw (.userError "private Xvfb setup failed")
    check r.atEnd "setup trailing data"
    let .ok (some w) := state.issue (.window .getInputFocus) | throw (.userError "request failed")
    check ((← s.write w.bytes) == 4) "focus request incomplete"
    let reply ← receive s 32
    let .ok (.ready _ (.response d) _) := w.state.receive (Reader.ofBytes reply)
      | throw (.userError "expected response")
    let .reply ⟨1,.inputFocus ..⟩ := d.response | throw (.userError "invalid response")
    -- Keep one authenticated peer alive so Xvfb cannot reset between connections.
    let .ok rejected := Setup.request .default .empty .empty | throw (.userError "setup")
    withSocket display fun peer => do
      let bytes ← handshake peer rejected
      let .ok (.failed ..) := Setup.decode .default bytes
        | throw (.userError "unexpected anonymous setup result")
      let ready ← peer.poll false (some 2000)
      check (ready.hangup || ready.readable) "expected EOF readiness"
      let some endOfStream ← peer.read 1 | throw (.userError "expected EOF")
      check endOfStream.isEmpty "nonempty EOF"
      check (← fails (peer.write rejected)) "expected broken pipe"
    return s
  s.close
  check (← fails (s.poll false (some 0))) "poll after close"
  check (← fails (s.read 1)) "read after close"
  check (← fails (s.write .empty)) "write after close"

/-- Validate checked writes, clock and display-number bounds. Use only an
explicitly supplied private test display for connection and disconnect. -/
def suite : Suite where
  name := "driver.posix"
  run := do
    let t ← now
    let a ← expect "monotonic ns" (t ≤ (← now))
    let b ← expect "display number bounds" (← fails (connect 0x100000000))
    checkedWrites
    let some address ← IO.getEnv "LGTK_TEST_DISPLAY" | return a + b
    let some file ← IO.getEnv "LGTK_TEST_AUTH" | return a + b + 1
    let some n := (address.dropPrefix ":").toString.toNat? | return a + b + 1
    try
      let auth ← IO.FS.withFile file .read fun f => f.read 65536
      exercise n auth
      IO.println "driver.posix: private Xvfb round trip and disconnect ok"
      return a + b
    catch e =>
      IO.eprintln s!"driver.posix: {e}"
      return a + b + 1

end Tests.Driver.Posix

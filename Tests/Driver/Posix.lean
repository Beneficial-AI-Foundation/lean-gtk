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

/-- Validate clock and display-number bounds. Use only an explicitly supplied
private test display for the connection and disconnect cases. -/
def suite : Suite where
  name := "driver.posix"
  run := do
    let t ← now
    let a ← expect "monotonic ns" (t ≤ (← now))
    let b ← expect "display number bounds" (← fails (connect 0x100000000))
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

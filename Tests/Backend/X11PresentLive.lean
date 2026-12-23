import LeanGtk.Backend.Posix
import LeanGtk.Backend.X11.PresentExt
import LeanGtk.Backend.X11.Client
import LeanGtk.Driver.Display

/-! # The Present extension against a live server (Plan.md §4.10 B-2, B-6, §8.4 "present")

Run only by `scripts/pacing-test.sh`, on a private Xvfb. The client numbers its own requests and
uses the real encoders, decoders and frame clock. The only argument is the number of refreshes.
Xvfb cannot be started without the extension, so its answer for an extension that it does not
know stands in for that case. The plumbing follows `Tests/Backend/X11ShmLive.lean`.
-/

namespace Tests.Backend.X11PresentLive
open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.Bytes

@[extern "lgtk_connect"] private opaque openFd (name : @& ByteArray) : IO UInt32
@[extern "lgtk_recv"] private opaque recv (fd count : UInt32) : IO (Option ByteArray)
@[extern "lgtk_send"] private opaque send (fd : UInt32) (data : @& ByteArray) (off : USize) : IO Nat
@[extern "lgtk_poll"] private opaque waitFd (a b : UInt32) (wa wb : Bool) (ms : UInt32) : IO UInt16

private def lim : Limits := .default

private def need {α : Type} (what : String) : Result α → IO α
  | .ok x => pure x
  | .error e => throw (.userError s!"{what}: {e}")

private def check (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (.userError s!"FAIL {what}")
  IO.println s!"  ok {what}"

/-- One connection: the socket, unread input, the last serial and every event so far. -/
private structure Conn where
  fd : UInt32
  caps : Request.Caps
  input : IO.Ref ByteArray
  serial : IO.Ref Nat
  events : IO.Ref (Array ServerEvent)

private def writeAll (fd : UInt32) (b : ByteArray) (start : Nat := 0) : IO Unit := do
  let mut pos := start
  for _ in [:100000] do
    if pos ≥ b.size then return
    let n ← send fd b pos.toUSize
    if n == 0 then discard <| waitFd fd 0xffffffff true false 5000
    pos := pos + n
  throw (.userError "write stalled")

private def more (fd : UInt32) (input : IO.Ref ByteArray) : IO Unit := do
  if (← waitFd fd 0xffffffff false false 5000) &&& 1 == 0 then throw (.userError "server timeout")
  if let some b ← recv fd 65536 then
    if b.isEmpty then throw (.userError "server closed the connection")
    input.modify (· ++ b)

/-- Queue one packet and return its serial. -/
private def Conn.put (c : Conn) (packet : Result ByteArray) : IO Nat := do
  writeAll c.fd (← need "encode" packet)
  c.serial.modifyGet fun n => (n+1,n+1)

private def Conn.core (c : Conn) (op : GraphicsRequest) : IO Nat := c.put (op.encode lim c.caps)

/-- The complete bytes of the next reply or error. Keep the events before it. -/
private def Conn.response (c : Conn) : IO (Packet × ByteArray) := do
  for _ in [:100000] do
    let r := Reader.ofBytes (← c.input.get) "X11"
    match ← need "packet" (Packet.inspect lim r) with
    | .need _ => more c.fd c.input
    | .ready p next =>
      let bytes := r.bytes.extract 0 next.pos
      c.input.set (r.bytes.extract next.pos r.bytes.size)
      if p.kind.eventHeader?.isSome then
        let event ← need "event" (ServerEvent.decode lim bytes)
        c.events.modify (·.push event)
      else return (p,bytes)
  throw (.userError "no response")

private def Conn.reply (c : Conn) (kind : ReplyKind) (serial : Nat) : IO ReplyData := do
  let (p,b) ← c.response
  if p.kind == .error then
    throw (.userError s!"server error {repr (← need "error" (ServerError.decode lim b))}")
  if p.sequence != serial.toUInt16 then throw (.userError "reply out of order")
  return (← need "reply" (Reply.decode lim kind b)).data

/-- A round trip. All earlier requests have run without an error. -/
private def Conn.sync (c : Conn) : IO Nat := do
  let n ← c.put (WindowRequest.getInputFocus.encode lim c.caps)
  discard <| c.reply .getInputFocus n
  return n

/-- The next response must be an error for this serial. -/
private def Conn.refusal (c : Conn) (serial : Nat) : IO ServerError := do
  let (p,b) ← c.response
  if p.kind != .error || p.sequence != serial.toUInt16 then
    throw (.userError "expected an error for the last request")
  need "error" (ServerError.decode lim b)

private def openConn (number : Nat) : IO (Conn × Setup.Info) := do
  let some path := Driver.Posix.displayName number | throw (.userError "display number")
  let fd ← openFd path
  let (name,data) ← Driver.credentials number none
  writeAll fd (← need "setup" (Setup.request lim name data))
  let input ← IO.mkRef ByteArray.empty
  for _ in [:1000] do
    let r := Reader.ofBytes (← input.get) "X11"
    let missing ← need "setup size" (Client.setupNeed lim r)
    if missing > 0 then more fd input
    else
      let (.success info,_) ← need "setup reply" (Setup.read lim r)
        | throw (.userError "setup rejected")
      input.set .empty
      return (⟨fd,.ofSetup info,input,← IO.mkRef 0,← IO.mkRef #[]⟩,info)
  throw (.userError "no setup reply")

private def Conn.now (_ : Conn) : IO Nat := IO.monoNanosNow

/-- Take the events that have arrived, waiting at most until a host time for the first one. -/
private def Conn.poll (c : Conn) (deadline : Nat) : IO (List ServerEvent) := do
  for _ in [:100000] do
    let r := Reader.ofBytes (← c.input.get) "X11"
    match ← need "packet" (Packet.inspect lim r) with
    | .ready p next =>
      let bytes := r.bytes.extract 0 next.pos
      c.input.set (r.bytes.extract next.pos r.bytes.size)
      unless p.kind.eventHeader?.isSome do throw (.userError "unexpected reply or error")
      return [← need "event" (ServerEvent.decode lim bytes)]
    | .need _ =>
      let now ← c.now
      if deadline ≤ now then return []
      -- Rounded up, like the deadlines of the real loop.
      let wait := (deadline - now + 999999) / 1000000
      if (← waitFd c.fd 0xffffffff false false wait.toUInt32) &&& 1 != 0 then
        if let some b ← recv c.fd 65536 then
          if b.isEmpty then throw (.userError "server closed the connection")
          c.input.modify (· ++ b)
  throw (.userError "too many packets")

/-- One sorted line of intervals in microseconds. -/
private def spread (what : String) (xs : Array Nat) : IO Unit := do
  let s := xs.qsort (· < ·)
  let at_ := fun p => s.getD ((s.size-1)*p/100) 0 / 1000
  IO.println s!"  {what}: n={s.size} min={at_ 0} p5={at_ 5} median={at_ 50} p95={at_ 95} max={at_ 100} us"

private def differences (xs : Array Nat) : Array Nat := (Array.range (xs.size-1)).map fun i =>
  xs.getD (i+1) 0 - xs.getD i 0

private def present (c : Conn) (info : Setup.Info) (count : Nat) : IO Unit := do
  let choice ← need "visual" (Setup.choose info)
  let unknown ← c.reply .queryExtension (← c.core (.queryExtension "Present-not".toUTF8))
  check "an extension that is missing selects the timer"
    ((← need "discover" (PresentExt.discover unknown)).isNone)
  let some ext ← need "discover" (PresentExt.discover
      (← c.reply .queryExtension (← c.core PresentExt.query)))
    | throw (.userError "Present missing")
  let n ← c.put (PresentExt.Operation.queryVersion.encode lim c.caps ext)
  let (_,b) ← c.response
  let version ← need "version" (Packet.exactBuffer (PresentExt.readVersion lim n.toUInt16) b)
  IO.println s!"  opcode {ext.opcode}, version {version.major}.{version.minor}"
  check "a supported version" version.supported
  let window := info.resourceBase ||| 1
  let ticker : PresentExt.Ticker := ⟨ext,info.resourceBase ||| 2,window⟩
  discard <| c.put (WindowRequest.encode lim c.caps
    (.createWindow 0 window choice.screen.root 0 0 64 64 0 1 0 ⟨0,.empty⟩))
  let ask := fun (op : PresentExt.Operation) => c.put (op.encode lim c.caps ext)
  discard <| ask (ticker.select true)
  discard <| c.sync
  check "the server accepts the version, window and selection requests" ((← c.events.get).isEmpty)
  -- A target that has passed and no divisor: the answer comes at once.
  discard <| ask (.notify {window,serial := 77,divisor := 0})
  let [e] ← c.poll ((← c.now) + 1000000000) | throw (.userError "no immediate answer")
  let some first := PresentExt.complete? ext e | throw (.userError "answer not recognized")
  IO.println s!"  {repr first}"
  check "a completion of NotifyMSC with our serial, window and context"
    ((ticker.notice? e).any (·.serial == 77))
  -- The frame clock against the real server.
  let cfg : Vsync.Config := {}
  let mut s : Vsync.State := {clock.now := ← c.now,pacer.offered := true}
  let mut heard := #[]
  let mut arrivals := #[]
  let mut frames := #[]
  let mut requests := 0
  let mut arm := true
  let mut late := #[]
  for _ in [:20*count] do
    if frames.size ≥ count then break
    if arm then
      let (next,out) := Vsync.step cfg s (.arm true)
      s := next
      arm := false
      if let some serial := out.request then
        discard <| ask (ticker.request serial)
        requests := requests + 1
    let some wake := Vsync.wake cfg s | throw (.userError "the clock went idle")
    for e in ← c.poll wake do
      let some n := ticker.notice? e | throw (.userError "foreign event")
      let now ← c.now
      heard := heard.push n
      arrivals := arrivals.push now
      s := (Vsync.step cfg s (.notice n now)).1
    let now ← c.now
    let ready := s.pacer.ready
    let (next,out) := Vsync.step cfg s (.clock now)
    s := next
    if out.frame.isSome then
      frames := frames.push now
      if !ready then late := late.push now
      arm := true
  IO.println s!"  frames={frames.size} requests={requests} answers={heard.size} on the timer={late.size}"
  check "one frame for each answer, one answer for each request"
    (requests ≤ heard.size + 1 && frames.size - late.size ≤ heard.size && frames.size == count)
  let steps := differences (heard.map (·.msc.toNat))
  IO.println s!"  refreshes between answers: 1 in {(steps.filter (· == 1)).size}, more in {(steps.filter (· > 1)).size}, none in {(steps.filter (· == 0)).size}"
  spread "server time stamps (ust) apart" (differences (heard.map (·.ust.toNat * 1000)))
  spread "arrivals apart" (differences arrivals)
  spread "frames apart" (differences frames)
  spread "arrival after ust, if both clocks were one"
    ((heard.zip arrivals).map fun (n,t) => t - n.ust.toNat*1000)
  -- A window that does not exist, and an end of the selection.
  let bad ← ask (.notify {window := window ||| 0x100,serial := 5})
  -- An answer to the last request of the loop may come first. `refusal` keeps events apart.
  let err ← c.refusal bad
  IO.println s!"  a window that does not exist: {repr err}"
  check "a refusal names the extension and request"
    (ticker.refused err && err.minor == 2 && err.code == .window)
  discard <| ask (ticker.select false)
  discard <| c.sync
  c.events.set #[]
  discard <| ask (ticker.request 99)
  let silent ← c.poll ((← c.now) + 100000000)
  check "no events after the selection ended" silent.isEmpty

/-- Connect to `$DISPLAY`, which must be the private display that the script made. -/
def run (args : List String) : IO Unit := do
  let some name ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{name}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/pacing-test.sh")
  let (number,_) ← need "display" (Startup.display name)
  let (c,info) ← openConn number
  present c info ((args.head?.bind String.toNat?).getD 120)

end Tests.Backend.X11PresentLive

/-- The argument is the number of refreshes, 120 by default. -/
def main (args : List String) : IO Unit := Tests.Backend.X11PresentLive.run args

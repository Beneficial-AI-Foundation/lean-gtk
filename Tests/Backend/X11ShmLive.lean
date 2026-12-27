import LeanGtk.Backend.Posix
import LeanGtk.Backend.X11.Shm
import LeanGtk.Driver.Display
import LeanGtk.Driver.Shm
import Tests.Kit.Gen

/-! # MIT-SHM against a live server (Plan.md §4.10 B-8, §8.4 "present")

Run only by `scripts/test-shm.sh`, on a private Xvfb. The client numbers its own requests and
uses the real encoders, decoders, pool and segments. It draws into pixmaps, so no window
manager or mapping takes part. Modes: `present`, `absent` (a server without the extension)
and `crash` (die with attached segments).
-/

namespace Tests.Backend.X11ShmLive
open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.Bytes

@[extern "lgtk_connect"] private opaque openFd (name : @& ByteArray) : IO UInt32
@[extern "lgtk_recv"] private opaque recv (fd count : UInt32) : IO (Option ByteArray)
@[extern "lgtk_send"] private opaque send (fd : UInt32) (data : @& ByteArray) (off : USize) : IO Nat
@[extern "lgtk_poll"] private opaque waitFd (a b : UInt32) (wa wb : Bool) (ms : UInt32) : IO UInt16
@[extern "lgtk_euid"] private opaque effectiveUid : IO UInt32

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

/-- The sequence state of a connection where every request up to `n` may have an event. -/
private def sequenceAt (n : Nat) : Sequence.State :=
  ⟨n - 1,[⟨0,none,0,false,0,none⟩],[],1,false,rfl,by decide⟩

private def pixels (rng : Kit.Rng) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (4*n)
  let mut r := rng
  for _ in [:n] do
    let (x,next) := r.next
    r := next
    b := (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push 255
  return b

/-- Mappings of our memory in the server process of this display. -/
private def mappings (display : Nat) : IO Nat := do
  let mut count := 0
  for entry in ← System.FilePath.readDir "/proc" do
    if entry.fileName.isNat then
      try
        let cmd ← IO.FS.readFile (entry.path / "cmdline")
        if (cmd.splitOn "Xvfb").length > 1 && (cmd.splitOn (String.singleton (Char.ofNat 0))).contains s!":{display}" then
          let maps ← IO.FS.readFile (entry.path / "maps")
          count := count + (maps.splitOn "memfd:lgtk-shm").length - 1
      catch _ => pure ()
  return count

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

private def present (c : Conn) (info : Setup.Info) (display : Nat) (crash : Bool) : IO Unit := do
  let choice ← need "visual" (Setup.choose info)
  let some ext ← need "discover" (Shm.discover (← c.reply .queryExtension (← c.core Shm.query)))
    | throw (.userError "MIT-SHM missing")
  IO.println s!"  codes {repr ext}"
  -- The version reply also names the server's user, which confirms the field layout.
  let n ← c.put (Shm.Operation.queryVersion.encode lim c.caps ext)
  let (_,b) ← c.response
  let version ← need "version" (Packet.exactBuffer (Shm.readVersion lim n.toUInt16) b)
  IO.println s!"  {repr version}"
  check "version 1.2 or later, our own user" (version.supported &&
    version.uid == (← effectiveUid).toUInt16 && version.pixmapFormat == 2)
  let w : Nat := 101
  let h : Nat := 37
  let ids := (List.range 6).map fun i => info.resourceBase ||| (i+1).toUInt32
  let [pixA,pixB,gc,segA,segB,segC] := ids | throw (.userError "ids")
  let depth := choice.format.depth
  for pix in [pixA,pixB] do
    discard <| c.core (.createPixmap depth pix choice.screen.root w.toUInt16 h.toUInt16)
  discard <| c.core (.createGC gc pixA ⟨0,.empty⟩)
  for pix in [pixA,pixB] do
    for chunk in ← need "clear" (Present.encode lim ⟨c.caps,pix,gc,depth,choice.pixels⟩
        ⟨⟨0,0,w,h⟩,choice.pixels,⟨Array.replicate (4*w*h) 255⟩⟩) do
      discard <| c.put (.ok chunk.packet)
  -- Attach two segments. The descriptor goes with the first byte of each packet.
  let mut pool ← need "pool" (Shm.Pool.create lim ext w h [segA,segB])
  let mut memory : Array Driver.Shm.Segment := #[]
  let target := fun drawable => (⟨c.caps,drawable,gc,depth,choice.pixels⟩ : Present.Target)
  let part : PresentOp := ⟨⟨3,5,3+90,5+30⟩,choice.pixels,pixels (.ofSeed 192) (90*30)⟩
  check "no segment before the attach is answered" (pool.plan (target pixA) part).isNone
  for seg in [segA,segB] do
    let block ← Driver.Shm.Segment.create pool.bytes
    let packet ← need "attach" ((Shm.Operation.attachFd seg).encode lim c.caps ext)
    let sent ← block.attach c.fd packet
    if sent == 0 then throw (.userError "attach would block")
    writeAll c.fd packet sent
    memory := memory.push block
    pool := pool.attach seg (← c.serial.modifyGet fun n => (n+1,n+1))
  let some ready := pool.response (← c.sync) false | throw (.userError "attach refused")
  pool := ready
  check "the server maps both segments" ((← mappings display) == 2)
  if crash then
    IO.println "  dying with two attached segments"
    (← IO.getStdout).flush
    IO.Process.forceExit 9
  -- Two transfers without waiting. The second overlaps the first and must win there.
  let over : PresentOp := ⟨⟨50,20,50+51,20+17⟩,choice.pixels,pixels (.ofSeed 193) (51*17)⟩
  let mut serials := #[]
  for op in [part,over] do
    let some up := pool.plan (target pixA) op | throw (.userError "no free segment")
    let some block := memory[up.slot]? | throw (.userError "slot")
    block.write up.offset up.bytes
    let n ← c.put (up.request.encode lim c.caps ext)
    pool := pool.commit up n
    serials := serials.push n
    for chunk in ← need "PutImage" (Present.encode lim (target pixB) op) do
      discard <| c.put (.ok chunk.packet)
  check "both segments busy, a third transfer must use PutImage"
    (pool.plan (target pixA) part).isNone
  let read := fun pix => do
    let n ← c.core (.getImage 2 pix 0 0 w.toUInt16 h.toUInt16 0xffffffff)
    let .image _ _ b ← c.reply .getImage n | throw (.userError "GetImage reply")
    return b
  let shared ← read pixA
  let wire ← read pixB
  check "shared and PutImage pictures equal in every byte" (shared == wire && shared.size == 4*w*h)
  let rowOk := fun (op : PresentOp) (y : Nat) (count : Nat) =>
    let row := op.rect.y0.toNat + y
    let from_ := 4*(row*w + op.rect.x0.toNat)
    let stride := 4*op.rect.width.toNat
    shared.extract from_ (from_ + count) == op.bytes.extract (y*stride) (y*stride + count)
  check "the picture is what was written" ((List.range 17).all (rowOk over · (4*51)) &&
    (List.range 15).all (rowOk part · (4*90)))
  let events ← c.events.get
  check "one completion event for each transfer, with its serial and segment"
    (events.map (fun e => (e.sequence,Shm.completion? ext e)) ==
      (serials.zip #[segA,segB]).map fun (n,s) => (some n.toUInt16,some ⟨pixA,s,0⟩))
  for (e,n) in events.zip serials do pool := pool.observe (sequenceAt n) e
  check "both segments free again" (pool.slots.all (·.phase == .free))
  -- Refusals by the server, as errors that name the request.
  let bad ← c.put ((Shm.Operation.attachFd segC).encode lim c.caps ext)
  let err ← c.refusal bad
  IO.println s!"  attach without a descriptor: {repr err}"
  check "a failed attach is an ordinary error" (err.major == ext.opcode && err.minor == 6)
  for op in pool.detach do discard <| c.put (op.encode lim c.caps ext)
  discard <| c.sync
  check "the server unmapped both segments" ((← mappings display) == 0)
  let some late := pool.plan (target pixA) part | throw (.userError "plan")
  let n ← c.put (late.request.encode lim c.caps ext)
  let err ← c.refusal n
  IO.println s!"  put after detach: {repr err}"
  check "the extension's error names segment and request" (Shm.badSegment ext err &&
    err.detail == segA && err.minor == 3)
  check "an error for our own put ends the pool" ((pool.commit late n).response n true).isNone

private def absent (c : Conn) : IO Unit := do
  let reply ← c.reply .queryExtension (← c.core Shm.query)
  check "no MIT-SHM: the answer is the PutImage path"
    ((← need "discover" (Shm.discover reply)).isNone)
  discard <| c.sync
  check "the connection goes on" true

/-- Connect to `$DISPLAY`, which must be the private display that the script made. -/
def run (mode : String) : IO Unit := do
  let some name ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{name}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/test-shm.sh")
  let (number,_) ← need "display" (Startup.display name)
  let (c,info) ← openConn number
  match mode with
  | "present" => present c info number false
  | "crash" => present c info number true
  | "absent" => absent c
  | _ => throw (.userError "mode")

end Tests.Backend.X11ShmLive

/-- `present`, `absent` or `crash`. -/
def main (args : List String) : IO Unit :=
  Tests.Backend.X11ShmLive.run (args.headD "present")

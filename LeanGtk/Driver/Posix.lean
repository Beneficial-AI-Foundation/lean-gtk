import LeanGtk.Backend.Posix
import Std.Sync.Mutex

/-! # Local Linux transport (Plan.md §3.4, §4.11 C-0)
Use finite timeouts if another task needs access during a poll. -/
namespace LeanGtk.Driver.Posix

@[extern "lgtk_connect"] private opaque openFd (name : @& ByteArray) : IO UInt32
@[extern "lgtk_close"] private opaque closeFd (fd : UInt32) : IO Unit
@[extern "lgtk_recv"] private opaque recv (fd count : UInt32) : IO (Option ByteArray)
@[extern "lgtk_send"] private opaque send (fd : UInt32) (data : @& ByteArray) (off : USize) : IO Nat
@[extern "lgtk_poll"] private opaque waitFd (a b : UInt32) (wa wb : Bool) (ms : UInt32) : IO UInt16
@[extern "lgtk_euid"] private opaque effectiveUid : IO UInt32
/-- Nanoseconds on the monotonic clock, independent of wall time. -/
@[extern "lgtk_clock"] opaque now : IO Nat

/-- The immutable descriptor orders locks. All aliases share the closed flag. -/
structure Socket where private mk ::
  private fd : UInt32
  private closed : Std.Mutex Bool

private def openLocal (name : Option ByteArray) : IO Socket := do
  let some bytes := name | throw (.userError "invalid local socket address")
  let closed ← Std.Mutex.new false
  return ⟨← openFd bytes,closed⟩

/-- Open only a local display socket. Prefer withSocket for scoped ownership. -/
def connect (display : Nat) : IO Socket := openLocal (displayName display)

/-- Idempotent. Invalidate the handle even if the final close reports an error. -/
def Socket.close (s : Socket) : IO Unit := s.closed.atomically do
  unless ← get do
    set true
    closeFd s.fd

/-- Close the display connection on success and on exceptions. -/
def withSocket {α : Type} (display : Nat) (use : Socket → IO α) : IO α := do
  let s ← connect display
  try use s finally s.close

/-- Connect only to the supplied local bus and provide the effective UID
for EXTERNAL authentication. Close on return or exception. -/
def withBus {α : Type} (address : DBus.Address) (use : Socket → UInt32 → IO α) : IO α := do
  let s ← openLocal (socketName address.endpoint)
  try use s (← effectiveUid) finally s.close

/-- Report connection failure to a caller supporting local fallback.
The application callback runs outside the connection error handler. -/
def withOptionalBus {α : Type} (address : DBus.Address) (use : Result (Socket × UInt32) → IO α) :
    IO α := do
  let opened : Result (Socket × UInt32) ← try
    let uid ← effectiveUid
    pure (.ok (← openLocal (socketName address.endpoint),uid))
  catch e => pure (.error (.protocol "D-Bus" e.toString))
  match opened with
  | .error e => use (.error e)
  | .ok (s,uid) => try use (.ok (s,uid)) finally s.close

private def Socket.withFd {α : Type} (s : Socket) (f : UInt32 → IO α) : IO α :=
  s.closed.atomically do
    if ← get then throw (.userError "closed local socket")
    f s.fd

/-- Read up to 64 KiB. None means retry later, empty bytes mean EOF. -/
def Socket.read (s : Socket) (limit : Nat) : IO (Option ByteArray) := do
  if limit == 0 then throw (.userError "empty read budget")
  s.withFd fun fd => recv fd (min limit 65536).toUInt32

/-- Write a suffix without copying. Zero means would-block or end of data. -/
def Socket.write (s : Socket) (data : ByteArray) (offset : Nat := 0) : IO Nat := do
  if offset > data.size then throw (.userError "invalid write offset")
  s.withFd fun fd => send fd data offset.toUSize

/-- Check each first-byte attempt under the descriptor lock. Completing
an already started message requires no further authorization. -/
def Socket.writeChecked (s : Socket) (data : ByteArray) (offset : Nat)
    (check : Nat → Bool) : IO Nat := do
  if offset > data.size then throw (.userError "invalid write offset")
  s.withFd fun fd => do
    if offset == 0 then
      unless check (← now) do throw (.userError "service write no longer authorized")
    send fd data offset.toUSize

/-- Poll for input and optionally output. None waits indefinitely. -/
def Socket.poll (s : Socket) (writable : Bool) (timeoutMs : Option Nat) : IO Ready := do
  let some ms := timeout timeoutMs | throw (.userError "invalid poll timeout")
  s.withFd fun fd => Ready.decode <$> waitFd fd 0xffffffff writable false ms

/-- Lock distinct sockets in descriptor order, poll in caller order.
Both locks cover the entire syscall so close cannot race descriptor reuse. -/
def Socket.pollPair (a b : Socket) (writeA writeB : Bool) (timeoutMs : Option Nat) :
    IO (Ready × Ready) := do
  let some ms := timeout timeoutMs | throw (.userError "invalid poll timeout")
  if a.fd == b.fd then throw (.userError "expected distinct live sockets")
  let (first,second) := if a.fd < b.fd then (a,b) else (b,a)
  first.withFd fun _ => second.withFd fun _ =>
    Ready.pair <$> waitFd a.fd b.fd writeA writeB ms

end LeanGtk.Driver.Posix

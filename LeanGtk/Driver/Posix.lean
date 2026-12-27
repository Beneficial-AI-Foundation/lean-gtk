import LeanGtk.Backend.Posix
import LeanGtk.Backend.Pulse.Address
import LeanGtk.Driver.Shm
import Std.Sync.Mutex

/-! # Local transport: display, bus, sound server, wake-up pair (Plan.md §3.4, §4.11 C-0)
Use finite timeouts if another task needs access during a poll. -/
namespace LeanGtk.Driver.Posix

@[extern "lgtk_connect"] private opaque openFd (name : @& ByteArray) : IO UInt32
@[extern "lgtk_pair"] private opaque openPair : IO (UInt32 × UInt32)
@[extern "lgtk_close"] private opaque closeFd (fd : UInt32) : IO Unit
@[extern "lgtk_recv"] private opaque recv (fd count : UInt32) : IO (Option ByteArray)
@[extern "lgtk_send"] private opaque send (fd : UInt32) (data : @& ByteArray) (off : USize) : IO Nat
@[extern "lgtk_poll"] private opaque waitFd (a b : UInt32) (wa wb : Bool) (ms : UInt32) : IO UInt16
@[extern "lgtk_wait"] private opaque waitFine (a b : UInt32) (wa wb : Bool) (ns : UInt64) : IO UInt16
@[extern "lgtk_wait3"] private opaque waitFine3 (a b c : UInt32) (wa wb : Bool) (ns : UInt64) : IO UInt32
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

/-- Connect only to the socket of a checked sound-server address. A failure is a value, and
`use` runs outside its handler. Close on return or exception. -/
def withSoundServer {α : Type} (server : Pulse.Address.Server)
    (use : Except String Socket → IO α) : IO α := do
  match ← (openLocal (socketName server.endpoint)).toBaseIO with
  | .error e => use (.error e.toString)
  | .ok s => try use (.ok s) finally s.close

/-- Two connected sockets inside this process: a byte written to one wakes a poll on the other.
A write that gives 0 found the buffer full, so the wake-up is already pending. Both ends are
closed on return or exception; a thread that uses one must have ended by then. -/
def withPair {α : Type} (use : Socket → Socket → IO α) : IO α := do
  let (x, y) ← openPair
  let a : Socket := ⟨x, ← Std.Mutex.new false⟩
  let b : Socket := ⟨y, ← Std.Mutex.new false⟩
  try use a b finally
    try a.close finally b.close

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

/-- Hand a memory segment to the server on the first byte of `packet`, under the descriptor
lock. The result counts the bytes sent, and zero means try again. -/
def Socket.attach (s : Socket) (segment : Shm.Segment) (packet : ByteArray) : IO Nat :=
  s.withFd fun fd => segment.attach fd packet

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

/-- Nanoseconds for the native wait, at most those of the longest poll in milliseconds.
All ones stand for no limit. -/
private def nanos (ns : Option Nat) : IO UInt64 := do
  let some ns := ns | return 0xffffffffffffffff
  if (ns + 999999) / 1000000 > 0x7fffffff then throw (.userError "invalid poll timeout")
  return ns.toUInt64

/-- As `poll`, with the longest wait in nanoseconds. It never ends early without a reason:
rounding is upward, to a microsecond on macOS. An interruption is reported, not retried, so
the caller computes the rest from its own deadline. -/
def Socket.wait (s : Socket) (writable : Bool) (timeoutNs : Option Nat) : IO Ready := do
  let ns ← nanos timeoutNs
  s.withFd fun fd => Ready.decode <$> waitFine fd 0xffffffff writable false ns

/-- As `pollPair`, with the longest wait in nanoseconds, under the rules of `wait`. -/
def Socket.waitPair (a b : Socket) (writeA writeB : Bool) (timeoutNs : Option Nat) :
    IO (Ready × Ready) := do
  let ns ← nanos timeoutNs
  if a.fd == b.fd then throw (.userError "expected distinct live sockets")
  let (first,second) := if a.fd < b.fd then (a,b) else (b,a)
  first.withFd fun _ => second.withFd fun _ =>
    Ready.pair <$> waitFine a.fd b.fd writeA writeB ns

private def withAll {α : Type} : List Socket → IO α → IO α
  | [],act => act
  | s :: rest,act => s.withFd fun _ => withAll rest act

/-- As `waitPair`, with a third socket that is only read, for a wake-up. The locks are taken in
the order of the descriptors here too. -/
def Socket.waitThree (a b c : Socket) (writeA writeB : Bool) (timeoutNs : Option Nat) :
    IO (Ready × Ready × Ready) := do
  let ns ← nanos timeoutNs
  if a.fd == b.fd || a.fd == c.fd || b.fd == c.fd then
    throw (.userError "expected distinct live sockets")
  withAll ([a,b,c].mergeSort fun x y => x.fd ≤ y.fd) do
    let n ← waitFine3 a.fd b.fd c.fd writeA writeB ns
    let (x,y) := Ready.pair n.toUInt16
    return (x,y,.decode (n >>> 16).toUInt16)

end LeanGtk.Driver.Posix

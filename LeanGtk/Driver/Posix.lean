import Std.Sync.Mutex

/-! # Local X11 transport (Plan.md §3.4, §4.11 C-0)

The driver owns one socket. A mutex protects closed state and serializes
each syscall with close. Use finite poll timeouts if another task needs
access. The shim neither interprets display strings nor handles credentials.
-/

namespace LeanGtk.Driver.Posix

@[extern "lgtk_connect"] private opaque openFd (path : @& String) : IO UInt32
@[extern "lgtk_close"] private opaque closeFd (fd : UInt32) : IO Unit
@[extern "lgtk_recv"] private opaque recv (fd count : UInt32) : IO (Option ByteArray)
@[extern "lgtk_send"] private opaque send (fd : UInt32) (data : @& ByteArray) (off : USize) : IO Nat
@[extern "lgtk_poll"] private opaque waitFd (fd : UInt32) (write : Bool) (ms : UInt32) : IO UInt8

/-- Nanoseconds on the monotonic clock, independent of wall time. -/
@[extern "lgtk_clock"] opaque now : IO Nat

/-- A nonblocking local socket. All aliases share the closed state. -/
structure Socket where private mk ::
  private state : Std.Mutex (Option UInt32)

/-- Open only a local display socket. Prefer `withSocket` for scoped ownership. -/
def connect (display : Nat) : IO Socket := do
  if display > 0xffffffff then throw (.userError "invalid local display number")
  let fd ← openFd s!"/tmp/.X11-unix/X{display}"
  return ⟨← Std.Mutex.new (some fd)⟩

/-- Idempotent. Invalidate the handle even if the final close reports an error. -/
def Socket.close (s : Socket) : IO Unit := s.state.atomically do
  if let some fd ← get then
    set (none : Option UInt32)
    closeFd fd

/-- Close on success and on exceptions. -/
def withSocket {α : Type} (display : Nat) (use : Socket → IO α) : IO α := do
  let s ← connect display
  try use s finally s.close

private def Socket.withFd {α : Type} (s : Socket) (f : UInt32 → IO α) : IO α :=
  s.state.atomically do
    let some fd ← get | throw (.userError "closed display socket")
    f fd

/-- Read up to the remaining byte budget, in chunks of at most 64 KiB.
None means retry later. An empty byte array means end of stream. -/
def Socket.read (s : Socket) (limit : Nat) : IO (Option ByteArray) := do
  if limit == 0 then throw (.userError "empty display read budget")
  s.withFd fun fd => recv fd (min limit 65536).toUInt32

/-- Write a suffix without copying. Advance the offset by the returned count.
Zero means a would-block result or the end of the supplied buffer. -/
def Socket.write (s : Socket) (data : ByteArray) (offset : Nat := 0) : IO Nat := do
  if offset > data.size then throw (.userError "invalid display write offset")
  s.withFd fun fd => send fd data offset.toUSize

/-- Readiness flags may coincide. Drain readable bytes even on hangup.
All false means timeout. On interruption recompute any absolute deadline. -/
structure Ready where
  readable : Bool
  writable : Bool
  hangup : Bool
  error : Bool
  interrupted : Bool
  deriving DecidableEq, Repr

/-- Always poll for input, requesting output when bytes remain queued.
Timeout is in milliseconds. None waits indefinitely and zero never waits. -/
def Socket.poll (s : Socket) (writable : Bool) (timeoutMs : Option Nat) : IO Ready := do
  if timeoutMs.any (· > 0x7fffffff) then throw (.userError "invalid display poll timeout")
  let ms := (timeoutMs.getD 0xffffffff).toUInt32
  let n ← s.withFd fun fd => waitFd fd writable ms
  let bit := fun mask => n &&& mask != 0
  return ⟨bit 1,bit 2,bit 4,bit 8,bit 16⟩

end LeanGtk.Driver.Posix

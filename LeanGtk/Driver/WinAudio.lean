import LeanGtk.Driver.DeviceAudio

/-! # Sound session on Windows (Plan.md §3.4, §4.15 M-9, M-10, §5.10; docs/windows.md)

The six calls of `c/win/lgtk_wasapi.h` for `Driver.DeviceAudio`, and an event of Windows to wait on.
`Driver.Audio.withSession` uses this on Windows, so a program needs no other import. In a build
without MSYS2's CLANG64 the first stream is refused, and the sound is silent.
-/

namespace LeanGtk.Driver.WinAudio
open Driver.Audio (Config Session)

private opaque Stream : Type
@[extern "lgtk_wasapi_lean_open"] private opaque openStream
    (rate channels bits ring period : UInt32) : IO Stream
@[extern "lgtk_wasapi_lean_write"] private opaque write (q : @& Stream) (data : @& ByteArray) : IO UInt32
@[extern "lgtk_wasapi_lean_status"] private opaque status (q : @& Stream) : IO ByteArray
@[extern "lgtk_wasapi_lean_pause"] private opaque hold (q : @& Stream) (paused : Bool) : IO Unit
@[extern "lgtk_wasapi_lean_flush"] private opaque flush (q : @& Stream) : IO Unit
@[extern "lgtk_wasapi_lean_close"] private opaque closeStream (q : @& Stream) : IO Unit

private opaque Bell : Type
@[extern "lgtk_wasapi_lean_bell"] private opaque newBell : IO Bell
@[extern "lgtk_wasapi_lean_ring"] private opaque ring (b : @& Bell) : IO Unit
@[extern "lgtk_wasapi_lean_wait"] private opaque wait (b : @& Bell) (ms : UInt32) : IO Unit

/-- A worker that waits on an event of Windows, which every build has. Waits are rounded up to
milliseconds. -/
def withWorker {α : Type} : DeviceAudio.Worker α := fun work stop use => do
  let bell ← newBell
  let pause (ns : Option Nat) : IO Unit := wait bell <| match ns with
    | none => 0xffffffff
    | some ns => (min ((ns + 999999) / 1000000) 0x7fffffff).toUInt32
  let worker ← IO.asTask (work pause) .dedicated
  try use (ring bell) finally
    try stop finally
      ring bell
      discard (IO.wait worker)

/-- Open a sound session for the time of `use`: `Driver.Audio.withSession` for Windows. Opens the
default output device when the first stream starts. A stream that the device refuses is silent.
Throws before `use` runs if a name in `cfg` is not one that Linux takes; Windows shows neither. -/
def withSession {α : Type} (cfg : Config) (use : Session → IO α) : IO α :=
  DeviceAudio.withDevice
    { start := openStream, write := (write · ·), status := (status ·), hold := (hold · ·)
      flush := (flush ·), close := (closeStream ·) }
    withWorker cfg use

end LeanGtk.Driver.WinAudio

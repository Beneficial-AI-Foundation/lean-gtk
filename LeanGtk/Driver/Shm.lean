/-! # Memory shared with a local X server (Plan.md §3.4, §8.4 "present")

Bindings to `c/lgtk_shm.c`. A segment is released when its last reference is dropped, and
by the kernel when the process ends in any way. The pure pool (`Backend/X11/Shm.lean`)
decides which segment may be written and when. Every failure here means: use PutImage.
-/

namespace LeanGtk.Driver.Shm

/-- A block of memory of fixed size that this process can give to a display server. -/
opaque Segment : Type

@[extern "lgtk_shm_create"] private opaque openSegment (size : UInt32) : IO Segment
@[extern "lgtk_shm_write"] private opaque copy (s : @& Segment) (offset : UInt32)
    (data : @& ByteArray) : IO Unit
@[extern "lgtk_shm_send"] private opaque send (s : @& Segment) (socket : UInt32)
    (packet : @& ByteArray) : IO Nat

/-- Reserve a zeroed segment of 1 to 2³¹ - 1 bytes. -/
def Segment.create (size : Nat) : IO Segment := do
  if size == 0 || size > 0x7fffffff then throw (.userError "invalid shared segment size")
  openSegment size.toUInt32

/-- Copy all of `data` to `offset` with one call. A range outside the segment is an error and
writes nothing. -/
def Segment.write (s : Segment) (offset : Nat) (data : ByteArray) : IO Unit := do
  if offset > 0x7fffffff then throw (.userError "invalid shared segment offset")
  copy s offset.toUInt32 data

/-- Send an attach packet with the segment's descriptor on its first byte, after all earlier
output has left the queue. The result counts the bytes sent, and zero means try again. Send
the rest of the packet as ordinary data. The caller owns `socket` and keeps it open. -/
def Segment.attach (s : Segment) (socket : UInt32) (packet : ByteArray) : IO Nat :=
  send s socket packet

end LeanGtk.Driver.Shm

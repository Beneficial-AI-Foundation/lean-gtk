import LeanGtk.Backend.Wayland.Registry
import LeanGtk.Graphics.PixelFormat

/-! # Wayland double-buffered shared memory (Plan.md §3.4, §4.10 B-9)

Core wayland.xml, wl_shm v1. The caller threads the connection registry
through each transaction. Keep the old mapping on resize until its busy
buffers have been released. Only the transport owns descriptors and maps.
-/

namespace LeanGtk.Wayland.Shm
open Wire
open Registry (Handle)

variable {lim : Limits}

private def bad := Error.protocol "Wayland"

/-- Retain just the one format we can use, even for a long offer list. -/
structure Binding where
  private mk ::
  shm : Handle "wl_shm"
  argb : Bool

/-- Subscribe to wl_shm.format. Version 1 has no destructor. -/
def bindShm (r : Registry.State lim) : Result (Registry.State lim × Binding × ByteArray) := do
  let some g := r.find? "wl_shm" | throw (.unsupported "missing wl_shm")
  let (r,h,packet) ← r.bindGlobal g "wl_shm" 1 1
  return (r,⟨h,false⟩,packet)

/-- Consume one format announcement. ARGB8888 is enum value zero. -/
def Binding.format (s : Binding) (r : Registry.State lim) (event : Frame) : Result Binding := do
  if (r.resolve s.shm).isNone then throw (bad "stale wl_shm")
  let [.uint code] ← Arguments.unpack lim r.endian ⟨s.shm.id,0,[.uint]⟩ event
    | throw (bad "invalid wl_shm.format")
  return {s with argb := s.argb || code == 0}

/-- One buffer occupying exactly half the mapping. -/
structure Buffer where
  private mk ::
  handle : Handle "wl_buffer"
  busy : Bool

/-- Two disjoint slots. All dimensions, strides and offsets fit signed
protocol fields before conversion to wire integers. -/
structure Pool (lim : Limits) where
  private mk ::
  handle : Handle "wl_shm_pool"
  width : Nat
  height : Nat
  first : Buffer
  second : Buffer
  bounded : width ≤ lim.side ∧ height ≤ lim.side ∧ 2 * (4 * width * height) ≤ 0x7fffffff

/-- Exact backing file length required before sending create_pool. -/
def Pool.size (p : Pool lim) := 2 * (4 * p.width * p.height)

/-- Send one backing descriptor with createPool, then send both buffer
requests without descriptors. The slot number does not occupy wire bytes. -/
structure Creation where
  createPool : ByteArray
  first : ByteArray
  second : ByteArray

private def checked (lim : Limits) (a b c : ByteArray) : Result Unit := do
  lim.check .eventQueue 3
  lim.check .displayReply (a.size + b.size + c.size)

private def signed (n : Nat) := n.toUInt32.toInt32

/-- Plan both slots atomically. Reject a pool whose total byte length
does not fit the protocol, even if the individual surfaces would fit. -/
def Binding.create (s : Binding) (r : Registry.State lim) (w h : Nat) :
    Result (Registry.State lim × Pool lim × Creation) := do
  if !s.argb then throw (.unsupported "wl_shm ARGB8888 not advertised")
  lim.check .side w
  lim.check .side h
  if w == 0 || h == 0 then throw (bad "empty wl_shm buffer")
  let stride := 4 * w
  let len := stride * h
  if ok : w ≤ lim.side ∧ h ≤ lim.side ∧ 2 * len ≤ 0x7fffffff then
    let (r,p) ← r.child s.shm "wl_shm_pool" 1
    let (r,a) ← r.child p "wl_buffer" 1
    let (r,b) ← r.child p "wl_buffer" 1
    let init ← Arguments.encode lim r.endian ⟨s.shm.id,0,[.newId,.fd,.int]⟩
      [.newId p.id,.fd 0,.int (signed (2 * len))]
    let buffer := fun id offset => Arguments.encode lim r.endian
      ⟨p.id,0,[.newId,.int,.int,.int,.int,.uint]⟩
      [.newId id,.int (signed offset),.int (signed w),.int (signed h),.int (signed stride),.uint 0]
    let x ← buffer a.id 0
    let y ← buffer b.id len
    checked lim init x y
    return (r,⟨p,w,h,⟨a,false⟩,⟨b,false⟩,ok⟩,⟨init,x,y⟩)
  else throw (bad "wl_shm pool exceeds signed byte length")

/-- The offset and bytes are for a single write into the named mapping.
Write before attaching, then queue attach, damage and commit in order. -/
structure Upload where
  pool : Handle "wl_shm_pool"
  buffer : Handle "wl_buffer"
  offset : Nat
  bytes : ByteArray
  attach : ByteArray
  damage : ByteArray
  commit : ByteArray

private def premul (s : Surface) : Bool := Id.run do
  for i in [:s.w * s.h] do
    let atPixel := fun k => Buf.rd s.bytes (4 * i + k)
    let a := atPixel 3
    if atPixel 0 > a || atPixel 1 > a || atPixel 2 > a then return false
  return true

/-- wayland.xml specifies little-endian ARGB8888 pixels independent of
the byte order of the messages. Preserve alpha, including translucent pixels. -/
def argb (s : Surface) := PixelFormat.bgra.toServerRow s.bytes

/-- A write to either slot stays within its own half of the pool. -/
theorem upload_bounds (p : Pool lim) (s : Surface) (hw : s.w = p.width) (hh : s.h = p.height) :
    (argb s).size = 4 * p.width * p.height ∧
    4 * p.width * p.height + (argb s).size = p.size ∧ p.size ≤ 0x7fffffff := by
  rw [argb,PixelFormat.size_toServerRow,s.size_eq,hw,hh]
  exact ⟨rfl,(Nat.two_mul _).symm,p.bounded.2.2⟩

/-- Reserve an idle slot for a configured surface. Queue the shell ack
before this batch. Busy slots remain immutable until wl_buffer.release. -/
def Pool.submit (p : Pool lim) (r : Registry.State lim) (surface : Handle "wl_surface")
    (s : Surface) : Result (Pool lim × Upload) := do
  if p.first.busy && p.second.busy then throw (bad "both wl_buffers busy")
  let some entry := r.resolve surface | throw (bad "stale wl_surface")
  if (r.resolve p.handle).isNone then throw (bad "stale wl_shm_pool")
  if s.w != p.width || s.h != p.height then throw (bad "wrong wl_buffer size")
  let (next,b,offset) := if p.first.busy then
    ({p with second := {p.second with busy := true}},p.second,4 * p.width * p.height)
    else ({p with first := {p.first with busy := true}},p.first,0)
  if (r.resolve b.handle).isNone then throw (bad "stale wl_buffer")
  let a ← Arguments.encode lim r.endian ⟨surface.id,1,[.object true,.int,.int]⟩
    [.object b.handle.id,.int 0,.int 0]
  let opcode := if entry.version ≥ 4 then 9 else 2
  let d ← Arguments.encode lim r.endian ⟨surface.id,opcode,[.int,.int,.int,.int]⟩
    [.int 0,.int 0,.int (signed p.width),.int (signed p.height)]
  let c ← Arguments.encode lim r.endian ⟨surface.id,6,[]⟩ []
  checked lim a d c
  if !premul s then throw (bad "non-premultiplied wl_buffer")
  return (next,⟨p.handle,b.handle,offset,argb s,a,d,c⟩)

/-- Accept only a well-formed release for a live busy slot of this pool. -/
def Pool.release (p : Pool lim) (r : Registry.State lim) (event : Frame) : Result (Pool lim) := do
  let first := event.objectId == p.first.handle.id
  let b := if first then p.first else p.second
  if (r.resolve p.handle).isNone || (r.resolve b.handle).isNone || !b.busy then
    throw (bad "stale or idle wl_buffer")
  let _ ← Arguments.unpack lim r.endian ⟨b.handle.id,0,[]⟩ event
  let idle := {b with busy := false}
  return if first then {p with first := idle} else {p with second := idle}

/-- Destroy idle buffers before their pool. The caller can now discard
the mapping. Object IDs still await wl_display.delete_id. -/
def Pool.destroy (p : Pool lim) (r : Registry.State lim) :
    Result (Registry.State lim × Array ByteArray) := do
  if p.first.busy || p.second.busy then throw (bad "wl_buffer still in use")
  let r ← r.retire p.first.handle
  let r ← r.retire p.second.handle
  let r ← r.retire p.handle
  let a ← Arguments.encode lim r.endian ⟨p.first.handle.id,0,[]⟩ []
  let b ← Arguments.encode lim r.endian ⟨p.second.handle.id,0,[]⟩ []
  let c ← Arguments.encode lim r.endian ⟨p.handle.id,1,[]⟩ []
  checked lim a b c
  return (r,#[a,b,c])

/-- An exhausted pool never yields a mapping write. -/
theorem Pool.busy (p : Pool lim) (r : Registry.State lim) (surface : Handle "wl_surface")
    (s : Surface) (a : p.first.busy = true) (b : p.second.busy = true) :
    ∃ err, p.submit r surface s = .error err := by
  unfold submit
  rw [a,b]
  exact ⟨_,rfl⟩

end LeanGtk.Wayland.Shm

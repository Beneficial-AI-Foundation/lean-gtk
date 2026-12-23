import LeanGtk.Backend.X11.Wire.Types

/-! # MIT-SHM version reply body (Plan.md §4.10 B-1, §8.4 "present")

X.Org xorgproto shmproto.h, `xShmQueryVersionReply`. The body stands apart from the
requests so that the session's reply decoder can import it, as with RandRReply.
-/

namespace LeanGtk.X11.Shm
open Bytes

/-- The server's version and identity. Only the version decides anything here. -/
structure Version where
  sharedPixmaps : UInt8
  major : UInt16
  minor : UInt16
  uid : UInt16
  gid : UInt16
  pixmapFormat : UInt8
  deriving DecidableEq, Repr

/-- Passing the memory as a descriptor needs version 1.2. -/
def Version.supported (v : Version) : Bool := v.major == 1 && v.minor ≥ 2

/-- Read the 24 bytes after the standard eight-byte reply header. The header's detail byte
is the shared-pixmap flag, passed in by the caller. -/
def replyBody (detail : UInt8) : Decoder Version := do
  let major ← Reader.u16le
  let minor ← Reader.u16le
  let uid ← Reader.u16le
  let gid ← Reader.u16le
  let format ← Reader.u8
  (fun r : Reader => r.skip 15 : Decoder Unit)
  return ⟨detail,major,minor,uid,gid,format⟩

/-- Reply body as the server writes it, for the layout law and the test peer. -/
def Version.body (v : Version) : Writer :=
  ((((((Writer.empty 24).u16le v.major).u16le v.minor).u16le v.uid).u16le v.gid).u8
    v.pixmapFormat).zeros 15

/-- The decoder recovers every version the server can write. -/
theorem replyBody_body (v : Version) :
    ∃ s, replyBody v.sharedPixmaps (.ofBytes v.body.bytes) = .ok (v,s) ∧ s.remaining = 0 := by
  let w1 := (Writer.empty 24).u16le v.major
  let w2 := w1.u16le v.minor
  let w3 := w2.u16le v.uid
  let w4 := w3.u16le v.gid
  let w5 := w4.u8 v.pixmapFormat
  have e5 : w5.Extends v.body.bytes := (Writer.zeros_spec w5 15).2
  have e4 : w4.Extends v.body.bytes := (Writer.extends_u8 _ _).trans e5
  have e3 : w3.Extends v.body.bytes := (Writer.extends_u16le _ _).trans e4
  have e2 : w2.Extends v.body.bytes := (Writer.extends_u16le _ _).trans e3
  have e1 : w1.Extends v.body.bytes := (Writer.extends_u16le _ _).trans e2
  have s0 : (Writer.empty 24).size = 0 := rfl
  have s1 : w1.size = 2 := by simp only [w1,Writer.size_u16le,s0]
  have s2 : w2.size = 4 := by simp only [w2,Writer.size_u16le,s1]
  have s3 : w3.size = 6 := by simp only [w3,Writer.size_u16le,s2]
  have s4 : w4.size = 8 := by simp only [w4,Writer.size_u16le,s3]
  have s5 : w5.size = 9 := by simp only [w5,Writer.size_u8,s4]
  have total : v.body.bytes.size = 24 := by
    show (w5.zeros 15).size = 24
    rw [(Writer.zeros_spec w5 15).1,s5]
  have stop : (Reader.ofBytes v.body.bytes).stop = 24 := total
  refine ⟨?_,?_,?_⟩
  rotate_left
  · simp only [replyBody,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure]
    rw [Reader.u16le_write (w := .empty 24) rfl (by rw [stop,s0]; decide) e1]
    dsimp only
    rw [Reader.u16le_write (w := w1) (by rw [s1]; rfl) (by simp only [Reader.advance,stop,s1]; decide) e2]
    dsimp only
    rw [Reader.u16le_write (w := w2) (by rw [s2]; rfl) (by simp only [Reader.advance,stop,s2]; decide) e3]
    dsimp only
    rw [Reader.u16le_write (w := w3) (by rw [s3]; rfl) (by simp only [Reader.advance,stop,s3]; decide) e4]
    dsimp only
    rw [Reader.u8_write (w := w4) (by rw [s4]; rfl) (by simp only [Reader.advance,stop,s4]; decide) e5]
    dsimp only
    rw [Reader.skip,Reader.take_pos _ _ _ (by simp only [Reader.advance,stop]; exact (by decide : 0+2+2+2+2+1+15 ≤ 24))]
  · simp only [Reader.remaining,Reader.advance,stop]; rfl

end LeanGtk.X11.Shm

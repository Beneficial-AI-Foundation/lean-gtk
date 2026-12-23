import LeanGtk.Backend.X11.Wire.Types

/-! # Present version reply body (Plan.md §4.10 B-1, §8.4 "present")

X.Org xorgproto present_proto.h, `xPresentQueryVersionReply`. The body stands apart from the
requests so that the session's reply decoder can import it, as with ShmReply. This is the X
Present extension. `Backend/X11/Present.lean` is about uploads and has nothing to do with it.
-/

namespace LeanGtk.X11.PresentExt
open Bytes

/-- The version that the server will speak on this connection. -/
structure Version where
  major : UInt32
  minor : UInt32
  deriving DecidableEq, Repr

/-- Everything used here exists since version 1.0. -/
def Version.supported (v : Version) : Bool := v.major == 1

/-- Read the 24 bytes after the standard eight-byte reply header. -/
def replyBody : Decoder Version := do
  let major ← Reader.u32le
  let minor ← Reader.u32le
  (fun r : Reader => r.skip 16 : Decoder Unit)
  return ⟨major,minor⟩

/-- Reply body as the server writes it, for the layout law and the test peer. -/
def Version.body (v : Version) : Writer :=
  (((Writer.empty 24).u32le v.major).u32le v.minor).zeros 16

/-- The decoder recovers every version the server can write. -/
theorem replyBody_body (v : Version) :
    ∃ s, replyBody (.ofBytes v.body.bytes) = .ok (v,s) ∧ s.remaining = 0 := by
  let w1 := (Writer.empty 24).u32le v.major
  let w2 := w1.u32le v.minor
  have e2 : w2.Extends v.body.bytes := (Writer.zeros_spec w2 16).2
  have e1 : w1.Extends v.body.bytes := (Writer.extends_u32le _ _).trans e2
  have s0 : (Writer.empty 24).size = 0 := rfl
  have s1 : w1.size = 4 := by simp only [w1,Writer.size_u32le,s0]
  have s2 : w2.size = 8 := by simp only [w2,Writer.size_u32le,s1]
  have total : v.body.bytes.size = 24 := by
    show (w2.zeros 16).size = 24
    rw [(Writer.zeros_spec w2 16).1,s2]
  have stop : (Reader.ofBytes v.body.bytes).stop = 24 := total
  refine ⟨?_,?_,?_⟩
  rotate_left
  · simp only [replyBody,bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure]
    rw [Reader.u32le_write (w := .empty 24) rfl (by rw [stop,s0]; decide) e1]
    dsimp only
    rw [Reader.u32le_write (w := w1) (by rw [s1]; rfl) (by simp only [Reader.advance,stop,s1]; decide) e2]
    dsimp only
    rw [Reader.skip,Reader.take_pos _ _ _ (by simp only [Reader.advance,stop]; exact (by decide : 0+4+4+16 ≤ 24))]
  · simp only [Reader.remaining,Reader.advance,stop]; rfl

end LeanGtk.X11.PresentExt

import LeanGtk.Backend.X11.Wire.PresentRequest
import LeanGtk.Backend.X11.Wire.Event

/-! # Present completion events (Plan.md §4.10 B-1, B-6)

X.Org xorgproto present_proto.h, `xPresentCompleteNotify`: a generic event of 40 bytes. The
core decoder has already checked the announced length against `Limits.displayReply` and cut
the event out of the stream. This decoder accepts one exact size and reads nothing else.
-/

namespace LeanGtk.X11.PresentExt
open Bytes Wire

/-- One CompleteNotify. `kind` is 0 for a pixmap and 1 for NotifyMSC. `mode` says how a pixmap
was shown. `ust` is in microseconds of a clock that the server chooses. -/
structure Complete where
  kind : UInt8
  mode : UInt8
  context : UInt32
  window : UInt32
  serial : UInt32
  ust : UInt64
  msc : UInt64
  deriving DecidableEq, Repr

/-- Event body as the server writes it, after the ten bytes of the generic header. -/
def Complete.body (c : Complete) : ByteArray :=
  Fields.w8 c.kind ++ (Fields.w8 c.mode ++ (Fields.w32 c.context ++ (Fields.w32 c.window ++
    (Fields.w32 c.serial ++ (w64 c.ust ++ (w64 c.msc ++ .empty))))))

/-- Bytes of a completion body. The whole event has ten more. -/
def Complete.size : Nat := 30

/-- Recognize only a real CompleteNotify of this extension with exactly its size. -/
def complete? (e : Extension) (event : ServerEvent) : Option Complete := do
  guard (e.valid && !event.sent)
  let .generic extension subtype data := event.data | none
  guard (extension == e.opcode && subtype == 1 && data.size == Complete.size)
  let (kind,b) ← Fields.r8 data
  let (mode,b) ← Fields.r8 b
  let (context,b) ← Fields.r32 b
  let (window,b) ← Fields.r32 b
  let (serial,b) ← Fields.r32 b
  let (ust,b) ← r64 b
  let (msc,_) ← r64 b
  return {kind,mode,context,window,serial,ust,msc}

/-- The body has the size that the decoder insists on. -/
theorem Complete.body_size (c : Complete) : c.body.size = Complete.size := by
  simp only [Complete.body,w64,ByteArray.size_append]
  rfl

/-- The decoder recovers every completion the server can write. -/
theorem complete_body (e : Extension) (c : Complete) (code : UInt8) (sequence : Option UInt16)
    (ok : e.valid) :
    complete? e ⟨code,false,sequence,.generic e.opcode 1 c.body⟩ = some c := by
  simp only [complete?,ok,c.body_size,Bool.not_false,Bool.and_self,beq_self_eq_true,guard,
    ↓reduceIte,bind,Option.bind,pure]
  simp only [Complete.body,Fields.read32,Fields.read8,read64]

/-- Whatever a client can send with SendEvent carries the synthetic bit and is ignored, and
so are other extensions, other event types and any other size. -/
theorem complete_real {e : Extension} {event : ServerEvent} {c : Complete}
    (h : complete? e event = some c) :
    event.sent = false ∧ ∃ data, event.data = .generic e.opcode 1 data ∧
      data.size = Complete.size := by
  simp only [complete?,guard,bind,Option.bind] at h
  split at h
  · contradiction
  rename_i real
  split at real
  · rename_i cond
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at cond
    refine ⟨cond.2,?_⟩
    split at h
    · rename_i extension subtype data shape
      split at h
      · contradiction
      rename_i checked
      split at checked
      · rename_i exact
        simp only [Bool.and_eq_true,beq_iff_eq] at exact
        exact ⟨data,by rw [shape,exact.1.1,exact.1.2],exact.2⟩
      · contradiction
    · contradiction
  · contradiction

end LeanGtk.X11.PresentExt

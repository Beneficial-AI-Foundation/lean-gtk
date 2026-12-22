import LeanGtk.Backend.X11.Wire.Reply

/-! # X11 error packets (Plan.md §3.4, §4.10 B-1, B-3)

A well-framed server error is a response to a request. A malformed packet
instead returns a toolkit decoding error. Neither case prints peer data.
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- Core error codes. Preserve numeric codes for unknown and extension errors. -/
inductive ErrorCode where
  | request | value | window | pixmap | atom | cursor | font | mismatch | drawable
  | access | alloc | colormap | gContext | idChoice | name | length | implementation
  | unknown (code : UInt8)
  | extension (code : UInt8)
  deriving Repr, DecidableEq

/-- Retain the detail word even for codes where its meaning is extension-specific.
For core errors, the minor opcode and unused bytes need not be zero. -/
structure ServerError where
  sequence : UInt16
  code : ErrorCode
  detail : UInt32
  minor : UInt16
  major : UInt8
  deriving Repr, DecidableEq

namespace ServerError

private def classify : UInt8 → ErrorCode
  | 1 => .request
  | 2 => .value
  | 3 => .window
  | 4 => .pixmap
  | 5 => .atom
  | 6 => .cursor
  | 7 => .font
  | 8 => .mismatch
  | 9 => .drawable
  | 10 => .access
  | 11 => .alloc
  | 12 => .colormap
  | 13 => .gContext
  | 14 => .idChoice
  | 15 => .name
  | 16 => .length
  | 17 => .implementation
  | code => if code < 128 then .unknown code else .extension code

private def fields : Decoder (UInt32 × UInt16 × UInt8) := do
  let _ ← (fun r : Reader => r.skip 4 : Decoder Unit)
  return (← Reader.u32le,← Reader.u16le,← Reader.u8)

/-- Decode an error from a stream, preserving the sequence to match the request. -/
def read (lim : Limits) : Decoder ServerError := fun r =>
  match Packet.read lim r with
  | .error e => .error e
  | .ok (p,s) =>
    if p.kind == .error && p.detail != 0 && p.size == 32 then
      match fields p.window with
      | .error e => .error e
      | .ok ((detail,minor,major),_) => .ok (⟨p.sequence,classify p.detail,detail,minor,major⟩,s)
    else .error (.malformed r.source r.pos "expected X11 error")

/-- Decode exactly one server error without any following messages. -/
def decode (lim : Limits) (input : ByteArray) : Result ServerError :=
  Packet.exactBuffer (read lim) input

end ServerError
end LeanGtk.X11.Wire

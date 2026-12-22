import LeanGtk.Backend.X11.Wire.Types
import Std.Data.TreeSet.Basic

/-! # RandR 1.5 reply bodies shared by session and standalone decoding (Plan.md §4.10 B-1, B-3) -/

namespace LeanGtk.X11.RandR
open Bytes

/-- Server's negotiated version of the extension. -/
structure Version where
  major : UInt32
  minor : UInt32
  deriving DecidableEq, Repr

/-- GetMonitors requires 1.5. A major version change can be incompatible. -/
def Version.supported (v : Version) : Bool := v.major == 1 && v.minor ≥ 5

/-- Expected replies. SelectInput is a void operation. -/
inductive Expected where
  | version
  | monitors
  deriving DecidableEq, Repr

/-- Root-relative geometry in device pixels. Millimeter information may
be unavailable even when the pixel dimensions are valid. -/
structure Monitor where
  name : UInt32
  primary : Bool
  automatic : Bool
  x : Int16
  y : Int16
  width : UInt16
  height : UInt16
  widthMM : UInt32
  heightMM : UInt32
  outputs : Array UInt32 := #[]
  deriving DecidableEq, Repr

/-- One complete active-monitor snapshot. -/
structure Snapshot where
  timestamp : UInt32
  monitors : Array Monitor
  deriving DecidableEq, Repr

/-- Typed reply data, associated with a sequence by the caller. -/
inductive Response where
  | version (v : Version)
  | monitors (snapshot : Snapshot)
  deriving DecidableEq, Repr

private def check (b : Bool) (msg : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def flag : Decoder Bool := do
  let value ← Reader.u8
  check (value ≤ 1) "invalid RandR boolean"
  return value == 1

private def monitor (left : Nat) : Decoder Monitor := do
  let name ← Reader.u32le
  check (name != 0) "empty monitor atom"
  let primary ← flag
  let automatic ← flag
  let count := (← Reader.u16le).toNat
  check (count ≤ left) "RandR output count exceeds reply"
  let x ← Reader.i16le
  let y ← Reader.i16le
  let width ← Reader.u16le
  let height ← Reader.u16le
  check (width > 0 && height > 0) "inactive RandR monitor"
  let mmX ← Reader.u32le
  let mmY ← Reader.u32le
  let mut outputs := #[]
  for _ in [:count] do
    let id ← Reader.u32le
    check (id != 0) "invalid RandR output"
    outputs := outputs.push id
  return ⟨name,primary,automatic,x,y,width,height,mmX,mmY,outputs⟩

private def snapshot (lim : Limits) : Decoder Snapshot := do
  let timestamp ← Reader.u32le
  let n := (← Reader.u32le).toNat
  let total := (← Reader.u32le).toNat
  skip 12
  let r ← get
  check (24*n+4*total == r.remaining) "inconsistent RandR reply counts"
  check (n+total ≤ lim.children) "RandR collection limit exceeded"
  let mut monitors := #[]
  let mut names : Std.TreeSet UInt32 := {}
  let mut left := total
  let mut primary := false
  for _ in [:n] do
    let m ← monitor left
    check (!(names.contains m.name)) "duplicate RandR monitor"
    check (!(primary && m.primary)) "multiple primary monitors"
    names := names.insert m.name
    primary := primary || m.primary
    left := left-m.outputs.size
    monitors := monitors.push m
  check (left == 0) "unused RandR output count"
  return ⟨timestamp,monitors⟩

/-- Read the payload after the standard eight-byte X11 reply header. -/
def replyBody (lim : Limits) (kind : Expected) : Decoder Response := do
  match kind with
  | .version =>
    let v := Version.mk (← Reader.u32le) (← Reader.u32le)
    skip 16
    return .version v
  | .monitors => return .monitors (← snapshot lim)

end LeanGtk.X11.RandR

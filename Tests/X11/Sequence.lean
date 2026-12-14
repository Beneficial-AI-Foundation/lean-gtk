import LeanGtk.Backend.X11.Sequence
import Tests.Kit.Suite

/-! # Synthetic X11 sequence and barrier tests (Plan.md §4.10 B-3) -/

namespace Tests.X11.Sequence

open LeanGtk LeanGtk.Bytes LeanGtk.X11.Wire LeanGtk.X11.Sequence

private def caps : Request.Caps := ⟨65535,none⟩
private def empty : State := {}
private def focus : Operation := .window .getInputFocus
private def mapOp : Operation := .window (.mapWindow 7)
private def limit (n : Nat) := { Limits.default with eventQueue := n }

private def frame (bytes : Array UInt8) : ByteArray :=
  ⟨bytes ++ Array.replicate (32 - bytes.size) 0⟩

private def read (s : State) (bytes : Array UInt8) :=
  Packet.exactBuffer (s.read .default) (frame bytes)

private def ordered : Bool := Id.run do
  let .ok (some a) := empty.issue .default caps mapOp 10 | return false
  let .ok (some b) := a.state.issue .default caps (.graphics .noOperation) 11 | return false
  let .ok (some c) := b.state.issue .default caps focus 12 | return false
  let .ok (some d) := c.state.issue .default caps mapOp 13 | return false
  if a.serial != 1 || d.serial != 4 || d.state.count != 4 then return false
  let .ok x := read d.state #[1,1,3,0,0,0,0,0,34] | return false
  let .reply ⟨3,.inputFocus 1 34⟩ := x.response | return false
  if x.entry.tag != 12 || x.state.count != 1 || x.state.acknowledged != 3 then return false
  if (read x.state #[1,1,3]).isOk then return false
  let .ok y := read x.state #[0,3,4,0,0,0,0,0,1,2,8] | return false
  let .error ⟨4,.window,0,513,8⟩ := y.response | return false
  return y.entry.tag == 13 && y.state.count == 0 && y.state.next == 5

private def mismatches : Bool := Id.run do
  let .ok (some a) := empty.issue .default caps mapOp 0 | return false
  let .ok (some b) := a.state.issue .default caps focus 1 | return false
  let .ok (some c) := b.state.issue .default caps focus 2 | return false
  -- Zero, reply to void, required reply skipped, future, event, wrong opcode, bad body.
  for bytes in [#[1,0,0],#[1,0,1],#[1,0,3],#[1,0,4],#[2,0,2],#[0,3,1,0,0,0,0,0,0,0,9],
      #[1,255,2]] do
    if (read c.state bytes).isOk then return false
  let .ok x := read c.state #[0,3,2,0,0,0,0,0,0,0,43] | return false
  let .ok y := read x.state #[1,0,3] | return false
  return x.entry.tag == 1 && y.entry.tag == 2 && y.state.count == 0

private def extension : Bool := Id.run do
  let .ok (some a) := empty.issue .default caps (.graphics (.bigRequestsEnable 150)) 7
    | return false
  if (read a.state #[0,2,1,0,0,0,0,0,1,0,150]).isOk then return false
  return (read a.state #[0,2,1,0,0,0,0,0,0,0,150]).isOk

private def small : Bool := Id.run do
  let .error (.limitExceeded .eventQueue 1 0) := empty.issue (limit 0) caps focus 0
    | return false
  let .error (.limitExceeded .eventQueue 2 1) := empty.issue (limit 1) caps mapOp 0
    | return false
  let .ok (some x) := empty.issue (limit 1) caps focus 0 | return false
  let .ok none := x.state.issue (limit 1) caps mapOp 1 | return false
  let .ok (some y) := x.state.issue (limit 2) caps mapOp 1 | return false
  let .ok a := read y.state #[1,0,1] | return false
  if !a.state.locked || !y.entry.sync || x.entry.sync then return false
  let .ok none := a.state.issue (limit 2) caps mapOp 1 | return false
  let .ok b := read a.state #[1,0,2] | return false
  return !b.state.locked && b.state.count == 0

private def wrap : Bool := Id.run do
  let s : State := { back := List.replicate 65534 (mapOp.pending 5), count := 65534,
                     size := by rw [List.length_replicate]; rfl }
  let .ok (some b) := s.issue (limit 70000) caps mapOp 8 | return false
  if b.entry != barrier || b.serial != 65535 || b.bytes != ⟨#[43,0,1,0]⟩ then return false
  let .ok none := b.state.issue (limit 70000) caps focus 8 | return false
  let .ok done := read b.state #[1,0,255,255] | return false
  let .ok (some a) := done.state.issue .default caps mapOp 8 | return false
  if a.serial != 65536 || a.entry != mapOp.pending 8 then return false
  let .ok e := read a.state #[0,3,0,0,0,0,0,0,0,0,8] | return false
  return e.state.acknowledged == 65536 && e.state.next == 65537

/-- Exercise actual typed request encoding and synthetic response bytes. -/
def suite : Suite where
  name := "x11.sequence"
  run := do
    let a ← expect "ordered replies, void requests and core errors" ordered
    let b ← expect "sequence, opcode and reply mismatches" mismatches
    let c ← expect "extension minor opcode" extension
    let d ← expect "queue capacities zero, one and two" small
    let e ← expect "forced round trip and 16-bit wrap" wrap
    return a + b + c + d + e

end Tests.X11.Sequence

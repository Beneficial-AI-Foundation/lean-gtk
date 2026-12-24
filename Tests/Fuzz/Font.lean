import LeanGtk.Text.Font.Face
import Tests.Kit.Gen

/-! # Deterministic TrueType properties (Plan.md §4.4 T-5, §9)

A trial starts from a fresh bundled font. Glyph-local changes query that exact
glyph through the public Face API, so lazy outline decoding is exercised as well
as face loading. All choices are functions of the campaign seed and trial number.
-/

namespace Tests.Fuzz.Font

open LeanGtk Tests.Kit

/-- A nonempty glyph interval in the source file. -/
structure Glyph where
  id : Nat
  start : Nat
  len : Nat

/-- Immutable input with checked locations for glyph-local changes. -/
structure Source where
  name : String
  bytes : ByteArray
  directoryEnd : Nat
  glyphs : Array Glyph

/-- Index one pinned source once, excluding blank glyphs with no bytes to change. -/
def source (name : String) (bytes : ByteArray) : Result Source := do
  let face ← Face.parse .default bytes
  let records := face.tables.directory.records
  let some glyf := Sfnt.findTable bytes records (Sfnt.tagOf "glyf")
    | throw (.notFound "glyf")
  let glyphs := face.outlines.spans.mapIdx fun i span =>
    Glyph.mk i (glyf.offset + span.start) (span.stop - span.start)
  let glyphs := glyphs.filter (·.len > 0)
  if glyphs.isEmpty then throw (.invalidArgument "no glyphs")
  return ⟨name, bytes, 12 + 16 * records.length, glyphs⟩

/-- Each successful outline must consist solely of closed quadratic contours.
Count closes independently of the parser and check the work and segment budgets. -/
def valid {n gid : Nat} (o : Sfnt.Glyf.Outline .default n gid) : Bool := Id.run do
  let mut drawing := false
  let mut closed := 0
  for cmd in o.path.cmds do
    match cmd with
    | .moveTo _ =>
      if drawing then return false
      drawing := true
    | .lineTo _ | .quadTo .. => if !drawing then return false
    | .close =>
      if !drawing then return false
      drawing := false
      closed := closed + 1
    | .cubicTo .. => return false
  let points := o.contours.foldl (fun k c => k + c.size) 0
  return !drawing && closed == o.contours.size && o.contours.all (!·.isEmpty) &&
    gid < n && points == o.work.points && points ≤ Limits.default.glyphPoints &&
    o.path.cmds.size ≤ 3 * points && o.work.bytes ≤ Limits.default.fontBytes &&
    o.work.calls > 0 && o.work.calls ≤ Sfnt.Glyf.maxOutlineCalls

/-- Distinguish expected early and lazy rejections from a property failure. -/
inductive Outcome where
  | rejected
  | outlineError
  | accepted
  | failed (message : String)

/-- Load a font and ask for one glyph. -/
def check (bytes : ByteArray) (gid : Nat) : Outcome :=
  match Face.parse .default bytes with
  | .error _ => .rejected
  | .ok f =>
    match f.outline gid with
    | .error _ => .outlineError
    | .ok o =>
      if valid o && (f.advanceOfGlyph gid).isSome then .accepted
      else .failed s!"invalid outline or advance for glyph {gid}"

private def change (bytes : ByteArray) (start count : Nat) (mask : UInt8) : ByteArray := Id.run do
  let mut b := bytes
  for i in [start:start+count] do
    if h : i < b.size then b := b.set i (b[i] ^^^ mask)
  return b

/-- Round-robin mutation families per source. Nonzero XOR and strict prefixes
ensure every case changes the source. The input is always reparsed from bytes. -/
def input (s : Source) (seed index round : Nat) : Option (Nat × ByteArray) := do
  let first := Rng.ofSeed seed
  let r := Rng.mk (first.state + goldenGamma * (3 * index.toUInt64))
  let (a,r) := r.next
  let (b,r) := r.next
  let (c,_) := r.next
  let g ← s.glyphs[b.toNat % s.glyphs.size]?
  let k := c.toNat
  let bit := (1 : UInt8) <<< ((a ^^^ b).toUInt8 % 8)
  let bytes := match round % 5 with
    | 0 => s.bytes.extract 0 (k % s.bytes.size)
    | 1 => change s.bytes (k % s.directoryEnd) 1 bit
    | 2 => change s.bytes (k % s.bytes.size) (1 + b.toNat % 8) 255
    | 3 => change s.bytes (g.start + k % g.len) 1 bit
    | _ =>
      let i := k % g.len
      change s.bytes (g.start + i) (min (g.len - i) (1 + b.toNat % 8)) 255
  return (g.id, bytes)

/-- One case, a function of the seed and its number only. -/
def trial (s : Source) (seed index round : Nat) : Outcome :=
  match input s seed index round with
  | none => .failed "empty corpus entry"
  | some (gid, bytes) => check bytes gid

end Tests.Fuzz.Font

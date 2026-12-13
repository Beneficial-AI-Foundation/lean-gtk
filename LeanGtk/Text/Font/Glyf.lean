import LeanGtk.Text.Font.Tables

/-!
# TrueType loca and glyph records (Plan.md §4.4 T-5)

Ported from `SafePdf/Core/Font/TrueType.lean` at
`c5e694d63eff613103037b9c273ecb072ad8a8ba`. Check the complete location table first,
then decode individual records on demand. Repeated flags cannot cross a point boundary.
Hinting instructions are skipped after checking their length. Composite expansion and
point attachment belong to the outline stage.
-/

namespace LeanGtk.Sfnt.Glyf

/-- An outline point in font units. -/
structure Point where
  /-- x coordinate. -/
  x : Int
  /-- y coordinate. -/
  y : Int
  /-- On-curve point (else a quadratic control point). -/
  onCurve : Bool
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A closed contour. -/
abbrev Contour := Array Point

/-- A component of a composite glyph. -/
structure Component where
  /-- The referenced glyph. -/
  glyph : Nat
  /-- The component flags. -/
  flags : Nat
  /-- First argument: x offset, or parent point number (point matching). -/
  arg1 : Int
  /-- Second argument: y offset, or child point number (point matching). -/
  arg2 : Int
  /-- F2Dot14 transform `[a b c d]` raw (`16384 = 1`): `x' = a·x + c·y`, `y' = b·x + d·y`. -/
  a : Int
  /-- See `a`. -/
  b : Int
  /-- See `a`. -/
  c : Int
  /-- See `a`. -/
  d : Int
  deriving Repr, Inhabited, BEq

/-- The shape of a validated glyph. -/
inductive Shape where
  /-- No outline (e.g. `space`). -/
  | empty
  /-- A simple glyph with decoded contours. -/
  | simple (contours : Array Contour)
  /-- A composite glyph. -/
  | composite (comps : Array Component)
  deriving Repr, Inhabited

/-- The bounds and decoded shape of one glyph. -/
structure Glyph where
  /-- Bounding box. -/
  xMin : Int
  /-- Bounding box. -/
  yMin : Int
  /-- Bounding box. -/
  xMax : Int
  /-- Bounding box. -/
  yMax : Int
  /-- Shape. -/
  shape : Shape
  deriving Repr, Inhabited

/-- Expand point flags, rejecting reserved bits and runs extending beyond the point array. -/
def decodeFlags (d : ByteArray) (pos rem : Nat) (acc : Array UInt8) : Option (Array UInt8 × Nat) :=
  match rem with
  | 0 => some (acc, pos)
  | n + 1 => do
    let f ← d[pos]?
    guard (f &&& 128 == 0)
    if f &&& 8 != 0 then
      let r ← d[pos + 1]?
      if r.toNat > n then none else
        decodeFlags d (pos + 2) (n - r.toNat) (acc ++ Array.replicate (r.toNat + 1) f)
    else decodeFlags d (pos + 1) n (acc.push f)
termination_by rem
decreasing_by all_goals omega

/-- Coordinate decoding for one axis (`short`/`same` are the flag bits: `2`/`16` for x, `4`/`32`
for y), accumulating deltas from `v`. Structural on the flag list. -/
def decodeCoords (d : ByteArray) (short same : UInt8) :
    List UInt8 → Nat → Int → Array Int → Option (Array Int × Nat)
  | [], pos, _, acc => some (acc, pos)
  | f :: fs, pos, v, acc =>
    if f &&& short != 0 then
      match u8At d pos with
      | some b =>
        let v' := if f &&& same != 0 then v + b else v - b
        decodeCoords d short same fs (pos + 1) v' (acc.push v')
      | none => none
    else if f &&& same != 0 then decodeCoords d short same fs pos v (acc.push v)
    else
      match i16At d pos with
      | some dv => decodeCoords d short same fs (pos + 2) (v + dv) (acc.push (v + dv))
      | none => none

/-- The end-point indices of `n` contours (from byte 10), required strictly increasing. -/
def endPoints (d : ByteArray) (n : Nat) : Option (Array Nat) :=
  (List.range n).foldlM (init := #[]) fun acc k => do
    let e ← u16At d (10 + 2 * k)
    match acc.back? with
    | some p => if p < e then some (acc.push e) else none
    | none => some (acc.push e)

/-- Split points into contours at the end-point indices. -/
def splitContours (pts : Array Point) (ends : Array Nat) : Array Contour :=
  (ends.foldl (fun (acc, start) e => (acc.push (pts.extract start (e + 1)), e + 1))
    ((#[] : Array Contour), 0)).1

/-- Total number of points in a list of contours. -/
def numPoints (cs : Array Contour) : Nat := cs.foldl (fun n c => n + c.size) 0

/-- Decode a simple record only after checking the endpoint-derived allocation size. -/
def decodeSimple (lim : Limits) (d : ByteArray) (n : Nat) : Result (Array Contour) := do
  let err := fun p msg => Error.malformed "glyf" p msg
  if n = 0 && d.size == 10 then return #[]
  if 12 + 2 * n > d.size then throw (err 10 "truncated end points")
  lim.check .glyphPoints n
  let some ends := endPoints d n | throw (err 10 "invalid end points")
  let np := match ends.back? with | some e => e + 1 | none => 0
  lim.check .glyphPoints np
  let some insLen := u16At d (10 + 2*n) | throw (err (10 + 2*n) "missing instruction length")
  let pos := 12 + 2*n + insLen
  if d.size < pos then throw (err (12 + 2*n) "truncated instructions")
  let some (flags, p1) := decodeFlags d pos np #[] | throw (err pos "invalid flags")
  let some (xs, p2) := decodeCoords d 2 16 flags.toList p1 0 #[] | throw (err p1 "truncated x")
  let some (ys, p3) := decodeCoords d 4 32 flags.toList p2 0 #[] | throw (err p2 "truncated y")
  if d.size < p3 || flags.size != np || xs.size != np || ys.size != np then
    throw (err p3 "point count mismatch")
  let pts := (List.range np).map fun k =>
    Point.mk (xs.getD k 0) (ys.getD k 0) ((flags.getD k 0) &&& 1 != 0)
  return splitContours pts.toArray ends

/-- Parse components while their records advance through this glyph. Only one transform
layout and one offset scaling policy can be selected per record. -/
def decodeComponents (d : ByteArray) (pos : Nat) (acc : Array Component)
    (hasInstructions : Bool := false) : Option (Array Component) := do
  let flags ← u16At d pos
  let gid ← u16At d (pos + 2)
  let transform := flags &&& 0xC8
  guard (transform == 0 || transform == 8 || transform == 0x40 || transform == 0x80)
  guard (flags &&& 0x1800 != 0x1800)
  let xy := flags &&& 2 != 0
  let ((a1, a2), p) ← if flags &&& 1 != 0 then do
      let x ← u16At d (pos + 4)
      let y ← u16At d (pos + 6)
      pure (if xy then (toI16 x, toI16 y) else ((x : Int), (y : Int)), pos + 8)
    else do
      let x ← u8At d (pos + 4)
      let y ← u8At d (pos + 5)
      pure (if xy then (toI8 x, toI8 y) else ((x : Int), (y : Int)), pos + 6)
  let (a, b, c, dd, p') ← if flags &&& 8 != 0 then do
      let s ← i16At d p
      pure (s, 0, 0, s, p + 2)
    else if flags &&& 0x40 != 0 then do
      let sx ← i16At d p
      let sy ← i16At d (p + 2)
      pure (sx, 0, 0, sy, p + 4)
    else if flags &&& 0x80 != 0 then do
      let a ← i16At d p
      let b ← i16At d (p + 2)
      let c ← i16At d (p + 4)
      let dd ← i16At d (p + 6)
      pure (a, b, c, dd, p + 8)
    else pure (16384, 0, 0, 16384, p)
  let acc := acc.push { glyph := gid, flags, arg1 := a1, arg2 := a2, a, b, c, d := dd }
  let ins := hasInstructions || flags &&& 0x100 != 0
  if _h : pos + 6 ≤ p' ∧ p' ≤ d.size then
    if flags &&& 0x20 != 0 then
      decodeComponents d p' acc ins
    else
      if ins then
        let len ← u16At d p'
        guard (p' + 2 + len ≤ d.size)
      return acc
  else none
termination_by d.size - pos
decreasing_by omega

/-- Record-level safety does not require expanding any child glyphs. -/
def Glyph.Valid (g : Glyph) (lim : Limits) (n : Nat) : Prop :=
  match g.shape with
  | .empty => True
  | .simple cs => numPoints cs ≤ lim.glyphPoints
  | .composite parts => ∀ c ∈ parts, c.glyph < n

/-- Decode one record. Empty intervals represent glyphs without ink. -/
def validateGlyph (lim : Limits) (d : ByteArray) (n : Nat) :
    Result {g : Glyph // g.Valid lim n} := do
  if d.size = 0 then return ⟨⟨0,0,0,0,.empty⟩, True.intro⟩
  let err := fun p msg => Error.malformed "glyf" p msg
  let read := fun p => match i16At d p with
    | some x => (Except.ok x : Result Int)
    | none => .error (err p "truncated header")
  let nc ← read 0
  let x0 ← read 2
  let y0 ← read 4
  let x1 ← read 6
  let y1 ← read 8
  if 0 ≤ nc then
    let cs ← decodeSimple lim d nc.toNat
    if h : numPoints cs ≤ lim.glyphPoints then return ⟨⟨x0,y0,x1,y1,.simple cs⟩,h⟩
    else throw (.limitExceeded .glyphPoints (numPoints cs) lim.glyphPoints)
  else
    let some parts := decodeComponents d 10 #[] | throw (err 10 "invalid component records")
    if h : parts.all (·.glyph < n) then
      return ⟨⟨x0,y0,x1,y1,.composite parts⟩, by
        change ∀ c ∈ parts, c.glyph < n
        intro c hc
        obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hc
        simp only [Array.all_eq_true, decide_eq_true_eq] at h
        exact h i hi⟩
    else throw (err 10 "component glyph out of range")

/-- `loca` entry `k` as a byte offset into `glyf`. -/
def locaAt (loca : ByteArray) (long : Bool) (k : Nat) : Option Nat :=
  if long then u32At loca (4 * k) else (u16At loca (2 * k)).map (2 * ·)

/-- Each successful short or long entry is entirely within the location table. -/
theorem locaAt_bounds {loca : ByteArray} {long : Bool} {k v : Nat}
    (h : locaAt loca long k = some v) :
    (if long then 4 else 2) * (k+1) ≤ loca.size := by
  cases long
  · simp only [locaAt, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases he : u16At loca (2*k) with
    | none => rw [he] at h; cases h
    | some x => have := u16At_some_lt he; omega
  · simp only [locaAt, ↓reduceIte] at h ⊢
    have := u32At_some_lt h; omega

/-- Half-open byte interval relative to the glyf table. Equal endpoints denote no ink. -/
structure Span (size : Nat) where
  start : Nat
  stop : Nat
  valid : start ≤ stop ∧ stop ≤ size

/-- Store validated locations and the original glyph data. Decoded point arrays are allocated
only when a glyph is requested, keeping the face's storage proportional to its input. -/
structure Font (lim : Limits) (n : Nat) where
  data : ByteArray
  spans : Array (Span data.size)
  count : spans.size = n
  size_le : data.size ≤ lim.fontBytes

/-- Check the entire location sequence. Each interval starts at the previous end. -/
def readGlyphs (lim : Limits) (glyf loca : ByteArray) (long : Bool) (n : Nat) :
    Result (Font lim n) := do
  lim.check .fontBytes loca.size
  if n ≥ 65536 then throw (.malformed "loca" 0 "glyph count exceeds uint16")
  if hsize : glyf.size ≤ lim.fontBytes then
    let stride := if long then 4 else 2
    if (n + 1) * stride > loca.size then throw (.malformed "loca" loca.size "truncated offsets")
    if locaAt loca long 0 != some 0 then throw (.malformed "loca" 0 "first glyph offset nonzero")
    let mut start := 0
    let mut spans : Array (Span glyf.size) := #[]
    for gid in [:n] do
      let pos := stride * (gid + 1)
      let some stop := locaAt loca long (gid + 1) | throw (.malformed "loca" pos "missing offset")
      if ok : start ≤ stop ∧ stop ≤ glyf.size then
        spans := spans.push ⟨start,stop,ok⟩
        start := stop
      else throw (.malformed "loca" pos "decreasing offset or offset past glyph data")
    if h : spans.size = n then return ⟨glyf,spans,h,hsize⟩
    else throw (.malformed "loca" 0 "wrong glyph count")
  else throw (.limitExceeded .fontBytes glyf.size lim.fontBytes)

namespace Font

variable {lim : Limits} {n : Nat}

/-- View exactly the bytes specified by the selected pair of offsets. -/
def slice (f : Font lim n) (gid : Nat) : Option ByteArray :=
  f.spans[gid]?.map fun r => f.data.extract r.start r.stop

/-- A returned slice has the declared length and belongs to an in-range glyph. -/
theorem slice_bounds {f : Font lim n} {gid : Nat} {b : ByteArray}
    (h : f.slice gid = some b) : gid < n ∧ ∃ r, f.spans[gid]? = some r ∧
      r.start ≤ r.stop ∧ r.stop ≤ f.data.size ∧ b.size = r.stop - r.start := by
  unfold slice at h
  cases hr : f.spans[gid]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h; cases h
    have hi := (getElem?_eq_some_iff.mp hr).choose
    rw [f.count] at hi
    refine ⟨hi,r,rfl,r.valid.1,r.valid.2,?_⟩
    rw [ByteArray.size_extract]
    have := r.valid
    omega

/-- Fetch the validated record of one glyph. This step never follows component references. -/
def glyph (f : Font lim n) (gid : Nat) : Result Glyph := do
  let some d := f.slice gid | throw (.invalidArgument "glyph id out of range")
  return (← validateGlyph lim d n).val

/-- Successful decoding checks the glyph id and all child ids or the complete point count. -/
theorem glyph_valid {f : Font lim n} {gid : Nat} {g : Glyph} (h : f.glyph gid = .ok g) :
    gid < n ∧ g.Valid lim n := by
  unfold glyph at h
  cases hs : f.slice gid with
  | none => rw [hs] at h; cases h
  | some d =>
    simp only [hs] at h
    cases hv : validateGlyph lim d n with
    | error e => rw [hv] at h; cases h
    | ok out => rw [hv] at h; cases h; exact ⟨(slice_bounds hs).1, out.property⟩

end Font
end LeanGtk.Sfnt.Glyf

namespace LeanGtk.Sfnt

/-- Open a TrueType face's glyph data, respecting the location format from head and
the glyph count from maxp. -/
def Tables.glyf (t : Tables) (lim : Limits) : Result (Glyf.Font lim t.numGlyphs) := do
  lim.check .fontBytes t.directory.bytes.size
  let data ← t.directory.requireTable "glyf"
  let loca ← t.directory.requireTable "loca"
  Glyf.readGlyphs lim data loca t.directory.head.longLoca t.numGlyphs

end LeanGtk.Sfnt

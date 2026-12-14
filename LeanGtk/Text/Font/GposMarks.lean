import LeanGtk.Text.Font.OpenTypeLayout

/-! # Unhinted mark attachment (Plan.md §4.4 T-5, T-6)

[GPOS types 4, 5, 6 and 9](https://learn.microsoft.com/en-us/typography/opentype/spec/gpos),
[GDEF mark sets](https://learn.microsoft.com/en-us/typography/opentype/spec/gdef) and
[device records](https://learn.microsoft.com/en-us/typography/opentype/spec/chapter2).

The caller chooses an eligible parent and, for a ligature, the component
that absorbed the original base. Return a mark origin relative to that
parent's positioned origin. Coordinates are unscaled design units, y up.
Hint-specific contour points and device deltas are checked but not applied.
Variation indices and lookup flags other than UseMarkFilteringSet are declined.

Check all selected mark records and matrices once, charging aliased records
again on each visit. Keep arrays in the original table slice. A query then
uses coverage binary searches and direct indexing, without parsing an
entire table for every glyph pair.
-/

namespace LeanGtk.Sfnt.GposMarks
open OpenTypeLayout

variable {lim : Limits} {n : Nat}

/-- A zero-based ligature component, ordinary base, or earlier mark. -/
inductive Parent where
  | base
  | ligature (component : Nat)
  | mark
  deriving DecidableEq, Repr

private def Parent.lookupType : Parent → Nat
  | .base => 4
  | .ligature _ => 5
  | .mark => 6

/-- A signed attachment point in glyph-local font coordinates. -/
structure Anchor where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Both matched points and the lookup and class that selected them. -/
structure Attachment where
  lookup : Nat
  markClass : Nat
  parent : Anchor
  mark : Anchor
  deriving DecidableEq, Repr

/-- Mark origin relative to the positioned parent, before font scaling. -/
def Attachment.dx (a : Attachment) : Int := a.parent.x - a.mark.x

/-- Positive y in the font is upward, opposite the usual device axis. -/
def Attachment.dy (a : Attachment) : Int := a.parent.y - a.mark.y

/-- The returned translation makes both attachment points coincide. -/
theorem Attachment.aligns (a : Attachment) :
    a.dx + a.mark.x = a.parent.x ∧ a.dy + a.mark.y = a.parent.y := by
  simp [dx,dy]

private def err (pos : Nat) (msg : String) := Error.malformed "GPOS" pos msg

private def spend (left count : Nat) : Result Nat :=
  if count ≤ left then .ok (left-count)
  else .error (err 0 "excessive mark attachment references")

private def device (d : OpenTypeLayout.Directory lim n) (base field : Nat) : Result Unit := do
  let off ← d.word field
  if off == 0 then return
  let p ← target .gpos d.bytes.size base off 6
  let lo ← d.word p
  let hi ← d.word (p+2)
  let bits ← match ← d.word (p+4) with
    | 1 => pure 2
    | 2 => pure 4
    | 3 => pure 8
    | 0x8000 => throw (.unsupported "GPOS variable anchor")
    | _ => throw (err p "invalid device format")
  if hi < lo then throw (err p "inverted device range")
  let _ ← d.records (p+6) (((hi+1-lo)*bits+15)/16) 2

private def anchor (d : OpenTypeLayout.Directory lim n) (p : Nat) : Result Anchor := do
  match ← d.word p with
  | 1 => pure ()
  | 2 => lim.check .glyphPoints ((← d.word (p+6))+1)
  | 3 =>
    device d p (p+6)
    device d p (p+8)
  | _ => throw (.unsupported "GPOS anchor format")
  return ⟨toI16 (← d.word (p+2)),toI16 (← d.word (p+4))⟩

-- GDEF has its own offset origin and is not a GSUB/GPOS directory.
private structure Filter where
  bytes : ByteArray
  ranges : Bool
  records : RecordSpan bytes.size

private def gdefWord (bytes : ByteArray) (p : Nat) : Result Nat :=
  match u16At bytes p with
  | some v => .ok v
  | none => .error (.malformed "GDEF" p "truncated mark set")

private def readFilter (bytes : ByteArray) (n index left : Nat) : Result (Filter × Nat) := do
  let word := gdefWord bytes
  let some version := u32At bytes 0 | throw (.malformed "GDEF" 0 "missing version")
  if version != 0x10002 && version != 0x10003 then throw (.unsupported "GDEF mark sets version")
  let sets ← word 12
  if sets == 0 || (← word sets) != 1 then throw (.malformed "GDEF" sets "invalid mark sets")
  let list ← RecordSpan.check "GDEF" bytes.size (sets+4) (← word (sets+2)) 4
  if index ≥ list.count then throw (.malformed "GDEF" sets "invalid mark set index")
  let some off := u32At bytes (list.start+4*index) | throw (.malformed "GDEF" sets "missing offset")
  let p := sets+off
  let format ← word p
  if off == 0 || (format != 1 && format != 2) then throw (.malformed "GDEF" p "invalid coverage")
  let ranges := format == 2
  let records ← RecordSpan.check "GDEF" bytes.size (p+4) (← word (p+2)) (if ranges then 6 else 2)
  let remaining ← spend left records.count
  let mut next := 0
  let mut total := 0
  for i in [:records.count] do
    let field := records.start+i*records.stride
    let lo ← word field
    let hi ← if ranges then word (field+2) else pure lo
    if lo < next || hi < lo || hi ≥ n then
      throw (.malformed "GDEF" field "invalid mark coverage record")
    if ranges then
      if (← word (field+4)) != total then throw (.malformed "GDEF" field "mark coverage gap")
    next := hi+1
    total := total + (hi+1-lo)
  return (⟨bytes,ranges,records⟩,remaining)

private def Filter.contains (f : Filter) (glyph : Nat) : Result Bool := do
  let word := gdefWord f.bytes
  let some i ← f.records.lowerBound (fun p => word (if f.ranges then p+2 else p)) glyph
    | return false
  return (← word (f.records.start+i.val*f.records.stride)) ≤ glyph

private structure Subtable (n : Nat) where
  lookup : Nat
  kind : Nat
  filter : Option Filter
  marks : Coverage n
  parents : Coverage n
  classes : Nat
  markArray : Nat
  parentArray : Nat

/-- A reusable checked attachment plan for one font. No GPOS table
produces an empty plan, preserving plain fonts. -/
structure Plan (lim : Limits) (n : Nat) where
  private mk ::
  private directory : Option (OpenTypeLayout.Directory lim n)
  private subtables : Array (Subtable n)
  work : subtables.size ≤ lim.fontBytes

/-- Number of selected mark subtables, including extension lookups. -/
def Plan.size (p : Plan lim n) : Nat := p.subtables.size

private def coverage (d : OpenTypeLayout.Directory lim n) (base field left : Nat) :
    Result (Coverage n × Nat) := do
  let p ← d.relative base field 4
  let remaining ← spend left (← d.word (p+2))
  return (← d.coverage p,remaining)

private def markAt (d : OpenTypeLayout.Directory lim n) (s : Subtable n) (i : Nat) :
    Result (Nat × Anchor) := do
  let field := s.markArray+2+i*4
  let cls ← d.word field
  if cls ≥ s.classes then throw (err field "mark class outside array")
  return (cls,← anchor d (← d.relative s.markArray (field+2) 6))

private def pointAt (d : OpenTypeLayout.Directory lim n) (base index : Nat) : Result (Option Anchor) := do
  let off ← d.word (base+2+index*2)
  if off == 0 then return none
  return some (← anchor d (← target .gpos d.bytes.size base off 6))

private def matrix (d : OpenTypeLayout.Directory lim n) (base rows classes left : Nat) : Result Nat := do
  let cells ← d.records (base+2) (rows*classes) 2
  let remaining ← spend left cells.count
  for i in [:cells.count] do
    let _ ← pointAt d base i
  return remaining

private def readSubtable (d : OpenTypeLayout.Directory lim n) (l : Lookup d.bytes.size)
    (filter : Option Filter) (i left : Nat) : Result (Subtable n × Nat) := do
  let p ← d.subtable l i 12
  if (← d.word p) != 1 then throw (.unsupported "GPOS mark positioning format")
  let (marks,left) ← coverage d p (p+2) left
  let (parents,left) ← coverage d p (p+4) left
  let classes ← d.word (p+6)
  if classes == 0 then throw (err p "empty mark class set")
  let ma ← d.relative p (p+8) 2
  let pa ← d.relative p (p+10) 2
  if (← d.word ma) != marks.count || (← d.word pa) != parents.count then
    throw (err p "coverage and attachment counts disagree")
  let s : Subtable n := ⟨l.index,l.lookupType,filter,marks,parents,classes,ma,pa⟩
  let _ ← d.records (ma+2) marks.count 4
  let left ← spend left marks.count
  for j in [:marks.count] do
    let _ ← markAt d s j
  if l.lookupType != 5 then return (s,← matrix d pa parents.count classes left)
  let _ ← d.records (pa+2) parents.count 2
  let mut remaining ← spend left parents.count
  for j in [:parents.count] do
    let atPos ← d.relative pa (pa+2+j*2) 2
    let components ← d.word atPos
    if components == 0 then throw (err atPos "ligature with no components")
    remaining ← matrix d atPos components classes remaining
  return (s,remaining)

/-- Compile the selected GPOS attachment lookups. Other lookup types
belong to their own consumers. Validate GDEF only when a filter is used. -/
def compile {d : OpenTypeLayout.Directory lim n} (selected : Selection d) (gdef : ByteArray := {}) :
    Result (Plan lim n) := do
  if d.kind != .gpos then throw (.invalidArgument "mark positioning needs GPOS")
  lim.check .fontBytes gdef.size
  let mut left := d.bytes.size + gdef.size
  let mut tables := #[]
  for l in selected.lookups do
    if l.lookupType < 4 || l.lookupType > 6 then continue
    if l.flags != 0 && l.flags != 16 then throw (.unsupported "GPOS mark lookup flags")
    let mut filter := none
    if let some index := l.markFilteringSet then
      let (f,remaining) ← readFilter gdef n index left
      filter := some f
      left := remaining
    left ← spend left l.offsets.count
    for i in [:l.offsets.count] do
      let (s,remaining) ← readSubtable d l filter i left
      tables := tables.push s
      left := remaining
  if h : tables.size ≤ lim.fontBytes then return ⟨some d,tables,h⟩
  throw (err 0 "excessive mark subtables")

/-- Read marks for the chosen script and language, defaulting to latn.
Supply the same selector as the shaper when using another script. -/
def load (lim : Limits) (tables : Tables)
    (selector : Selector := {features := ["mark","mkmk"]}) :
    Result (Plan lim tables.numGlyphs) := do
  let some d ← OpenTypeLayout.load lim .gpos tables | return ⟨none,#[],by simp⟩
  compile (← d.select selector) ((tables.directory.table "GDEF").getD {})

private def parentAnchor (d : OpenTypeLayout.Directory lim n) (s : Subtable n) (parent : Parent)
    (index cls : Nat) : Result (Option Anchor) := do
  let pa := s.parentArray
  if let .ligature component := parent then
    let p ← d.relative pa (pa+2+index*2) 2
    if component ≥ (← d.word p) then throw (.invalidArgument "ligature component outside attachment")
    return ← pointAt d p (component*s.classes+cls)
  pointAt d pa (index*s.classes+cls)

/-- Query one explicit parent and mark, in glyph IDs from the same face.
Take the first matching subtable and class anchor in lookup order. Missing
coverage and null parent anchors are normal misses. For a mark-to-mark
pair both marks must pass the lookup's optional GDEF filter. -/
def Plan.attach (p : Plan lim n) (parent : Parent) (base mark : Nat) :
    Result (Option Attachment) := do
  if base ≥ n || mark ≥ n then throw (.invalidArgument "mark glyph outside font")
  let some d := p.directory | return none
  for s in p.subtables do
    if s.kind != parent.lookupType then continue
    let some i ← s.marks.index? mark | continue
    let some j ← s.parents.index? base | continue
    if let some f := s.filter then
      if !(← f.contains mark) then continue
      if parent == .mark then
        if !(← f.contains base) then continue
    let (cls,point) ← markAt d s i.val
    let some onParent ← parentAnchor d s parent j.val cls | continue
    return some ⟨s.lookup,cls,onParent,point⟩
  return none

end LeanGtk.Sfnt.GposMarks

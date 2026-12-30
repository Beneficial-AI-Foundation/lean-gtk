import LeanGtk.Text.Font.Gpos
import Std.Data.HashSet.Basic

/-!
# Shared OpenType layout readers (Plan.md §3.7, §4.4 T-5, T-6)

[Common layout tables](https://learn.microsoft.com/en-us/typography/opentype/spec/chapter2),
[GSUB](https://learn.microsoft.com/en-us/typography/opentype/spec/gsub) and
[GPOS](https://learn.microsoft.com/en-us/typography/opentype/spec/gpos).

Positions are local to the checked GSUB or GPOS slice. Validate each visited
record array before traversing it. Bound aggregate references before walking
aliased arrays. Select the base features of the requested language system.
The variation directory is checked but variation conditions are not applied.
No lookup is executed here. Consumers must handle or decline lookup flags,
including mark filters, and budget nested contextual applications separately.
-/

namespace LeanGtk.Sfnt.OpenTypeLayout

/-- The two layout tables have distinct lookup and extension type spaces. -/
inductive Kind where
  | gsub | gpos
  deriving DecidableEq, Repr

/-- The SFNT directory tag of the selected table. -/
def Kind.tag : Kind → String
  | .gsub => "GSUB"
  | .gpos => "GPOS"

private def Kind.extension : Kind → Nat
  | .gsub => 7
  | .gpos => 9

private def Kind.supported (k : Kind) (t : Nat) : Bool :=
  t > 0 && t ≤ (if k == .gsub then 8 else 9)

private def err (k : Kind) (off : Nat) (msg : String) := Error.malformed k.tag off msg

private def read16 (k : Kind) (data : ByteArray) (atPos : Nat) : Result Nat :=
  match u16At data atPos with
  | some v => .ok v
  | none => .error (err k atPos "missing uint16")

private def read32 (k : Kind) (data : ByteArray) (atPos : Nat) : Result Nat :=
  match u32At data atPos with
  | some v => .ok v
  | none => .error (err k atPos "missing uint32")

/-- Required relative offsets must point forward to a complete object. -/
def target (kind : Kind) (size base offset need : Nat) : Result Nat :=
  if 0 < offset ∧ base + offset + need ≤ size then .ok (base + offset)
  else .error (err kind base "invalid required offset")

/-- Both the forward progress and the requested payload extent hold on success. -/
theorem target_bounds {k : Kind} {size base off need pos : Nat}
    (h : target k size base off need = .ok pos) :
    base < pos ∧ pos + need ≤ size := by
  unfold target at h
  split at h
  · cases h; omega
  · cases h

private def listSpan (k : Kind) (data : ByteArray) (field stride : Nat) :
    Result (RecordSpan data.size) := do
  let p ← target k data.size 0 (← read16 k data field) 2
  RecordSpan.check k.tag data.size (p+2) (← read16 k data p) stride

/-- One bounded table and its three complete top-level arrays. Nested
offsets are checked when the corresponding feature or lookup is read. -/
structure Directory (lim : Limits) (numGlyphs : Nat) where
  private mk ::
  kind : Kind
  bytes : ByteArray
  scripts : RecordSpan bytes.size
  features : RecordSpan bytes.size
  lookups : RecordSpan bytes.size
  variations : Option Nat
  size_le : bytes.size ≤ lim.fontBytes
  glyph_range : 0 < numGlyphs ∧ numGlyphs < 65536

/-- Read version 1.0 or 1.1 of a layout table. A non-null variation
offset must lead to a complete version 1.0 variation record array. -/
def parse (lim : Limits) (kind : Kind) (bytes : ByteArray) (numGlyphs : Nat) :
    Result (Directory lim numGlyphs) := do
  if sz : bytes.size ≤ lim.fontBytes then
    if glyphs : 0 < numGlyphs ∧ numGlyphs < 65536 then
      let v ← read32 kind bytes 0
      if v != 0x10000 && v != 0x10001 then throw (.unsupported "OpenType Layout version")
      let mut variations := none
      if v == 0x10001 then
        let offset ← read32 kind bytes 10
        if offset != 0 then
          let p ← target kind bytes.size 0 offset 8
          if (← read32 kind bytes p) != 0x10000 then throw (.unsupported "FeatureVariations version")
          let _ ← RecordSpan.check kind.tag bytes.size (p+8) (← read32 kind bytes (p+4)) 8
          variations := some p
      return ⟨kind,bytes,← listSpan kind bytes 4 6,← listSpan kind bytes 6 6,
        ← listSpan kind bytes 8 2,variations,sz,glyphs⟩
    throw (.invalidArgument "OpenType glyph count")
  throw (.limitExceeded .fontBytes bytes.size lim.fontBytes)

/-- Load an optional table without copying the whole font into a second parser. -/
def load (lim : Limits) (kind : Kind) (tables : Tables) :
    Result (Option (Directory lim tables.numGlyphs)) := do
  lim.check .fontBytes tables.directory.bytes.size
  let some data := tables.directory.table kind.tag | return none
  return some (← parse lim kind data tables.numGlyphs)

variable {lim : Limits} {n : Nat}

/-- Read one big-endian unsigned word in the directory's table. -/
def Directory.word (d : Directory lim n) (pos : Nat) : Result Nat :=
  read16 d.kind d.bytes pos

/-- Read one big-endian unsigned long word in the directory's table. -/
def Directory.longWord (d : Directory lim n) (pos : Nat) : Result Nat :=
  read32 d.kind d.bytes pos

/-- Resolve an Offset16 at `field` relative to `base`. -/
def Directory.relative (d : Directory lim n) (base field need : Nat) : Result Nat := do
  target d.kind d.bytes.size base (← d.word field) need

/-- Validate a record span for a lookup-specific payload. -/
def Directory.records (d : Directory lim n) (pos count stride : Nat) :
    Result (RecordSpan d.bytes.size) :=
  RecordSpan.check d.kind.tag d.bytes.size pos count stride

/-- A lookup has a single effective type, even with Extension wrappers.
Keep the original flags and optional GDEF mark filter for the shaper. -/
structure Lookup (size : Nat) where
  private mk ::
  index : Nat
  base : Nat
  lookupType : Nat
  flags : Nat
  markFilteringSet : Option Nat
  extension : Bool
  offsets : RecordSpan size
  stride : offsets.stride = 2

private def resolve (d : Directory lim n) (base field raw need : Nat) : Result (Nat × Nat) := do
  if raw != d.kind.extension then return (raw,← d.relative base field need)
  let sub ← d.relative base field 8
  let t ← d.word (sub+2)
  if (← d.word sub) != 1 || !d.kind.supported t || t == raw then
    throw (err d.kind sub "invalid extension lookup")
  return (t,← target d.kind d.bytes.size sub (← d.longWord (sub+4)) need)

private def readLookup (d : Directory lim n) (index budget : Nat) :
    Result (Lookup d.bytes.size) := do
  if index ≥ d.lookups.count then throw (err d.kind d.lookups.start "invalid lookup index")
  let p ← d.relative (d.lookups.start-2) (d.lookups.start+index*2) 6
  let raw ← d.word p
  if !d.kind.supported raw then throw (.unsupported "OpenType lookup type")
  let flags ← d.word (p+2)
  if flags &&& 0xe0 != 0 then throw (err d.kind (p+2) "reserved lookup flags")
  let count ← d.word (p+4)
  if count == 0 || count > budget then throw (err d.kind p "empty or excessive subtable array")
  if fits : p+6 + count*2 ≤ d.bytes.size then
    let filter ← if flags &&& 0x10 != 0 then some <$> d.word (p+6+count*2) else pure none
    let (kind,_) ← resolve d p (p+6) raw 2
    for i in [1:count] do
      let (other,_) ← resolve d p (p+6+i*2) raw 2
      if kind != other then throw (err d.kind p "mixed extension lookup types")
    return ⟨index,p,kind,flags,filter,raw == d.kind.extension,⟨p+6,count,2,fits⟩,rfl⟩
  throw (err d.kind p "truncated subtable offset array")

/-- Resolve an absolute LookupList index, including references from
contextual actions to lookups absent from the top-level feature plan. -/
def Directory.lookup (d : Directory lim n) (index : Nat) : Result (Lookup d.bytes.size) :=
  readLookup d index d.bytes.size

/-- Resolve a subtable index in lookup order. The returned position points
through any extension wrapper and has at least `need` readable bytes. -/
def Directory.subtable (d : Directory lim n) (l : Lookup d.bytes.size) (index : Nat)
    (need : Nat := 2) : Result Nat := do
  if index ≥ l.offsets.count then throw (err d.kind l.base "invalid subtable index")
  let raw := if l.extension then d.kind.extension else l.lookupType
  let (kind,pos) ← resolve d l.base (l.offsets.start+index*2) raw need
  if kind != l.lookupType then throw (err d.kind l.base "wrong subtable type")
  return pos


/-- Four-byte tags. Try the requested script before DFLT and the named
language before the selected script's default language. Required features
are always active. An empty feature list requests just the required one. -/
structure Selector where
  script : String := "latn"
  language : Option String := none
  features : List String := []
  deriving Repr

/-- A selected feature with its original zero-based lookup references. -/
structure Feature where
  index : Nat
  tag : String
  required : Bool
  lookups : Array Nat
  deriving Repr

/-- A bounded plan over one directory. Selected features retain their own
references. Shared lookups execute once in LookupList order. -/
structure Selection (d : Directory lim n) where
  private mk ::
  script : Option String
  language : Option String
  features : Array Feature
  lookups : Array (Lookup d.bytes.size)
  work : (lookups.toList.map (fun l => l.offsets.count)).sum ≤ d.bytes.size

private def checkedTag (s : String) : Result Nat := do
  if s.utf8ByteSize != 4 || !s.toList.all (fun c => 32 ≤ c.toNat && c.toNat ≤ 126) then
    throw (.invalidArgument "expected four printable ASCII tag bytes")
  return tagOf s

private def tagged (d : Directory lim n) (a : RecordSpan d.bytes.size) (want : Nat)
    (fallback : Option Nat := none) : Result (Option (Nat × Nat)) := do
  let mut alt := none
  for i in [:a.count] do
    let p := a.start+6*i
    let t ← d.longWord p
    if t == want then return some (t,p+4)
    if some t == fallback then alt := some (t,p+4)
  return alt

private structure Language where
  script : String
  tag : Option String
  pos : Nat

private def languageFor (d : Directory lim n) (s : Selector) : Result (Option Language) := do
  let script ← checkedTag s.script
  let language ← s.language.mapM checkedTag
  let some (tag,field) ← tagged d d.scripts script (some (tagOf "DFLT")) | return none
  let base ← d.relative (d.scripts.start-2) field 4
  let languages ← d.records (base+4) (← d.word (base+2)) 6
  if let some key := language then
    if let some (_,pos) ← tagged d languages key then
      return some ⟨tagName tag,s.language,← d.relative base pos 6⟩
  let offset ← d.word base
  if offset == 0 then return none
  return some ⟨tagName tag,none,← target d.kind d.bytes.size base offset 6⟩

private def enabledFeatures (d : Directory lim n) (language : Language)
    (tags : Std.HashSet Nat) : Result (Array Feature × Array Bool) := do
  let p := language.pos
  if (← d.word p) != 0 then throw (err d.kind p "reserved lookup order")
  let required ← d.word (p+2)
  let indices ← d.records (p+6) (← d.word (p+4)) 2
  let mut seen := Array.replicate d.features.count false
  let mut selected := Array.replicate d.lookups.count false
  let mut features := #[]
  let mut budget := d.bytes.size
  for i in [:indices.count+1] do
    let index ← if i == 0 then pure required else d.word (indices.start+(i-1)*2)
    if i == 0 && index == 0xffff then continue
    if index ≥ d.features.count then throw (err d.kind p "invalid feature index")
    if seen[index]?.getD false then continue
    seen := seen.setIfInBounds index true
    let r := d.features.start+6*index
    let tag ← d.longWord r
    if index != required && !tags.contains tag then continue
    let base ← d.relative (d.features.start-2) (r+4) 4
    let params ← d.word base
    if params != 0 then
      let _ ← target d.kind d.bytes.size base params 2
    let refs ← d.records (base+4) (← d.word (base+2)) 2
    if refs.count > budget then throw (err d.kind base "excessive aliased feature references")
    budget := budget-refs.count
    let mut lookups := #[]
    for j in [:refs.count] do
      let lookup ← d.word (refs.start+2*j)
      if lookup ≥ d.lookups.count then throw (err d.kind base "invalid feature lookup index")
      lookups := lookups.push lookup
      selected := selected.setIfInBounds lookup true
    features := features.push (Feature.mk index (tagName tag) (index == required) lookups)
  return (features,selected)

/-- Resolve script, language, features and lookups. A missing script or
language system yields an empty plan. Bad references are errors. -/
def Directory.select (d : Directory lim n) (s : Selector) : Result (Selection d) := do
  lim.check .children s.features.length
  let mut tags : Std.HashSet Nat := ∅
  for tag in s.features do tags := tags.insert (← checkedTag tag)
  let some lang ← languageFor d s | return ⟨none,none,#[],#[],by simp⟩
  let (features,selected) ← enabledFeatures d lang tags
  let mut lookups := #[]
  let mut remaining := d.bytes.size
  for i in [:d.lookups.count] do
    if selected[i]?.getD false then
      let l ← readLookup d i remaining
      remaining := remaining - l.offsets.count
      lookups := lookups.push l
  if ok : (lookups.toList.map (fun l => l.offsets.count)).sum ≤ d.bytes.size then
    return ⟨some lang.script,lang.tag,features,lookups,ok⟩
  throw (err d.kind d.lookups.start "excessive aliased subtable references")

/-- Reuse the original pair-positioning reader without reinterpreting
GSUB type 2 as GPOS. The same adjacent-pair limitations apply as in Gpos.pair. -/
def Selection.pairs {d : Directory lim n} (s : Selection d) : Result (Gpos n) := do
  if d.kind != .gpos then throw (.invalidArgument "pair positioning needs GPOS")
  let pairs := s.lookups.filterMap fun l =>
    if l.lookupType == 2 then
      some (⟨l.base,l.extension,l.offsets,l.stride⟩ : PairLookup d.bytes.size)
    else none
  if ok : (pairs.toList.map (fun l => l.offsets.count)).sum ≤ d.bytes.size then
    if few : (pairs.toList.map (fun l => l.offsets.count)).sum ≤ maxPairTables then return ⟨d.bytes,pairs,ok,few⟩
    throw (.unsupported "font with more than 1024 pair positioning subtables")
  throw (err d.kind d.lookups.start "excessive pair references")


/-- A sorted, disjoint coverage map. Format 2 ranges stay compressed.
The table slice is shared with the directory. -/
structure Coverage (n : Nat) where
  private mk ::
  kind : Kind
  bytes : ByteArray
  ranges : Bool
  entries : RecordSpan bytes.size
  count : Nat
  count_le : count ≤ n

/-- Validate Coverage formats 1 and 2 at an absolute position in a
layout table. Reject duplicates, descending or overlapping ranges,
out-of-font glyphs and gaps in the coverage indices. -/
def Directory.coverage (d : Directory lim n) (base : Nat) : Result (Coverage n) := do
  let format ← d.word base
  if format != 1 && format != 2 then throw (.unsupported "OpenType coverage format")
  let ranges := format == 2
  let entries ← d.records (base+4) (← d.word (base+2)) (if ranges then 6 else 2)
  let mut next := 0
  let mut count := 0
  for i in [:entries.count] do
    let p := entries.start+i*entries.stride
    let lo ← d.word p
    let hi ← if ranges then d.word (p+2) else pure lo
    if lo < next || hi < lo || hi ≥ n then throw (err d.kind p "invalid glyph coverage")
    if ranges then
      if (← d.word (p+4)) != count then throw (err d.kind (p+4) "discontinuous coverage")
    next := hi+1
    count := count + (hi+1-lo)
  if h : count ≤ n then return ⟨d.kind,d.bytes,ranges,entries,count,h⟩
  throw (err d.kind base "excessive glyph coverage")

/-- Follow a required Offset16 to a complete coverage map. -/
def Directory.coverageAt (d : Directory lim n) (base field : Nat) : Result (Coverage n) := do
  d.coverage (← d.relative base field 4)

/-- Binary search by the last glyph of each record. The returned index
is suitable for parallel arrays after checking their declared counts. -/
def Coverage.index? (c : Coverage n) (glyph : Nat) : Result (Option (Fin c.count)) := do
  if glyph ≥ n then throw (.invalidArgument "coverage glyph outside font")
  let read := read16 c.kind c.bytes
  let some i ← c.entries.lowerBound (fun pos => read (if c.ranges then pos+2 else pos)) glyph
    | return none
  let p := c.entries.start+i.val*c.entries.stride
  let lo ← read p
  if glyph < lo then return none
  let index ← if c.ranges then do
      let first ← read (p+4)
      pure (first + (glyph-lo))
    else pure i.val
  if h : index < c.count then return some ⟨index,h⟩
  throw (err c.kind p "coverage index outside map")

/-- Any returned coverage index is smaller than the font's glyph count. -/
theorem Coverage.index_lt (c : Coverage n) (i : Fin c.count) : i.val < n :=
  Nat.lt_of_lt_of_le i.isLt c.count_le

/-- A successful Offset16 leaves its complete requested header readable. -/
theorem Directory.relative_bounds (d : Directory lim n) {base field need pos : Nat}
    (h : d.relative base field need = .ok pos) :
    base < pos ∧ pos + need ≤ d.bytes.size := by
  unfold relative at h
  cases e : d.word field with
  | error => rw [e] at h; cases h
  | ok off =>
    rw [e] at h
    exact target_bounds (k := d.kind) (off := off) h

private theorem resolve_bounds (d : Directory lim n) {base field raw need kind pos : Nat}
    (h : resolve d base field raw need = .ok (kind,pos)) : pos + need ≤ d.bytes.size := by
  unfold resolve at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i _ e
      cases h
      exact (d.relative_bounds e).2
  · repeat first | split at h | contradiction
    all_goals first | contradiction | (rename_i _ e; cases h; exact (target_bounds e).2)

/-- Resolved ordinary and extension lookup headers both fit the table. -/
theorem Directory.subtable_bounds (d : Directory lim n) {l : Lookup d.bytes.size}
    {i need pos : Nat} (h : d.subtable l i need = .ok pos) :
    i < l.offsets.count ∧ pos + need ≤ d.bytes.size := by
  unfold subtable at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i pair eq
    rcases pair with ⟨kind,offset⟩
    split at h
    · cases h
    cases h
    exact ⟨by omega, resolve_bounds d eq⟩

end LeanGtk.Sfnt.OpenTypeLayout

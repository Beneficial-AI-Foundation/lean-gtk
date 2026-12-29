import LeanGtk.Text.Font.Sfnt

/-!
# Unicode character maps (Plan.md §3.7, §4.4 T-5, task 3.4b)

Port of safe-pdf `SafePdf/Core/Font/TrueType.lean` at
`c5e694d63eff613103037b9c273ecb072ad8a8ba`. Keep the segment index proof,
glyph range proof and Unicode preference order. Check each supported subtable against
its own declared length, including indirect format 4 glyph runs. Store offsets into one
shared table so aliased encoding records do not multiply its memory footprint.
-/

namespace LeanGtk.Sfnt

/-- Maximum encoding records accepted, as in the source reader. -/
def maxCmaps : Nat := 64

/-- Supported subtable layouts, with counts from their headers. -/
inductive CmapSub where
  | f4 (segCount : Nat)
  | f6 (first count : Nat)
  | f12 (nGroups : Nat)
  deriving Repr, Inhabited

/-- Minimum size of a subtable, including all fixed arrays and excluding the optional
format 4 glyph array. -/
def CmapSub.minimum : CmapSub → Nat
  | .f4 seg => 16 + 8 * seg
  | .f6 _ count => 10 + 2 * count
  | .f12 n => 16 + 12 * n

/-- A supported encoding and the interval of its subtable within the cmap. -/
structure CmapRecord where
  platform : Nat
  encoding : Nat
  base : Nat
  length : Nat
  sub : CmapSub
  deriving Repr

/-- Both the subtable itself and its fixed arrays fit their enclosing buffers. -/
def CmapRecord.inBounds (r : CmapRecord) (size : Nat) : Bool :=
  r.base + r.length ≤ size && r.sub.minimum ≤ r.length

/-- A character map keeps one table and a bounded list of validated views of its bytes. -/
structure Cmap where
  bytes : ByteArray
  numGlyphs : Nat
  records : List CmapRecord
  count_le : records.length ≤ maxCmaps
  ranges : ∀ r ∈ records, r.base + r.length ≤ bytes.size ∧ r.sub.minimum ≤ r.length

/-- Check an indirect format 4 glyph address. The offset is relative to its own
idRangeOffset word. Only aligned words in this subtable's glyph array are readable. -/
def glyphAddress (base length seg i ro delta : Nat) : Option Nat :=
  let addr := base + 16 + 6 * seg + 2 * i + ro + 2 * delta
  if ro % 2 = 0 ∧ base + 16 + 8 * seg ≤ addr ∧ addr + 2 ≤ base + length then
    some addr
  else none

/-- Each accepted indirect glyph address identifies a complete aligned entry after
the segment arrays, before the subtable end. -/
theorem glyphAddress_bounds {base length seg i ro delta addr : Nat}
    (h : glyphAddress base length seg i ro delta = some addr) :
    base + 16 + 8 * seg ≤ addr ∧ addr + 2 ≤ base + length ∧ (addr - base) % 2 = 0 := by
  simp only [glyphAddress] at h
  split at h
  · cases h; omega
  · cases h

private def validate4 (d : ByteArray) (base length seg : Nat) : Bool := Id.run do
  if u16At d (base + 14 + 2 * seg) != some 0 then return false
  let mut next := 0
  for i in [:seg] do
    let some stop := u16At d (base + 14 + 2 * i) | return false
    let some start := u16At d (base + 16 + 2 * seg + 2 * i) | return false
    let some ro := u16At d (base + 16 + 6 * seg + 2 * i) | return false
    if start < next || stop < start then return false
    if ro != 0 && ((glyphAddress base length seg i ro 0).isNone ||
        (glyphAddress base length seg i ro (stop - start)).isNone) then return false
    next := stop + 1
  return next == 65536

private def validate12 (d : ByteArray) (base n : Nat) : Bool := Id.run do
  let mut next := 0
  for i in [:n] do
    let some start := u32At d (base + 16 + 12*i) | return false
    let some stop := u32At d (base + 20 + 12*i) | return false
    if start < next || stop < start || stop > 0x10FFFF then return false
    next := stop + 1
  return true

private def parseRecord (d : ByteArray) (n i : Nat) : Result (Option CmapRecord) := do
  let pos := 4 + 8*i
  let err := fun off msg => Error.malformed "cmap" off msg
  let some p := u16At d pos | throw (err pos "missing platform")
  let some e := u16At d (pos+2) | throw (err (pos+2) "missing encoding")
  let some base := u32At d (pos+4) | throw (err (pos+4) "missing offset")
  if base < 4 + 8*n then throw (err (pos+4) "subtable inside directory")
  let some fmt := u16At d base | throw (err (pos+4) "bad subtable offset")
  if fmt != 4 && fmt != 6 && fmt != 12 then return none
  let some length := (if fmt == 12 then u32At d (base+4) else u16At d (base+2))
    | throw (err base "missing subtable length")
  let minimum := if fmt == 12 then 16 else if fmt == 4 then 16 else 10
  if length < minimum || base + length > d.size then
    throw (err base "invalid subtable length")
  if fmt == 4 then
    let some twice := u16At d (base+6) | throw (err base "missing segment count")
    let seg := twice / 2
    if seg == 0 || twice % 2 != 0 || length % 2 != 0 || 16 + 8*seg > length ||
        !validate4 d base length seg then throw (err base "invalid format 4 segments")
    return some ⟨p,e,base,length,.f4 seg⟩
  if fmt == 6 then
    let some first := u16At d (base+6) | throw (err base "missing first code")
    let some count := u16At d (base+8) | throw (err base "missing code count")
    if first + count > 65536 || 10 + 2*count > length then
      throw (err base "invalid format 6 range")
    return some ⟨p,e,base,length,.f6 first count⟩
  let some groups := u32At d (base+12) | throw (err base "missing group count")
  if u16At d (base+2) != some 0 || 16 + 12*groups > length ||
      groups > 0x110000 || !validate12 d base groups then
    throw (err base "invalid format 12 groups")
  return some ⟨p,e,base,length,.f12 groups⟩

private def parseRecords (d : ByteArray) : Result (List CmapRecord) := do
  if u16At d 0 != some 0 then throw (.malformed "cmap" 0 "invalid version")
  let some n := u16At d 2 | throw (.malformed "cmap" 2 "missing record count")
  if n > maxCmaps || 4 + 8*n > d.size then
    throw (.malformed "cmap" 2 "invalid encoding record count")
  let rs ← (List.range n).mapM (parseRecord d n)
  let supported := rs.filterMap id
  if supported.isEmpty then throw (.unsupported "no supported cmap subtable")
  return supported

/-- Parse a cmap table slice with the glyph count from maxp. Skip unsupported formats
and report malformed supported ones with table-relative byte offsets. -/
def parseCmap (d : ByteArray) (numGlyphs : Nat) : Result Cmap := do
  let rs ← parseRecords d
  if h : rs.length ≤ maxCmaps ∧ rs.all (fun r => r.inBounds d.size) = true then
    return ⟨d, numGlyphs, rs, h.1, by
      simpa only [List.all_eq_true, CmapRecord.inBounds, Bool.and_eq_true, decide_eq_true_eq]
        using h.2⟩
  else throw (.malformed "cmap" 0 "out-of-bounds encoding records")

/-- A parsed character map uses exactly the original bytes and the supplied glyph bound. -/
theorem parseCmap_info {d : ByteArray} {numGlyphs : Nat} {c : Cmap}
    (h : parseCmap d numGlyphs = .ok c) : c.bytes = d ∧ c.numGlyphs = numGlyphs := by
  unfold parseCmap at h
  cases hr : parseRecords d with
  | error e => rw [hr] at h; cases h
  | ok rs =>
    rw [hr] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- Read a font's cmap using its validated directory and maximum profile. -/
def Directory.cmap (d : Directory) : Result Cmap := do
  parseCmap (← d.requireTable "cmap") d.numGlyphs

/-- The glyph limit in a font's character map is the one from its maximum profile. -/
theorem Directory.cmap_glyphs {d : Directory} {c : Cmap} (h : d.cmap = .ok c) :
    c.numGlyphs = d.numGlyphs := by
  unfold cmap at h
  cases ht : d.requireTable "cmap" with
  | error e => rw [ht] at h; cases h
  | ok bytes =>
    rw [ht] at h
    exact (parseCmap_info (d := bytes) (numGlyphs := d.numGlyphs) h).2

/-- Format 4 segment search: the first segment `i ≥ i₀` with `endCode[i] ≥ c`, scanning at
most `fuel` segments (called with `fuel = segCount`). -/
def seg4Find (d : ByteArray) (base seg c : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i < seg then
      match u16At d (base + 14 + 2 * i) with
      | some e => if c ≤ e then some i else seg4Find d base seg c fuel (i + 1)
      | none => none
    else none

/-- **Format 4 walk bound**: the segment found is a valid segment index (`< segCount`). -/
theorem seg4Find_lt (d : ByteArray) (base seg c : Nat) :
    ∀ (fuel i j : Nat), seg4Find d base seg c fuel i = some j → j < seg := by
  intro fuel
  induction fuel with
  | zero => intro i j h; simp only [seg4Find] at h; cases h
  | succ fuel ih =>
    intro i j h
    simp only [seg4Find] at h
    split at h
    · split at h
      · split at h
        · cases h; assumption
        · exact ih _ _ h
      · cases h
    · cases h

/-- The number of segments is enough fuel. More changes nothing. -/
theorem seg4Find_enough (d : ByteArray) (base seg c : Nat) :
    ∀ (fuel i more : Nat), seg ≤ i + fuel →
      seg4Find d base seg c (fuel + more) i = seg4Find d base seg c fuel i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i more h
    cases more with
    | zero => rfl
    | succ more => rw [Nat.zero_add,seg4Find,seg4Find,ite_eq_right (by omega)]
  | succ fuel ih =>
    intro i more h
    rw [Nat.succ_add]
    simp only [seg4Find,ih (i+1) more (by omega)]

/-- Format 4 lookup (raw result; `0` = missing glyph). -/
def lookup4 (d : ByteArray) (base length seg c : Nat) : Option Nat := do
  let i ← seg4Find d base seg c seg 0
  let start ← u16At d (base + 16 + 2 * seg + 2 * i)
  if c < start then none else
  let delta ← u16At d (base + 16 + 4 * seg + 2 * i)
  let roPos := base + 16 + 6 * seg + 2 * i
  let ro ← u16At d roPos
  if ro = 0 then some ((c + delta) % 65536)
  else
    let addr ← glyphAddress base length seg i ro (c - start)
    let g ← u16At d addr
    if g = 0 then some 0 else some ((g + delta) % 65536)

/-- Format 12 group search over at most `fuel` groups (called with `fuel = nGroups`). -/
def group12Find (d : ByteArray) (base c : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    match u32At d (base + 16 + 12 * k), u32At d (base + 20 + 12 * k),
        u32At d (base + 24 + 12 * k) with
    | some s, some e, some g =>
      if s ≤ c ∧ c ≤ e then some (g + (c - s)) else group12Find d base c fuel (k + 1)
    | _, _, _ => none

private def CmapRecord.lookup (m : CmapRecord) (d : ByteArray) (c : Nat) : Option Nat :=
  match m.sub with
  | .f4 seg => lookup4 d m.base m.length seg c
  | .f6 first count =>
    if first ≤ c ∧ c < first + count then u16At d (m.base + 10 + 2 * (c - first)) else none
  | .f12 n => group12Find d m.base c n 0

/-- Look `c` up in subtable `(p, e)`; a result `0` or `≥ numGlyphs` is no glyph. -/
def Cmap.lookupIn (f : Cmap) (p e c : Nat) : Option Nat :=
  match f.records.find? (fun m => m.platform == p && m.encoding == e) with
  | some m =>
    match m.lookup f.bytes c with
    | some g => if 0 < g ∧ g < f.numGlyphs then some g else none
    | none => none
  | none => none

/-- First success of a list of lookups `(platform, encoding, code)`. -/
def Cmap.firstOf (f : Cmap) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | (p, e, c) :: rest =>
    match f.lookupIn p e c with
    | some g => some g
    | none => f.firstOf rest

/-- A lookup succeeds only with a real glyph: `0 < gid < numGlyphs`. -/
theorem Cmap.lookupIn_lt {f : Cmap} {p e c g : Nat} (h : f.lookupIn p e c = some g) :
    0 < g ∧ g < f.numGlyphs := by
  unfold Cmap.lookupIn at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- The glyph of a Unicode scalar value through the Unicode cmaps. -/
def Cmap.glyphOfUnicode (f : Cmap) (u : Nat) : Option Nat :=
  f.firstOf [(3, 10, u), (0, 6, u), (0, 4, u), (3, 1, u), (0, 3, u), (0, 2, u), (0, 1, u),
    (0, 0, u)]

/-- Trying several encoding records cannot weaken the font's glyph bound. -/
theorem Cmap.firstOf_lt (f : Cmap) (queries : List (Nat × Nat × Nat)) (g : Nat)
    (h : f.firstOf queries = some g) : 0 < g ∧ g < f.numGlyphs := by
  induction queries with
  | nil => cases h
  | cons q qs ih =>
    obtain ⟨p, e, c⟩ := q
    rw [firstOf] at h
    cases hl : f.lookupIn p e c with
    | none => rw [hl] at h; exact ih h
    | some j => rw [hl] at h; cases h; exact lookupIn_lt hl

/-- A successful Unicode lookup always returns a nonzero in-range glyph id. -/
theorem Cmap.glyphOfUnicode_lt {f : Cmap} {u g : Nat} (h : f.glyphOfUnicode u = some g) :
    0 < g ∧ g < f.numGlyphs := f.firstOf_lt _ _ h

end LeanGtk.Sfnt

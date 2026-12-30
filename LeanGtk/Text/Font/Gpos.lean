import LeanGtk.Text.Font.Kern

/-!
# OpenType pair positioning (Plan.md §4.4 T-5, phase 3)

Select the requested script's default language system and horizontal kern feature.
Consider each selected lookup once in lookup-list order and take the first matching
subtable per lookup. Support PairPos 1/2 and ExtensionPos wrapping PairPos. Queries are
for two already adjacent glyphs. Mark filtering, contextual lookups and variable/device
deltas belong to the full shaper. Return both glyphs' unscaled design-unit values.

Subtable offsets stay relative to one directory-checked GPOS slice. Check each accessed
array as a whole before selecting a record. Leave pair sets and class matrices in place,
so their declared product never drives an allocation.

References: [GPOS](https://learn.microsoft.com/en-us/typography/opentype/spec/gpos),
[common tables](https://learn.microsoft.com/en-us/typography/opentype/spec/chapter2).
-/

namespace LeanGtk.Sfnt

/-- One glyph's positioning changes in font units. -/
structure Adjustment where
  xPlacement : Int := 0
  yPlacement : Int := 0
  xAdvance : Int := 0
  yAdvance : Int := 0
  deriving BEq, Repr

instance : Add Adjustment where
  add a b := ⟨a.xPlacement+b.xPlacement, a.yPlacement+b.yPlacement,
    a.xAdvance+b.xAdvance, a.yAdvance+b.yAdvance⟩

/-- Separate adjustments to the first and second glyph. -/
structure PairAdjustment where
  first : Adjustment := {}
  second : Adjustment := {}
  deriving BEq, Repr

instance : Add PairAdjustment where
  add a b := ⟨a.first+b.first, a.second+b.second⟩

/-- A selected pair lookup, with a checked array of subtable offsets. -/
structure PairLookup (size : Nat) where
  base : Nat
  extension : Bool
  offsets : RecordSpan size
  stride : offsets.stride = 2

/-- The original positioning table and selected lookups. The sum of the counts of
subtable references visited in a query is bounded by the size of the table and by a fixed number. -/
structure Gpos (numGlyphs : Nat) where
  bytes : ByteArray
  lookups : Array (PairLookup bytes.size)
  work : (lookups.toList.map (fun l => l.offsets.count)).sum ≤ bytes.size
  few : (lookups.toList.map (fun l => l.offsets.count)).sum ≤ maxPairTables

namespace Gpos

private def err (pos : Nat) (msg : String) := Error.malformed "GPOS" pos msg

private def word (d : ByteArray) (pos : Nat) : Result Nat :=
  match u16At d pos with
  | some n => .ok n
  | none => .error (err pos "missing word")

private def longWord (d : ByteArray) (pos : Nat) : Result Nat :=
  match u32At d pos with
  | some n => .ok n
  | none => .error (err pos "missing long word")

/-- Resolve a required relative offset to a complete header within GPOS. -/
def target (size base off minBytes : Nat) : Result Nat :=
  if off > 0 ∧ base + off + minBytes ≤ size then .ok (base+off)
  else .error (err base "invalid relative offset")

/-- A successful relative reference points past its base and fits its parent. -/
theorem target_bounds {size base off n pos : Nat} (h : target size base off n = .ok pos) :
    base < pos ∧ pos + n ≤ size := by
  unfold target at h
  split at h
  · cases h; omega
  · cases h

private def rel (d : ByteArray) (base pos minBytes : Nat) : Result Nat := do
  target d.size base (← word d pos) minBytes

-- Locate a range whose inclusive endpoints contain the glyph. The final word is
-- the first coverage index for a coverage range, or the class for a class range.
private def rangeEntry (d : ByteArray) (base n gid : Nat) : Result (Option (Nat × Nat)) := do
  let s ← RecordSpan.check "GPOS" d.size (base+4) (← word d (base+2)) 6
  let some i ← s.lowerBound (fun p => word d (p+2)) gid | return none
  let p := s.start + i.val*6
  let first ← word d p
  let last ← word d (p+2)
  if first > last || last ≥ n then throw (err p "invalid glyph range")
  if gid < first then return none
  return some (first, ← word d (p+4))

private def coverage (d : ByteArray) (base n gid : Nat) : Result (Option Nat) := do
  match ← word d base with
  | 1 =>
    let s ← RecordSpan.check "GPOS" d.size (base+4) (← word d (base+2)) 2
    let some i ← s.lowerBound (word d) gid | return none
    let found ← word d (s.start + 2*i.val)
    if found ≥ n then throw (err base "coverage glyph outside face")
    return if found == gid then some i.val else none
  | 2 =>
    let some (start, index) ← rangeEntry d base n gid | return none
    return some (index + (gid - start))
  | _ => throw (err base "unknown coverage format")

private def classOf (d : ByteArray) (base n gid : Nat) : Result Nat := do
  match ← word d base with
  | 1 =>
    let first ← word d (base+2)
    let count ← word d (base+4)
    if first + count > n then throw (err base "invalid glyph class range")
    let _ ← RecordSpan.check "GPOS" d.size (base+6) count 2
    if gid < first || gid ≥ first + count then return 0
    word d (base+6 + 2*(gid-first))
  | 2 => return ((← rangeEntry d base n gid).map Prod.snd).getD 0
  | _ => throw (err base "unknown class definition format")

private def valueSize (fmt : Nat) : Nat :=
  (List.range 8).foldl (fun acc k => acc + 2 * ((fmt >>> k) % 2)) 0

private def readValue (d : ByteArray) (origin pos fmt : Nat) : Result Adjustment := do
  let mut out : Adjustment := {}
  let mut p := pos
  for k in [:8] do
    if (fmt >>> k) % 2 == 1 then
      let v ← word d p
      match k with
      | 0 => out := {out with xPlacement := toI16 v}
      | 1 => out := {out with yPlacement := toI16 v}
      | 2 => out := {out with xAdvance := toI16 v}
      | 3 => out := {out with yAdvance := toI16 v}
      | _ =>
        if v != 0 then
          let _ ← target d.size origin v 6
          pure ()
      p := p+2
  return out

private def values (d : ByteArray) (origin pos f1 f2 : Nat) : Result PairAdjustment := do
  let a ← readValue d origin pos f1
  let b ← readValue d origin (pos + valueSize f1) f2
  return ⟨a,b⟩

/-- Resolve an entry in a class-pair matrix, checking both class indices separately. -/
def matrixIndex (rows cols i j : Nat) : Option Nat :=
  if i < rows ∧ j < cols then some (i*cols+j) else none

/-- A class pair selects a record within the full checked matrix. -/
theorem matrixIndex_lt {rows cols i j k : Nat} (h : matrixIndex rows cols i j = some k) :
    i < rows ∧ j < cols ∧ k < rows * cols := by
  unfold matrixIndex at h
  split at h
  · rename_i ht
    cases h
    have := Nat.mul_le_mul_right cols ht.1
    rw [Nat.succ_mul] at this
    omega
  · cases h

private def pairData (d : ByteArray) (base n left right : Nat) :
    Result (Option PairAdjustment) := do
  let fmt ← word d base
  let cov ← rel d base (base+2) 4
  let f1 ← word d (base+4)
  let f2 ← word d (base+6)
  if f1 > 255 || f2 > 255 then throw (err base "reserved value format bits")
  let stride := valueSize f1 + valueSize f2
  let some ix ← coverage d cov n left | return none
  match fmt with
  | 1 =>
    let count ← word d (base+8)
    let offsets ← RecordSpan.check "GPOS" d.size (base+10) count 2
    if ix ≥ count then throw (err base "coverage index outside pair sets")
    let pairs ← rel d base (offsets.start + 2*ix) 2
    let s ← RecordSpan.check "GPOS" d.size (pairs+2) (← word d pairs) (2+stride)
    let some i ← s.lowerBound (word d) right | return none
    let p := s.start + i.val*s.stride
    let second ← word d p
    if second ≥ n then throw (err p "pair glyph outside face")
    if second != right then return none
    return some (← values d pairs (p+2) f1 f2)
  | 2 =>
    let c1 ← rel d base (base+8) 4
    let c2 ← rel d base (base+10) 4
    let rows ← word d (base+12)
    let cols ← word d (base+14)
    let matrix ← RecordSpan.check "GPOS" d.size (base+16) (rows*cols) stride
    let i ← classOf d c1 n left
    let j ← classOf d c2 n right
    let some k := matrixIndex rows cols i j | throw (err base "class outside pair matrix")
    return some (← values d base (matrix.start + k*stride) f1 f2)
  | _ => throw (err base "unknown pair positioning format")

/-- Query an individual PairPos subtable within the GPOS bytes. A successful match
can have zero adjustment, distinct from falling through to a subsequent subtable. -/
def pairAt (d : ByteArray) (base n left right : Nat) : Result (Option PairAdjustment) :=
  if left < n ∧ right < n then pairData d base n left right
  else .error (.invalidArgument "GPOS glyph index")

/-- PairPos queries reject out-of-range glyphs before any subtable access. -/
theorem pairAt_bounds {d : ByteArray} {base n left right : Nat} {out : Option PairAdjustment}
    (h : pairAt d base n left right = .ok out) : left < n ∧ right < n := by
  unfold pairAt at h
  split at h
  · assumption
  · cases h

private def defaultLanguage (d : ByteArray) (scripts tag : Nat) : Result (Option Nat) := do
  let n ← word d scripts
  let _ ← RecordSpan.check "GPOS" d.size (scripts+2) n 6
  let mut fallback := none
  let mut selected := none
  for i in [:n] do
    let p := scripts+2+6*i
    let t ← longWord d p
    if t == tag then selected := some p
    if t == tagOf "DFLT" then fallback := some p
  let some p := selected.orElse (fun _ => fallback) | return none
  let script ← rel d scripts (p+4) 4
  let off ← word d script
  if off == 0 then return none
  return some (← target d.size script off 6)

private def kernFeature (d : ByteArray) (lang features : Nat) : Result (Option Nat) := do
  let n ← word d features
  let _ ← RecordSpan.check "GPOS" d.size (features+2) n 6
  let count ← word d (lang+4)
  let _ ← RecordSpan.check "GPOS" d.size (lang+6) count 2
  for j in [:count+1] do
    let index ← word d (if j == 0 then lang+2 else lang+6 + 2*(j-1))
    if j == 0 && index == 65535 then continue
    if index ≥ n then throw (err lang "invalid feature index")
    let p := features+2+6*index
    if (← longWord d p) == tagOf "kern" then
      return some (← rel d features (p+4) 4)
  return none

private def lookupsFor (d : ByteArray) (feature lookups : Nat) :
    Result (Array (PairLookup d.size)) := do
  let n ← word d lookups
  let _ ← RecordSpan.check "GPOS" d.size (lookups+2) n 2
  let count ← word d (feature+2)
  let _ ← RecordSpan.check "GPOS" d.size (feature+4) count 2
  -- The feature's indices need not be sorted and may repeat. Apply the selected
  -- lookups in increasing lookup-list order without duplicates.
  let mut selected := Array.replicate n false
  for j in [:count] do
    let i ← word d (feature+4+2*j)
    if i ≥ n then throw (err feature "invalid lookup index")
    selected := selected.setIfInBounds i true
  let mut out := #[]
  for i in [:n] do
    if selected[i]?.getD false then
      let base ← rel d lookups (lookups+2+2*i) 6
      let kind ← word d base
      if kind != 2 && kind != 9 then continue
      let cnt ← word d (base+4)
      if h : base+6 + cnt*2 ≤ d.size then
        out := out.push (⟨base, kind == 9, ⟨base+6,cnt,2,h⟩, rfl⟩ : PairLookup d.size)
      else throw (err base "truncated lookup")
  return out

/-- Select horizontal kerning in the script's default language system, falling back
to DFLT when the requested script is absent. An absent feature yields no lookups. -/
def parse (d : ByteArray) (n : Nat) (script : String := "latn") : Result (Gpos n) := do
  let version ← longWord d 0
  if version != 0x10000 && version != 0x10001 then throw (.unsupported "GPOS version")
  let scripts ← rel d 0 4 2
  let features ← rel d 0 6 2
  let lookups ← rel d 0 8 2
  let some lang ← defaultLanguage d scripts (tagOf script) | return ⟨d,#[],by simp,by simp⟩
  let some feature ← kernFeature d lang features | return ⟨d,#[],by simp,by simp⟩
  let ls ← lookupsFor d feature lookups
  if h : (ls.toList.map (fun l => l.offsets.count)).sum ≤ d.size then
    if few : (ls.toList.map (fun l => l.offsets.count)).sum ≤ maxPairTables then return ⟨d,ls,h,few⟩
    throw (.unsupported "font with more than 1024 pair positioning subtables")
  throw (err lookups "too many aliased subtable references")

private def lookupPair {n : Nat} (g : Gpos n) (l : PairLookup g.bytes.size)
    (left right : Nat) : Result PairAdjustment := do
  for i in [:l.offsets.count] do
    let sub ← rel g.bytes l.base (l.offsets.start + i*2) 8
    let mut pos := sub
    if l.extension then
      if (← word g.bytes sub) != 1 then throw (err sub "invalid extension format")
      if (← word g.bytes (sub+2)) != 2 then continue
      pos ← target g.bytes.size sub (← longWord g.bytes (sub+4)) 8
    if let some adjustment ← pairAt g.bytes pos n left right then return adjustment
  return {}

/-- Add the first matching pair adjustment from each selected lookup. -/
def pair {n : Nat} (g : Gpos n) (left right : Nat) : Result PairAdjustment := do
  if left ≥ n || right ≥ n then throw (.invalidArgument "GPOS glyph index")
  let mut result : PairAdjustment := {}
  for l in g.lookups do
    result := result + (← lookupPair g l left right)
  return result

end Gpos

/-- A face uses GPOS kerning when available, otherwise the legacy table or zero. -/
inductive Kerning (numGlyphs : Nat) where
  | gpos (table : Gpos numGlyphs)
  | legacy (table : Kern numGlyphs)
  | absent

/-- Cache selected kerning lookups when loading a face. -/
def Tables.kerning (t : Tables) (script : String := "latn") : Result (Kerning t.numGlyphs) := do
  if let some b := t.directory.table "GPOS" then
    let g ← Gpos.parse b t.numGlyphs script
    if !g.lookups.isEmpty then return .gpos g
  if let some b := t.directory.table "kern" then
    return .legacy (← Kern.parse b t.numGlyphs)
  return .absent

namespace Kerning

/-- Design-unit pair positioning for already adjacent glyphs. -/
def pair {n : Nat} (k : Kerning n) (left right : Nat) : Result PairAdjustment :=
  if left < n ∧ right < n then
    match k with
    | .gpos g => g.pair left right
    | .legacy l => do return { first := {xAdvance := ← l.lookup left right} }
    | .absent => .ok {}
  else .error (.invalidArgument "kerning glyph index")

/-- Horizontal adjustment of the first glyph's advance for simple left-to-right shaping. -/
def kern {n : Nat} (k : Kerning n) (left right : Nat) : Result Int := do
  return (← k.pair left right).first.xAdvance

/-- Even a face without kerning rejects glyph ids outside the maximum profile. -/
theorem pair_bounds {n : Nat} {k : Kerning n} {left right : Nat} {x : PairAdjustment}
    (h : k.pair left right = .ok x) : left < n ∧ right < n := by
  unfold pair at h
  split at h
  · assumption
  · cases h

end Kerning
end LeanGtk.Sfnt

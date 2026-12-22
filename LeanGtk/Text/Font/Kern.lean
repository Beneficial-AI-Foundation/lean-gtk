import LeanGtk.Text.Font.Tables

/-!
# Horizontal legacy kerning (Plan.md §4.4 T-5)

OpenType [kern](https://learn.microsoft.com/en-us/typography/opentype/spec/kern)
version zero, format zero. Horizontal subtables can add or override earlier adjustments.
Skip minimum-distance, cross-stream, vertical and unsupported format subtables.
-/

namespace LeanGtk.Sfnt

/-- A table-relative range of fixed-size records. Offsets are unbounded natural numbers. -/
structure RecordSpan (size : Nat) where
  start : Nat
  count : Nat
  stride : Nat
  fits : start + count * stride ≤ size

namespace RecordSpan

/-- Construct a checked span before walking any declared array. -/
def check (table : String) (size start count stride : Nat) : Result (RecordSpan size) :=
  if h : start + count * stride ≤ size then .ok ⟨start, count, stride, h⟩
  else .error (.malformed table start "array beyond table end")

/-- A valid record index gives a complete record within its parent. -/
theorem bounds {n : Nat} (s : RecordSpan n) (i : Nat) (hi : i < s.count) :
    s.start + i*s.stride + s.stride ≤ n := by
  have h := Nat.mul_le_mul_right s.stride hi
  rw [Nat.succ_mul] at h
  have := s.fits
  omega

private def search (read : Nat → Result Nat) (key lo hi : Nat) : Result Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match read mid with
    | .error e => .error e
    | .ok v =>
      if v < key then search read key (mid + 1) hi else search read key lo mid
  else .ok lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Find the first record whose selected key is at least the requested value. The
result, if any, is an index into the span. -/
def lowerBound {n : Nat} (s : RecordSpan n) (read : Nat → Result Nat) (key : Nat) :
    Result (Option (Fin s.count)) := do
  let i ← search (fun j => read (s.start + j*s.stride)) key 0 s.count
  if h : i < s.count then return some ⟨i,h⟩
  return none

end RecordSpan

/-- One checked legacy horizontal pair table. -/
structure KernSub (size : Nat) where
  records : RecordSpan size
  stride : records.stride = 6
  override : Bool

/-- All supported subtables share the original legacy kern buffer. -/
structure Kern (numGlyphs : Nat) where
  bytes : ByteArray
  subs : Array (KernSub bytes.size)

namespace Kern

private def field (b : ByteArray) (i : Nat) : Result Nat :=
  match u16At b i with
  | none => .error (.malformed "kern" i "missing field")
  | some x => .ok x

/-- Check declared lengths, sorted glyph pairs and both glyph ids before use. -/
def parse (b : ByteArray) (numGlyphs : Nat) : Result (Kern numGlyphs) := do
  let version ← field b 0
  if version != 0 then throw (.unsupported "kern version")
  let n ← field b 2
  let mut subs : Array (KernSub b.size) := #[]
  let mut base := 4
  for _ in [:n] do
    let v ← field b base
    let len ← field b (base+2)
    let flags ← field b (base+4)
    if len < 6 || base + len > b.size then
      throw (.malformed "kern" base "invalid subtable length")
    if v == 0 && flags / 256 == 0 && flags % 8 == 1 then
      if len < 14 then throw (.malformed "kern" base "missing format 0 header")
      let count ← field b (base+6)
      if 14 + 6*count > len then throw (.malformed "kern" base "truncated pairs")
      if h : base+14 + count*6 ≤ b.size then
        let mut next := 0
        for i in [:count] do
          let atPair := base+14 + i*6
          let left ← field b atPair
          let right ← field b (atPair+2)
          let key := 65536 * left + right
          if left ≥ numGlyphs || right ≥ numGlyphs || key < next then
            throw (.malformed "kern" atPair "invalid or unsorted glyph pair")
          next := key+1
        subs := subs.push ⟨⟨base+14,count,6,h⟩, rfl, flags &&& 8 != 0⟩
      else throw (.malformed "kern" base "truncated pair array")
    base := base + len
  return ⟨b,subs⟩

/-- Resolve one pair in design units. No matching record means zero adjustment. -/
def lookup {n : Nat} (k : Kern n) (left right : Nat) : Result Int := do
  if left ≥ n || right ≥ n then throw (.invalidArgument "kern glyph index")
  let mut total := 0
  let key := left * 65536 + right
  let read := fun pos => need (u32At k.bytes pos) "truncated kern pair" pos
  for sub in k.subs do
    let s := sub.records
    if let some i ← s.lowerBound read key then
      let pos := s.start + i.val*s.stride
      if (← read pos) == key then
        let value := toI16 (← field k.bytes (pos+4))
        total := if sub.override then value else total + value
  return total

/-- A successful legacy query has two glyph ids below maxp.numGlyphs. -/
theorem lookup_bounds {n : Nat} {k : Kern n} {left right : Nat} {x : Int}
    (h : k.lookup left right = .ok x) : left < n ∧ right < n := by
  by_cases hb : left ≥ n ∨ right ≥ n
  · have ht : (decide (left ≥ n) || decide (right ≥ n)) = true := by simpa using hb
    simp only [lookup, ht, ↓reduceIte] at h
    cases h
  · omega

end Kern
end LeanGtk.Sfnt

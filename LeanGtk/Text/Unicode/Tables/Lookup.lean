/-!
# Unicode property lookup (Plan.md §3.1, §4.4 T-2, T-4, T-8)

A table records only changes of value, starting at U+0000. Each entry is eight ASCII
hex digits, six for the start code point and two for a label index. Keeping the encoded
ranges in a literal avoids thousands of Lean declarations per property. Binary search
takes logarithmic time with constant stack space.
-/

namespace LeanGtk.Unicode

/-- Generated range starts and their corresponding UCD property labels. -/
structure RangeTable where
  ranges : ByteArray
  labels : Array String
  fallback : String

namespace RangeTable

private def digit (b : ByteArray) (i : Nat) : Nat :=
  let c := (b[i]?.getD 48).toNat
  if c ≤ 57 then c - 48 else c - 87

private def octet (b : ByteArray) (i : Nat) : Nat :=
  16 * digit b i + digit b (i + 1)

private def start (b : ByteArray) (i : Nat) : Nat :=
  let pos := 8*i
  65536 * octet b pos + 256 * octet b (pos+2) + octet b (pos+4)

-- First entry strictly above the query, or the table size.
private def upperBound (b : ByteArray) (cp lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if start b mid ≤ cp then upperBound b cp (mid+1) hi
    else upperBound b cp lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Look up a code point. Numbers beyond U+10FFFF return the property's fallback label.
Out-of-bounds reads are total even for an empty table. -/
def lookup (t : RangeTable) (cp : Nat) : String :=
  if cp > 0x10FFFF then t.fallback
  else
    let limit := upperBound t.ranges cp 0 (t.ranges.size / 8)
    if limit == 0 then t.fallback
    else t.labels[octet t.ranges (8 * (limit-1) + 6)]?.getD t.fallback

end RangeTable
end LeanGtk.Unicode

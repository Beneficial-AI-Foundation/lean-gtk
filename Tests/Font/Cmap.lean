import LeanGtk.Text.Font.Cmap
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Suite

/-! # Character-map lookup and rejection cases (Plan.md §4.4 T-5, §9) -/

namespace Tests.Font.Cmap

open LeanGtk LeanGtk.Bytes LeanGtk.Sfnt

private def directory (p e : UInt16) (off : UInt32 := 12) : Writer :=
  (Writer.empty 64).u16be 0 |>.u16be 1 |>.u16be p |>.u16be e |>.u32be off

-- U+0041 uses a negative delta. U+0042 and U+0043 share an indirect range,
-- including a missing glyph, which must stay missing after delta application.
private def f4 (ro : UInt16 := 4) (length : UInt16 := 44) : ByteArray :=
  ((directory 3 1).u16be 4 |>.u16be length |>.u16be 0 |>.u16be 6
    |>.u16be 4 |>.u16be 1 |>.u16be 2
    |>.u16be 65 |>.u16be 67 |>.u16be 65535 |>.u16be 0
    |>.u16be 65 |>.u16be 66 |>.u16be 65535
    |>.i16be (-64) |>.u16be 1 |>.u16be 1
    |>.u16be 0 |>.u16be ro |>.u16be 0
    |>.u16be 2 |>.u16be 0).bytes

private def f6 (first : UInt16 := 90) : ByteArray :=
  ((directory 0 3).u16be 6 |>.u16be 16 |>.u16be 0 |>.u16be first |>.u16be 3
    |>.u16be 2 |>.u16be 0 |>.u16be 4).bytes

private def f12 (groups : UInt32 := 2) (last : UInt32 := 0x1F600) : ByteArray :=
  ((directory 3 10).u16be 12 |>.u16be 0 |>.u32be 40 |>.u32be 0 |>.u32be groups
    |>.u32be 65 |>.u32be 66 |>.u32be 1
    |>.u32be last |>.u32be last |>.u32be 3).bytes

private def lookups (b : ByteArray) (codes : List Nat) : List (Option Nat) :=
  match parseCmap b 4 with
  | .error _ => []
  | .ok m => codes.map m.glyphOfUnicode

private def rejects (b : ByteArray) : Bool := !(parseCmap b 4).isOk

-- `n` groups of three code points each, with a gap of two between them. All start at glyph 1.
private def gaps (n : Nat) : ByteArray :=
  ((List.range n).foldl (fun (w : Writer) i =>
      w.u32be (5 * i + 1).toUInt32 |>.u32be (5 * i + 3).toUInt32 |>.u32be 1)
    ((directory 3 10).u16be 12 |>.u16be 0 |>.u32be (16 + 12 * n).toUInt32 |>.u32be 0 |>.u32be n.toUInt32)).bytes

/-- Whether a search through `n` groups finds each code point in them and none in the gaps or behind the last. -/
def everyCode (n : Nat) : Bool :=
  lookups (gaps n) (List.range (5 * n + 9)) ==
    (List.range (5 * n + 9)).map fun c => if c < 5 * n && 0 < c % 5 && c % 5 < 4 then some (c % 5) else none

/-- Cover each format, truncation, glyph limits, indirect offsets and group ordering. -/
def suite : Suite where
  name := "font.cmap"
  run := do
    let mut n := 0
    n := n + (← expect "format 4 direct delta, indirect delta, missing and sentinel"
      (lookups (f4 4) [64,65,66,67,65535,65536] == [none,some 1,some 3,none,none,none]))
    n := n + (← expect "format 6 trimmed range, missing and out-of-font glyphs"
      (lookups (f6 90) [89,90,91,92,93] == [none,some 2,none,none,none]))
    n := n + (← expect "format 12 supplementary-plane glyph and gap"
      (lookups (f12 2) [65,66,67,0x1F600] == [some 1,some 2,none,some 3]))
    n := n + (← expect "every code point of 0 to 40 and 300 groups" ((300 :: List.range 41).all everyCode))
    n := n + (← expect "all strict prefixes rejected"
      ([f4 4, f6 90, f12 2].all fun b => (List.range b.size).all fun i =>
        rejects (b.extract 0 i)))
    n := n + (← expect "unaligned, backward, overflowing and cross-subtable glyph runs"
      ([f4 3, f4 2, f4 65534, f4 4 42].all rejects))
    n := n + (← expect "invalid range, huge count, overlapping groups and invalid Unicode"
      ([f6 65535, f12 0xFFFFFFFF, f12 2 66, f12 2 0x110000].all rejects))
    n := n + (← expect "bad record offset and excess records"
      (rejects ((directory 3 1 4).bytes ++ f4 4) &&
       rejects ((directory 3 1 0xFFFFFFFF).bytes ++ f4 4) &&
       rejects ⟨#[0,0,0,65]⟩))
    return n

end Tests.Font.Cmap

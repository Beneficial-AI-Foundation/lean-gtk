import LeanGtk.Text.Unicode.Tables.Properties
import Tests.Kit.Suite

/-! # Unicode 17.0.0 range boundaries and defaults (Plan.md §4.4, §9) -/

namespace Tests.Unicode.Tables

open LeanGtk.Unicode

private def run : IO Nat := do
  let mut n := 0
  n := n + (← expect "category transitions and limits" <|
    generalCategory 0 == "Cc" && generalCategory 0x41 == "Lu" &&
    generalCategory 0x5A == "Lu" && generalCategory 0x5B == "Ps" &&
    generalCategory 0xD800 == "Cs" && generalCategory 0x10FFFD == "Co" &&
    generalCategory 0x10FFFF == "Cn" && generalCategory 0x110000 == "Cn")
  n := n + (← expect "grapheme labels" <|
    graphemeBreak 13 == "CR" && graphemeBreak 10 == "LF" &&
    graphemeBreak 0x300 == "Extend" && graphemeBreak 0x200D == "ZWJ" &&
    graphemeBreak 0x1F1E6 == "Regional_Indicator" && graphemeBreak 0x1F200 == "Other" &&
    graphemeBreak 0xAC00 == "LV" && graphemeBreak 0xAC01 == "LVT")
  n := n + (← expect "Indic conjunct and pictographic properties" <|
    indicConjunctBreak 0x915 == "Consonant" && indicConjunctBreak 0x94D == "Linker" &&
    indicConjunctBreak 0x200D == "Extend" && indicConjunctBreak 65 == "None" &&
    extendedPictographic 0x1F469 && !extendedPictographic 0x1F1E6)
  n := n + (← expect "line breaks" <|
    lineBreak 32 == "SP" && lineBreak 0x4E00 == "ID" && lineBreak 0x2028 == "BK")
  n := n + (← expect "bidi defaults and explicit overrides" <|
    bidiClass 0x590 == "R" && bidiClass 0x591 == "NSM" && bidiClass 0x600 == "AN" &&
    bidiClass 0x627 == "AL" && bidiClass 0x20CF == "ET" && bidiClass 0x10FFFF == "BN")
  n := n + (← expect "scripts including Tai Yo" <|
    script 65 == "Latin" && script 0x3B1 == "Greek" && script 0x1E6C0 == "Tai_Yo" &&
    script 0x110000 == "Unknown")
  n := n + (← expect "East Asian widths" <|
    eastAsianWidth 0x4E00 == "W" && eastAsianWidth 65 == "Na" &&
    eastAsianWidth 0xFF01 == "F" && eastAsianWidth 0xFF66 == "H")
  return n

/-- Smoke checks on all eight pinned property tables. -/
def suite : Suite := ⟨"Unicode.Tables", run⟩

end Tests.Unicode.Tables

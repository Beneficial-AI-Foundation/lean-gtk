import LeanGtk.Text.Fast.Grapheme
import Tests.Kit.Suite

/-! # Cached segmentation and Unicode property checks (Plan.md §4.4 T-2, T-4, T-8, §8.4) -/

namespace Tests.Text.FastGrapheme
open LeanGtk

private def agrees (s : String) : Bool :=
  Grapheme.clustersFast s == Grapheme.clusters s

private def asciiPairs : Bool := Id.run do
  for i in [:128] do
    let a := Char.ofNat i
    let singleton := if i == 13 then none else some (String.singleton a)
    if Grapheme.Fast.singleton? a != singleton then return false
    for j in [:128] do
      let b := Char.ofNat j
      let text := (String.singleton a).push b
      let expected := if i == 13 && j == 10 then #[text]
        else #[String.singleton a,String.singleton b]
      if Grapheme.clustersFast text != expected || !agrees text then return false
  return true

private def properties (cp : Nat) : Bool :=
  Unicode.lineBreakFast cp == Unicode.lineBreak cp &&
  Unicode.generalCategoryFast cp == Unicode.generalCategory cp &&
  Unicode.eastAsianWidthFast cp == Unicode.eastAsianWidth cp &&
  Unicode.extendedPictographicFast cp == Unicode.extendedPictographic cp &&
  Unicode.bidiClassFast cp == Unicode.bidiClass cp

private def editor : Bool :=
  let text := String.intercalate "\n" (List.replicate 10000 "a") ++ "xy"
  let gs := Grapheme.clustersFast text
  gs.size == 20001 && gs[19997]? == some "\n" && gs[20000]? == some "y" &&
    gs == Grapheme.clusters text

/-- Check every ASCII pair, long line-oriented text, mixed clusters and lookup bounds. -/
def suite : Suite where
  name := "text.fastGrapheme"
  run := do
    let a ← expect "ASCII singleton cache and every two-scalar boundary" asciiPairs
    let b ← expect "ten thousand lines and trailing edits" editor
    let c ← expect "context before and after a miss"
      (["","\r","a\r\nb","a\r\r\nz","ab́c","a👩🏽‍💻b","🇦🇧🇨🇩🇪","aक्षb","ب\nx"].all agrees)
    let d ← expect "cached properties, multibyte scalars and out-of-range defaults"
      ((List.range 129 ++ [0x301,0x5d0,0xd800,0x1f642,0x10ffff,0x110000]).all properties)
    return a+b+c+d

end Tests.Text.FastGrapheme

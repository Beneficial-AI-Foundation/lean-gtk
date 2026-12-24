import LeanGtk.Text.Fast.Grapheme
import Tests.Kit.Suite

/-! # Repeated and out-of-order Unicode property demands (Plan.md §4.4, §8.4 P-1, P-3) -/

namespace Tests.Text.PropertyStartup
open LeanGtk

private def reference (cp : Nat) :=
  (Unicode.lineBreak cp, Unicode.generalCategory cp, Unicode.bidiClass cp,
    Unicode.extendedPictographic cp, Unicode.eastAsianWidth cp)

section
attribute [local csimp] Unicode.lineBreak_eq_fast Unicode.generalCategory_eq_fast
  Unicode.bidiClass_eq_fast Unicode.extendedPictographic_eq_fast Unicode.eastAsianWidth_eq_fast

private def selected (cp : Nat) :=
  (Unicode.lineBreak cp, Unicode.generalCategory cp, Unicode.bidiClass cp,
    Unicode.extendedPictographic cp, Unicode.eastAsianWidth cp)

end

private def reads : Bool := Id.run do
  let queries := [0x10ffff,97,10,97,10,0,127,128,0x110000] ++
    (List.range 128).reverse ++ List.range 128
  for cp in queries do
    if selected cp != reference cp then return false
  return true

private def mixed : Bool :=
  let input := ["é","a\na\n","a\r\nb","a\na\n","👩🏽‍💻","a\r","a\n"]
  input.all fun s => Grapheme.clustersFast s == Grapheme.clusters s

/-- Check the compiled selectors and interleave cached segmentation with fallback. -/
def suite : Suite where
  name := "text.propertyStartup"
  run := do
    let a ← expect "deferred Unicode selectors and repeated scalar reads" reads
    let b ← expect "singleton reuse around multibyte and CR fallback" mixed
    return a+b

end Tests.Text.PropertyStartup

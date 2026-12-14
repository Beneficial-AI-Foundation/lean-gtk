import LeanGtk.Text.Caret
import Tests.Kit.Suite

/-! # LTR caret geometry and ties (Plan.md §4.4 T-6) -/

namespace Tests.Text.Caret

open LeanGtk

private abbrev Fonts := Fallback Limits.default

private def inverse (f : Fonts) (s : String) : Bool := Id.run do
  let .ok r := shape f 20 s | return false
  let p := Paragraph.layout r { width := some 24, alignment := .center }
  for a in [Affinity.upstream, .downstream] do
    for i in [:r.clusters.length + 1] do
      let some c := p.caretAt i a | return false
      if c.affinity != a || p.indexOfCaret c != some i then return false
    if (p.caretAt (r.clusters.length + 1) a).isSome then return false
  return true

private def wraps (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "a b" | return false
  let p := Paragraph.layout r { width := some 24 }
  let some a := p.caretAt 2 .upstream | return false
  let some b := p.caretAt 2 .downstream | return false
  return a.point == ⟨24, p.metrics.baseline⟩ &&
    b.point == ⟨0, p.metrics.baseline + p.metrics.height⟩ &&
    p.nearestCaret a.point == some a && p.nearestCaret b.point == some b

private def ties (f : Fonts) : Bool := Id.run do
  let .ok r := shape f 20 "a\u200bb" | return false
  let p := Paragraph.layout r
  let some a := p.caretAt 1 | return false
  let some b := p.caretAt 2 | return false
  return a.point == b.point && a.occurrence == 0 && b.occurrence == 1 &&
    p.nearestCaret a.point == some b && p.nearestCaret b.point .upstream == p.caretAt 1 .upstream &&
    (p.indexOfCaret { b with occurrence := 2 }).isNone &&
    (p.indexOfCaret { b with point := ⟨1,1⟩ }).isNone

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok mono := Face.parse .default bytes | return ← expect "parse monospace" false
  let f : Fonts := { primary := mono }
  let mut n := 0
  for s in ["", "e\u0301 a b", "a\r\n\n", "a\u200bb", "long word"] do
    n := n + (← expect s!"caret inversion {repr s}" (inverse f s))
  n := n + (← expect "wrap affinity and hit testing" (wraps f))
  n := n + (← expect "coincident boundaries and invalid occurrence" (ties f))
  return n

/-- Exact inversion and pointer hit testing. -/
def suite : Suite := ⟨"text.caret", run⟩

end Tests.Text.Caret

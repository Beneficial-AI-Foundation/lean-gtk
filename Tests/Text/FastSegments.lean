import LeanGtk.Text.Fast.Segments
import Tests.Kit.Suite

/-! # Fused contextual segmentation (Plan.md §4.4 T-4, §8.4 S5) -/

namespace Tests.Text.FastSegments
open LeanGtk.LineBreak

-- Repeated text with distinct payloads must retain occurrence identity.
private def same (parts : List String) : Bool :=
  let xs := parts.zipIdx
  let actual := segmentsFast Prod.fst xs
  actual == segmentsBy Prod.fst xs && actual.flatten == xs

private def contextual : Bool :=
  ["", "a  b  ", "a\r\n\nb\rc\u0085d\u2028e\u2029", "a‑b\u00a0c",
   "a\u0301漢字。", "🇨🇦🇫🇷🇯🇵", "👩‍💻 x 👨‍👩‍👧", "($123,456.78) 9.0%", "א-ב 123"].all fun s =>
    let xs := measureText String.length s
    segmentsFast Cluster.text xs == segments xs

private def editor : Bool :=
  let parts := (List.replicate 9999 ["a","\n"]).flatten ++ ["a","x"]
  let actual := segmentsFast id parts
  actual.length == 10000 && actual.getLast? == some ["a","x"] &&
    actual == segmentsBy id parts

/-- Exercise full-context rules, repeated scalar offsets and a deep S5 edit. -/
def suite : Suite where
  name := "text.fastSegments"
  run := do
    let a ← expect "full paragraph decisions at measured graphemes" contextual
    let b ← expect "multiple scalars and empty projections retain indexed payloads"
      ([[],[""],["","",""],["x","","y",""],["a b"," ","x","\r\n","中日"],
        ["🇨","🇦","🇫","🇷","🇯","🇵"]].all same)
    let c ← expect "10,000 lines with an appended character" editor
    return a+b+c

end Tests.Text.FastSegments

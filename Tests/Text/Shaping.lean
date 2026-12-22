import LeanGtk.Text.Shape
import Tests.Kit.Suite

/-! # Simple shaping with bundled faces (Plan.md §4.4 T-6) -/

namespace Tests.Text.Shaping

open LeanGtk

private def pairs (fonts : Fallback Limits.default) : Bool := Id.run do
  let .ok r := shape fonts 32 "AV" | return false
  let [a,v] := r.glyphs | return false
  let .ok k := fonts.primary.kern a.gid v.gid | return false
  -- At 32 px, one Inter design unit is exactly one Len unit.
  return k < 0 && a.kern == k && a.advance == (1413 + k).toNat && v.kern == 0 &&
    r.clusters.map ShapedCluster.advance == [a.advance, v.advance]

private def controls (fonts : Fallback Limits.default) : Bool := Id.run do
  let .ok r := shape fonts 32 "e\u0301\r\n\t " | return false
  let [_,_,cr,lf,tab,sp] := r.glyphs | return false
  return r.clusters.map ShapedCluster.text == ["e\u0301","\r\n","\t"," "] &&
    !cr.visible && !lf.visible && !tab.visible && cr.advance + lf.advance == 0 &&
    tab.advance == 4 * sp.advance && sp.advance > 0

private def fallback (mono inter : Face Limits.default) : Bool := Id.run do
  let fonts : Fallback Limits.default := ⟨mono, #[inter]⟩
  -- Pick a scalar from the coverage difference independently of chain lookup.
  let some cp := (List.range 0x3000).find? (fun cp =>
    (mono.glyphOfUnicode cp).isNone && (inter.glyphOfUnicode cp).isSome &&
    Unicode.generalCategory cp == "Ll") | return false
  let .ok r := shape fonts 16 (String.ofList ['A', Char.ofNat cp, Char.ofNat 0x10ffff])
    | return false
  let [a,b,c] := r.glyphs | return false
  return a.faceIndex == 0 && a.kern == 0 && a.advance == 614 &&
    b.faceIndex == 1 && !b.missing && some b.gid == inter.glyphOfUnicode cp &&
    c.faceIndex == 0 && c.gid == 0 && c.missing

private def checked (fonts : Fallback Limits.default) : Bool := Id.run do
  let .ok r := shape fonts 18 "" | return false
  return r.clusters.isEmpty && !(shape fonts 0 "A").isOk

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
  let monoBytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok inter := Face.parse .default bytes | return ← expect "parse Inter" false
  let .ok mono := Face.parse .default monoBytes | return ← expect "parse JetBrains Mono" false
  let fonts : Fallback Limits.default := ⟨inter, #[mono]⟩
  let mut n := 0
  n := n + (← expect "cross-cluster AV kerning and scaling" (pairs fonts))
  n := n + (← expect "combining mark, CRLF and fixed tabs" (controls fonts))
  n := n + (← expect "ordered fallback, no inter-face kerning, .notdef" (fallback mono inter))
  n := n + (← expect "empty input and invalid size" (checked fonts))
  let .ok small := Face.parse { Limits.default with paragraphBytes := 1 } bytes
    | return n + (← expect "parse under small paragraph limit" false)
  let .error (.limitExceeded .paragraphBytes 2 1) := shape { primary := small } 16 "é"
    | return n + (← expect "UTF-8 byte limit" false)
  return n

/-- Text shaping and fallback probes against the pinned fonts. -/
def suite : Suite := ⟨"text.shaping", run⟩

end Tests.Text.Shaping

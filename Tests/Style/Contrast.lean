import LeanGtk.Style.Contrast
import Tests.Kit.Suite

/-! # Transfer breakpoints and contrast thresholds (Plan.md §4.9 X-5) -/

namespace Tests.Style.Contrast

open LeanGtk

private def gray (v : UInt8) : Rgba := .ofRgb v v v

private def channels : Bool :=
  WCAG.table.size == 256 && (List.range 256).all (fun n => WCAG.certified n.toUInt8) &&
    WCAG.linear 10 && !WCAG.linear 11 && WCAG.lo 10 == 3035 &&
    WCAG.lo 11 == 3346 && WCAG.lo 128 == 215860 &&
    WCAG.luminance (gray 0) == (0,0) && WCAG.luminance (gray 255) == (1,1)

private def thresholds : Bool :=
  let white := gray 255
  WCAG.passes (gray 118) white .text && WCAG.passes white (gray 118) .text &&
    !WCAG.passes (gray 119) white .text && WCAG.passes (gray 119) white .largeText &&
    WCAG.passes white (gray 148) .boundary && !WCAG.passes white (gray 149) .boundary &&
    !WCAG.passes white white .boundary && !WCAG.passes .transparent white .text

/-- Include an executable audit of the entire declared inventory. -/
def suite : Suite where
  name := "style.contrast"
  run := do
    let a ← expect "sRGB intervals, endpoints and transfer breakpoint" channels
    let b ← expect "text, large text and boundary cutoffs in both polarities" thresholds
    let c ← expect "all declared pairs in all palettes"
      (LeanGtk.Theme.all.all fun t => LeanGtk.Theme.declaredPairs.all (WCAG.audit t))
    return a+b+c

end Tests.Style.Contrast

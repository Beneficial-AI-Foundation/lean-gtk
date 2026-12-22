import LeanGtk.Graphics.RenderCounted
import Tests.Kit.Suite

/-! # Renderer instrumentation checks (Plan.md §4.1 S-6) -/

namespace Tests.Graphics.RenderWork

open LeanGtk

private def agrees (d : DisplayList) (clip : IRegion) (s : Surface) : Bool :=
  let (out, steps) := renderCounted d clip s
  let ref := render d clip s
  out.w == ref.w && out.h == ref.h && out.bytes == ref.bytes &&
    steps ≤ LeanGtk.RenderWork.bound d clip s

/-- Check exact counts for holes, short-circuiting and active edges, then compare the
instrumented and uninstrumented renderer on a nested scene. -/
def suite : Suite where
  name := "graphics.renderWork"
  run := do
    let mut fails := 0
    let bg := Rgba.ofRgb 70 80 90
    let s := Image.ofFn 3 2 (fun _ _ => bg)
    let one := GRegion.ofRect (⟨0,0,1,1⟩ : IRect)
    let ink := Paint.solid (Rgba.ofRgb 255 0 0)
    let square : DisplayList := .fill (Path.rect 0 0 1 1) .nonzero ink
    let holes : IRegion := ⟨[⟨-4,0,1,1⟩, ⟨2,0,9,1⟩]⟩
    fails := fails + (← expect "empty clip has zero cost"
      ((renderCounted square .empty s).2 == 0))
    -- Two hull rectangles, one row, three visits, 1+2+2 rectangle tests and two nodes.
    fails := fails + (← expect "hull visits include holes and membership stops at the first hit"
      ((renderCounted (.container []) holes s).2 == 13))
    -- Hull, row, pixel, membership, node and (4 samples × 2 active edges + byte + row).
    fails := fails + (← expect "pixel window charges the active edge work"
      ((renderCounted square one s).2 == 15 && agrees square one s))
    let blocked : DisplayList := .clip (.rect ⟨2,2,3,3⟩) square
    fails := fails + (← expect "empty coverage skips the child"
      ((renderCounted blocked one s).2 == 6 && agrees blocked one s))
    let glyphs : DisplayList := .glyphRun #[⟨Path.rect 0 0 1 1, .translate 1 0⟩] ink
    let nested : DisplayList := .opacityGroup 130 (.container [square, glyphs,
      .transform (.scale 2 1) (.border ⟨0,0,2,2⟩ 0 1 ink), .image s .bilinear,
      .stroke (Path.line ⟨0,0⟩ ⟨2,2⟩) {} ink, .shadow (.ofRect ⟨0,0,1,1⟩) ⟨1,0,1,bg⟩])
    fails := fails + (← expect "nested scene agrees and stays within the bound"
      (agrees nested (.ofRect s.bounds) s && agrees nested holes s))
    return fails

end Tests.Graphics.RenderWork

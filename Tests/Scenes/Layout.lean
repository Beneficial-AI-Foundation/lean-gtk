import Tests.Scenes.Scene
import LeanGtk.Graphics.Render
import LeanGtk.Driver.Assets
import LeanGtk.Layout.DebugPaint
import LeanGtk.Layout.Mirror
import LeanGtk.Layout.Scroll
import LeanGtk.Layout.Snap
import LeanGtk.Layout.TextLeaf

/-!
# Measured layout gallery (Plan.md §4.5, §5.4, §9)

The four-pixel surround exposes overflow beyond the nominal 44 × 28 device-pixel
allocation. Some examples deliberately use a smaller constraint to show pressure.
Preorder numbers follow the tree, so mirrored siblings retain their identities.
-/

namespace Tests.Scenes.Layout

open LeanGtk

private def panel (name summary : String) (build : Unit → Result Box)
    (scale : Scale := .one) : Scene where
  name := "layout-" ++ name
  summary := summary
  group := .layout
  render := fun _ => do
    let tree ← build ()
    let d ← debugPaint .default tree scale
    let bg ← Image.generate .default 52 36 fun x y =>
      if 4 ≤ x && x < 48 && 4 ≤ y && y < 32 then .ofRgb 255 255 255 else .ofRgb 230 237 245
    return LeanGtk.render (.transform (.translate 4 4) d) (.ofRect bg.bounds) bg

private def tile (w h : Len) (baseline : Option Len := none) : LayoutNode :=
  .leaf { natural := ⟨w,h⟩ } baseline

private def rigid (w h : Len) : LayoutNode :=
  .leaf { minimum := ⟨w,h⟩, natural := ⟨w,h⟩ }

private def sample (name summary : String) (n : LayoutNode)
    (c : Constraints := .tight ⟨44,28⟩) (e : LayoutEnv := {}) : Scene :=
  panel name summary fun _ => .ok (layout n e c)

private def bars := [tile 8 10, tile 14 22, tile 11 15]

private def stacks : List Scene := [
  sample "row" "Centered horizontal stack" (.hstack bars 3),
  sample "row-rtl" "Leading edge and sibling order in RTL" (.hstack bars 3) (e := {rtl := true}),
  sample "row-top" "Top alignment and tight spacing" (.hstack bars 1 .top),
  sample "row-baseline" "Shared baseline for three different ascents"
    (.hstack [tile 11 14 (some 8), tile 12 23 (some 16), tile 13 10 (some 5)] 3 .baseline),
  sample "column" "Trailing alignment down the cross axis"
    (.vstack [tile 12 8, tile 35 9, tile 22 7] 2 .trailing),
  sample "weighted" "One and three shares of extra width"
    (.hstack [(tile 7 21).flex 1, tile 10 14, (tile 7 10).flex 3] 2 .bottom),
  sample "priority" "The middle child claims its preferred size first"
    (.hstack [(tile 16 17).flex 1, (tile 19 22).layoutPriority 3, rigid 10 14] 2),
  sample "spacers" "Two weighted spacers push out the ends"
    (.hstack [tile 8 14, .spacer ⟨4,8⟩, tile 9 22, .spacer ⟨4,9⟩ 2, tile 7 13] 1),
  sample "minimum-overrun" "Rigid minima exceed the available width"
    (.hstack [rigid 14 19, rigid 17 13, rigid 11 21] 2) (.tight ⟨37,28⟩),
  sample "depth" "Overlapping frames from back to front"
    (.zstack [tile 40 14, tile 12 24, tile 21 10])]

private def insetCard := (tile 30 15 (some 9)).insets
  { top := 2, leading := 5, trailing := -2 } (.uniform 1) { trailing := 3, bottom := 6 }

private def frames : List Scene := [
  sample "nested-padding" "Two independently measured padding rings" (((tile 18 9).padding 3).padding 5),
  sample "safe-area" "Asymmetric safe area, border and normalized padding" insetCard,
  sample "safe-area-rtl" "Directional insets under RTL" insetCard (e := {rtl := true}),
  sample "fixed" "Fixed frame with trailing lower alignment"
    ((tile 17 10).frame (some 35) (some 24) (alignment := ⟨.trailing,.bottom⟩)) .unbounded,
  sample "bounded" "Minimum height and fill-width frame around a capped label"
    (((tile 29 11).frame (maxWidth := .finite 20)).frame
      (minHeight := 22) (maxWidth := .infinity)) (.loose ⟨44,28⟩),
  sample "wide-fit" "Letterbox a wide child against the lower edge"
    ((tile 20 8).aspectRatio (5/2) ⟨.center,.bottom⟩),
  sample "portrait" "Pillarbox a narrow child around the center"
    ((tile 11 20).aspectRatio (2/3)),
  sample "offset" "Logical displacement leaves the original allocation intact"
    ((tile 25 17).offset ⟨9,6⟩) .unbounded]

private def badge := (tile 37 23 (some 14)).overlay (tile 12 10) ⟨.trailing,.top⟩
private def columnPair := LayoutNode.hstack [
  .vstack [tile 10 8, tile 14 12] 3 .leading, (tile 14 15).padding 3] 4

private def layers : List Scene := [
  sample "badge" "Trailing badge over the primary baseline" badge .unbounded,
  sample "underlay" "Decoration behind padded content"
    (((tile 23 12).padding 4).background (tile 15 11) ⟨.trailing,.bottom⟩) .unbounded,
  sample "oversized" "Trailing decoration projects outside a smaller primary"
    ((tile 25 18).overlay (tile 36 24) ⟨.leading,.top⟩) .unbounded,
  sample "guide" "Override a baseline, then align a smaller foreground label"
    (((tile 36 22).alignmentGuide (fun b => b.h - 5)).overlay (tile 17 12 (some 7))
      ⟨.center,.baseline⟩) .unbounded,
  sample "compound" "Nested row, leading column and padding" columnPair,
  sample "reflection" "Structural reflection of the compound tree" (mirror columnPair)]

private def matrix (name summary : String) (cols rows : Array GridTrack)
    (cells : Array GridCell) (children : List LayoutNode) (dx dy : Len)
    (rtl : Bool := false) : Scene :=
  panel name summary fun _ => do
    let g ← Grid.checked cols rows cells dx dy
    return layout (← g.node children) {rtl} (.tight ⟨44,28⟩)

private def splitCells : Array GridCell := #[⟨0,0,1,1⟩,⟨1,0,1,1⟩,⟨0,1,1,1⟩,⟨1,1,1,1⟩]
private def boxes := [tile 10 9, tile 18 8, tile 14 12, tile 16 9]

private def grids : List Scene := [
  matrix "grid-fixed" "Fixed rows and columns leave unused room"
    #[.fixed 15,.fixed 20] #[.fixed 9,.fixed 12] splitCells boxes 4 3,
  matrix "grid-auto" "Track sizes follow the larger natural demand"
    #[.auto,.auto] #[.auto,.auto] splitCells boxes 3 4,
  matrix "grid-fraction" "Proportional tracks divide both axes"
    #[.fraction 2,.fraction 1] #[.fraction 1,.fraction 2] splitCells boxes 2 2,
  matrix "grid-rtl" "Reflect a fixed rail and flexible content column"
    #[.fixed 12,.fraction 1] #[.auto,.fraction 1] splitCells boxes 4 2 true,
  matrix "grid-header" "A header spanning both content columns"
    #[.auto,.fraction 1] #[.fixed 9,.fraction 1]
    #[⟨0,0,2,1⟩,⟨0,1,1,1⟩,⟨1,1,1,1⟩] [tile 34 7, tile 15 9, tile 9 10] 3 3,
  matrix "grid-sidebar" "Full-height sidebar beside a two-column footer"
    #[.fixed 11,.fraction 1,.fraction 2] #[.fraction 1,.fixed 9]
    #[⟨0,0,1,2⟩,⟨1,0,1,1⟩,⟨2,0,1,1⟩,⟨1,1,2,1⟩] boxes 2 2,
  matrix "grid-pressure" "Overcommitted fixed tracks shrink within the grant"
    #[.fixed 31,.fixed 25] #[.fixed 21,.fixed 28] splitCells boxes 3 1,
  matrix "grid-hole" "Sparse slots with a spanning right cell"
    #[.fraction 1,.fixed 11,.fraction 1] #[.fraction 1,.fraction 1]
    #[⟨0,0,1,1⟩,⟨1,1,1,1⟩,⟨2,0,1,2⟩] bars 3 4]

-- Scroll supplies static geometry. Only the viewport clips its descendants.
private def viewport (offset : Len) : Box :=
  let child := layout (.vstack [tile 19 13, tile 31 15, tile 24 10, tile 29 16] 2 .leading)
    {} .unbounded
  let axis := Scroll.Axis.vertical child.size ⟨32,28⟩
  let state := axis.atOffset offset
  let bar : Scroll.Bar := ⟨axis,28,8⟩
  let view : Box := { size := ⟨32,28⟩, clip := true, children := #[⟨⟨0,-state.offset⟩,child⟩] }
  let thumb : Box := { size := ⟨8,bar.thumb⟩ }
  { size := ⟨44,28⟩, children := #[⟨⟨0,0⟩,view⟩,⟨⟨36,bar.position state.offset⟩,thumb⟩] }

private def snapped (name summary : String) (s : Scale) (size : Size) : Scene :=
  panel name summary (fun _ => do
    let n := LayoutNode.hstack [(tile 5 9).flex 1, (tile 5 14).flex 1, (tile 5 7).flex 1]
    let b := layout n {} (.tight size)
    let ds := (b.snap s).children.map (·.frame)
    let #[a,m,z] := ds | throw (.invalidArgument "expected three snapped children")
    if a.x0 != 0 || a.x1 != m.x0 || m.x1 != z.x0 || z.x1 != s.edge b.w then
      throw (.invalidArgument "snapped tiles do not partition the row")
    return b) s

private def label (name summary : String) (scale : Rat) (space : Size) : Scene :=
  panel name summary fun _ => do
    let face ← Face.parse .default Driver.FontAsset.jetBrainsMono.bytes
    let t ← TextLeaf.ofString { primary := face } 8 "one two"
    return layout t.node { textScale := scale } (.loose space)

private def details : List Scene := [
  panel "scroll-start" "Negative scroll clamps to the initial position" (fun _ => .ok (viewport (-3))),
  panel "scroll-middle" "Partial rows and the proportional scroll thumb" (fun _ => .ok (viewport 18)),
  panel "scroll-end" "Overlong scroll clamps to the bottom" (fun _ => .ok (viewport 200)),
  snapped "snap-125" "Contiguous fractional grants at five quarters" ⟨5/4, by decide +kernel⟩ ⟨35,22⟩,
  snapped "snap-150" "Shared edges at three halves" ⟨3/2, by decide +kernel⟩ ⟨29,18⟩,
  label "text-natural" "Monospace label at its intrinsic size" 1 ⟨44,28⟩,
  label "text-wrap" "The same label wraps at a narrow proposal" 1 ⟨22,28⟩,
  label "text-scale" "Scaled label clips a vertical shortage" (3/2) ⟨35,24⟩]

/-- Forty debug-painted layouts covering placement, allocation, mirroring and pressure. -/
def scenes : List Scene := stacks ++ frames ++ layers ++ grids ++ details

end Tests.Scenes.Layout

import LeanGtk.View.Theme
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Palette selection, adaptive tokens and inherited type scale (Plan.md §5.5) -/

namespace Tests.Style.Theme

open LeanGtk

private def palettes : Bool :=
  let pairs := LeanGtk.Theme.declaredPairs
  let all := LeanGtk.Theme.all
  all.length == 4 && pairs.length == 47 && pairs.eraseDups.length == pairs.length &&
    all.all fun theme => Id.run do
      let e := (({} : Env).set .layoutDirection .rtl).withTheme theme
      let .ok resolved := e.theme | return false
      let .ok layout := e.toLayout | return false
      let dim := theme.button .prominent true
      let danger := theme.button .destructive
      let link := theme.button .plain
      let success := theme.button .prominent false .positive
      return resolved == theme && layout.rtl &&
        dim.foreground == theme.color .secondary && dim.background == theme.color .control &&
        danger.foreground == theme.color .destructive && link.background == .transparent &&
        success.background == theme.color .positive && success.foreground == theme.color .onAccent &&
        theme.resolve .accent == theme.color .accent && theme.resolve .transparent == .transparent &&
        pairs.all fun pair => theme.color pair.background != theme.color pair.foreground

private def scale : Bool :=
  Typography.size .body == 16 && Typography.size .title (3/2) == 42 &&
    Typography.size .caption (5/4) == 16.25 && Typography.size .monospaced 0 == 16 &&
    Typography.size .headline (-1) == 20 && (Typography.size .body (1/5000)).units == 1

private def layout (fonts : LayoutFonts .default) : Bool := Id.run do
  let v : View Nat := (VStack do
    Text "Title" |>.font .title |>.foreground .secondary |>.background .surface
    Button "Accept" 1 |>.buttonStyle .prominent |>.theme .dark
    Text "Caption" |>.font .caption |>.environment .textScale 1
      |>.foreground .secondary |>.foreground (.ofRgb 4 5 6))
    |>.theme .highContrast |>.environment .textScale (3/2) |>.tint .positive
  let .ok measured := (build v.one).toLayout fonts | return false
  let .ok result := measured.place .unbounded | return false
  let some a := result.root.locate [0] | return false
  let some b := result.root.locate [1] | return false
  let some c := result.root.locate [2] | return false
  let some title := a.paragraph | return false
  let some caption := c.paragraph | return false
  let .ok t := a.env.theme | return false
  let .ok d := b.env.theme | return false
  let .ok painted := result.root.paint | return false
  let some button := painted.locate [1] | return false
  let .roundedRect _ _ (.solid bg) :: _ := button.root.own | return false
  return a.style.foregroundToken == some .secondary && a.source.props.backgroundToken == some .surface &&
    b.style.buttonStyle == .prominent && b.style.tint == .positive &&
    t == .highContrast && d == .dark && bg == d.color .positive &&
    title.run.fontSize == 42 && caption.run.fontSize == 13 &&
    c.style.foregroundToken.isNone && c.style.foreground == some (.ofRgb 4 5 6)

/-- Assert exact palette inventory, control recipes and real paragraph geometry. -/
def suite : Suite where
  name := "style.theme"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "theme font" false
    let a ← expect "palette inventory, contrast slots and tint" palettes
    let b ← expect "fractional type scale and nonpositive fallback" scale
    let c ← expect "typed modifiers, nested appearances, scaling and button paint"
      (layout (.single face))
    return a+b+c

end Tests.Style.Theme

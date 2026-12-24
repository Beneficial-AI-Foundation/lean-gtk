import LeanGtk.Style.Tokens

/-! # Adaptive palettes and control colors (Plan.md §4.9 X-5, §5.5)

The high-contrast theme has one palette per color scheme. Pair declarations
name both sides of every supported contrast relationship. A custom fixed
color or arbitrary cross-palette combination is outside that declaration.
-/

namespace LeanGtk

/-- Three built-in appearances, with both polarities of increased contrast. -/
inductive Theme where
  /-- Dark text on light backgrounds. -/
  | light
  /-- Light text on dark backgrounds. -/
  | dark
  /-- Black text on white, with darker accent colors. -/
  | highContrast
  /-- White text on black, with brighter accent colors. -/
  | highContrastDark
  deriving DecidableEq, Repr, Inhabited

/-- A button's text, interior and outline in device-independent sRGB. -/
structure ButtonColors where
  foreground : Rgba
  background : Rgba
  border : Rgba
  deriving DecidableEq, Repr

namespace Theme

/-- Complete audit and gallery palette inventory. -/
def all : List Theme := [.light,.dark,.highContrast,.highContrastDark]

/-- Appearance flags are independent. Increasing contrast preserves polarity. -/
def select (dark strong : Bool) : Theme :=
  if dark then (if strong then .highContrastDark else .dark)
  else if strong then .highContrast else .light

private def lightColor : ColorToken → Rgba
  | .canvas => .ofRgb 246 248 252
  | .surface | .field | .onAccent => .ofRgb 255 255 255
  | .control => .ofRgb 227 236 250
  | .primary => .ofRgb 23 30 44
  | .secondary | .boundary => .ofRgb 91 101 119
  | .accent | .focusRing => .ofRgb 24 72 165
  | .positive => .ofRgb 9 96 66
  | .destructive => .ofRgb 162 35 54

private def darkColor : ColorToken → Rgba
  | .canvas | .onAccent => .ofRgb 15 20 29
  | .surface => .ofRgb 26 32 44
  | .field => .ofRgb 30 36 48
  | .control => .ofRgb 52 66 87
  | .primary => .ofRgb 245 246 249
  | .secondary | .boundary => .ofRgb 171 179 197
  | .accent | .focusRing => .ofRgb 150 196 255
  | .positive => .ofRgb 117 224 177
  | .destructive => .ofRgb 255 173 182

private def strongLight : ColorToken → Rgba
  | .canvas | .surface | .field | .control | .onAccent => .ofRgb 255 255 255
  | .primary | .secondary | .boundary => .ofRgb 0 0 0
  | .accent | .focusRing => .ofRgb 0 28 126
  | .positive => .ofRgb 0 64 32
  | .destructive => .ofRgb 124 0 16

private def strongDark : ColorToken → Rgba
  | .canvas | .surface | .field | .control | .onAccent => .ofRgb 0 0 0
  | .primary | .secondary | .boundary => .ofRgb 255 255 255
  | .accent | .focusRing => .ofRgb 255 233 80
  | .positive => .ofRgb 125 255 187
  | .destructive => .ofRgb 255 189 187

/-- Look up a semantic token in one palette. -/
def color : Theme → ColorToken → Rgba
  | .light => lightColor
  | .dark => darkColor
  | .highContrast => strongLight
  | .highContrastDark => strongDark

/-- Fixed colors stay fixed through an appearance change. -/
def resolve (theme : Theme) : ColorValue → Rgba
  | .fixed c => c
  | .token t => theme.color t

/-- Tints have both text and inverse-text contrast requirements. -/
def tintSlot : ColorToken → ColorToken
  | .positive => .positive
  | .destructive => .destructive
  | _ => .accent

/-- Disabled buttons use the secondary text pair. A transparent plain button
is intended for one of the four declared neutral backgrounds. -/
def button (theme : Theme) (style : ButtonStyle) (disabled : Bool := false)
    (tint : ColorToken := .accent) : ButtonColors :=
  let c := theme.color
  let fill := c (tintSlot tint)
  if disabled then ⟨c .secondary,c .control,c .boundary⟩ else
    match style with
    | .standard => ⟨c .primary,c .control,c .boundary⟩
    | .prominent => ⟨c .onAccent,fill,fill⟩
    | .plain => ⟨fill,.transparent,.transparent⟩
    | .destructive => ⟨c .destructive,c .control,c .boundary⟩

/-- Every palette supports this same inventory. Normal and large type are
separate declarations. The colored edges include prominent button fills. -/
def declaredPairs : List ColorPair :=
  let backgrounds : List ColorToken := [.canvas,.surface,.control,.field]
  let tints : List ColorToken := [.accent,.positive,.destructive]
  let neutral := backgrounds.flatMap fun bg =>
    [⟨.primary,bg,.text⟩,⟨.secondary,bg,.text⟩,⟨.primary,bg,.largeText⟩,
      ⟨.boundary,bg,.boundary⟩,⟨.focusRing,bg,.boundary⟩] ++
      tints.flatMap fun tint => [⟨tint,bg,.text⟩,⟨tint,bg,.boundary⟩]
  neutral ++ tints.map (fun tint => ⟨.onAccent,tint,.text⟩)

/-- No palette token needs an assumed backdrop for alpha compositing. -/
theorem opaque_color (t : Theme) (c : ColorToken) : (t.color c).a = 255 := by
  cases t <;> cases c <;> rfl

end Theme

/-- The minimum declared foreground contrast as an exact ratio. -/
def ContrastUse.minimum : ContrastUse → Rat
  | .text => 9 / 2
  | .largeText | .boundary => 3

end LeanGtk

import LeanGtk.Dev.Preview
import LeanGtk.Dev.Stateful
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.Graphics.Png.Decode
import Tests.Kit.Suite

/-! # Compile and decode infoview previews (Plan.md §5.9) -/

namespace Tests.Dev.Preview

open LeanGtk

private structure Counter where
  count : Nat
  name : String

private def counterView (c : Counter) : View Nat :=
  VStack (spacing := 4) do
    Text s!"Hello, {c.name}" |>.font .headline
    Button s!"Count {c.count}" 1

private def localView : View (LocalMsg Nat) :=
  stateful% (3 : Nat) fun n set => Button s!"Count {n}" (set (n + 1))

#preview counterView { count := 3, name := "Ada" }
#preview Text "Hello"
#preview localView

private def check (fonts : LayoutFonts .default) : Bool := Id.run do
  let .ok png := LeanGtk.Preview.png fonts (counterView ⟨3,"Ada"⟩) | return false
  let .ok decoded := Png.decode .default png | return false
  let .ok expected := LeanGtk.Preview.surface fonts (counterView ⟨3,"Ada"⟩) | return false
  let .ok localPng := LeanGtk.Preview.png fonts localView | return false
  let .ok direct := LeanGtk.Preview.png fonts (Button "Count 3" 0 : View Nat) | return false
  return decoded.w > 16 && decoded.h > 16 && decoded.bytes == expected.bytes &&
    decoded.bytes.data.any (· != 255) && localPng == direct &&
    LeanGtk.Preview.dataUrl Png.signature == "data:image/png;base64,iVBORw0KGgo=" &&
    LeanGtk.Preview.dataUrl ⟨#[255]⟩ == "data:image/png;base64,/w==" &&
    LeanGtk.Preview.dataUrl ⟨#[0,1,2]⟩ == "data:image/png;base64,AAEC"

/-- Validate inline encoding, opaque PNG pixels and deferred state resolution. -/
def suite : Suite where
  name := "dev.preview"
  run := do
    let fonts ← LeanGtk.Preview.loadFonts
    expect "infoview PNG, base64 and local state" (check fonts)

end Tests.Dev.Preview

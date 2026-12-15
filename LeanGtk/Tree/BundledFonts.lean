import LeanGtk.Tree.ToLayout
import LeanGtk.Text.FontAsset

/-! # Bundled layout fonts (Plan.md §3.4, §4.4, §10) -/
namespace LeanGtk.Driver

/-- Parse just the primary faces, using the host's linked assets. -/
def bundledFonts (bytes : FontAsset → ByteArray) : Result (LayoutFonts .default) := do
  let body ← Face.parse .default (bytes .interRegular)
  let strong ← Face.parse .default (bytes .interSemiBold)
  let mono ← Face.parse .default (bytes .jetBrainsMono)
  return {face := fun
    | .title | .headline => {primary := strong}
    | .monospaced => {primary := mono}
    | _ => {primary := body}}

end LeanGtk.Driver

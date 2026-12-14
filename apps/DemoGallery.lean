import LeanGtk.Driver.App
import Tests.Apps.Gallery

/-! # Interactive widget gallery (Plan.md §5.5, §7 phase 8)

The header switches the appearance, text scale and reading direction.
The initial window matches the light, 100%, left-to-right golden.
-/
open LeanGtk Tests.Apps

/-- Launch Wave studio at the same logical size as the headless gallery. -/
def main : IO UInt32 :=
  App.run (Gallery.program .light 1 .ltr) {
    size := ⟨.ofPx Gallery.width,.ofPx Gallery.height⟩
    background := Theme.light.color .canvas }

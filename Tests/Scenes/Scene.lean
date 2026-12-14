import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.Png.Encode

/-!
# Scenes

A scene is a named, deterministic rendering to a `Surface` (Plan.md §9, golden images; task
1.11). Scene modules (`Tests/Scenes/*.lean`) define values of `Scene`; the registry
`Tests/Scenes.lean` lists them; `lgtk-snap` (`apps/Snap.lean`) renders one by name and the
golden suite (`Tests/GoldenScenes.lean`) compares each image in its group under `Tests/golden/`.

Everything here is pure: the executable and the suite do the IO.
-/

namespace Tests.Scenes

open LeanGtk

/-- Golden directories for the raster, text and layout milestones (Plan.md §7). -/
inductive SceneGroup where
  | scenes
  | text
  | layout

/-- A named scene. `render` is a function of `Unit` so that the registry list does not render
every scene when the program starts. -/
structure Scene where
  /-- The name on the command line of `lgtk-snap` and of the golden file
  (`Tests/golden/<group>/<name>.png`). -/
  name : String
  /-- One line describing the scene (`lgtk-snap --list`). -/
  summary : String
  /-- Renders the scene. -/
  render : Unit → Result Surface
  /-- Keep the original raster scene paths by default. -/
  group : SceneGroup := .scenes

namespace Scene

/-- The scene encoded as PNG (`Png.encode`, fixed Huffman: the format of the goldens). -/
def png (sc : Scene) : Result ByteArray := do
  Png.encode (← sc.render ())

/-- The golden file of the scene, relative to `Tests/golden/`. -/
def goldenPath (sc : Scene) : System.FilePath :=
  let dir : System.FilePath := match sc.group with
    | .scenes => "scenes"
    | .text => "text"
    | .layout => "layout"
  dir / s!"{sc.name}.png"

end Scene

/-- The straight (non-premultiplied) `R, G, B, A` bytes of every pixel, row-major, as
`Rgba.toStraight (s.get x y)`: the raw dump `scripts/png-check.py --compare` reads. Computed
from `Surface.get` and `Rgba.toStraight`, not from the encoder's scanline code. -/
def straightBytes (s : Surface) : ByteArray :=
  Buf.buildRows s.h (4 * s.w) fun y c =>
    Png.chanOf (Rgba.toStraight (s.get (c / 4 : Nat) y)) (c % 4)

end Tests.Scenes

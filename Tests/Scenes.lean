import Tests.Scenes.Scene
import Tests.Scenes.TestCard
import Tests.Scenes.Gallery
import Tests.Scenes.Text
import Tests.Scenes.Layout

/-!
# Scene registry

The scenes that `lgtk-snap` renders and the golden suite compares (Plan.md §9). The scene
type is `Tests.Scenes.Scene` (`Tests/Scenes/Scene.lean`). The orchestrator maintains this
file.
-/

namespace Tests.Scenes

/-- Every registered scene, in listing order. -/
def all : List Scene := [
  TestCard.scene
] ++ Gallery.scenes ++ Text.scenes ++ Layout.scenes

/-- Names of the registered scenes. -/
def names : List String := all.map (·.name)

/-- The registered scene called `name`, if any. -/
def find? (name : String) : Option Scene := all.find? (·.name == name)

end Tests.Scenes

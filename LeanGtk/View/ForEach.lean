import LeanGtk.View.Basic

/-! # Keyed collection blocks (Plan.md §5.3 and V-3) -/

namespace LeanGtk

/-- Emit one keyed child per item, in iteration order. An empty or multi-root
item gets a group so its key still names exactly one child. -/
def ForEach {ρ α κ μ : Type} [ForIn Id ρ α] [Storable κ] (items : ρ)
    (key : α → κ) (content : α → ViewM μ PUnit) : View μ := Id.run do
  let mut children := #[]
  for item in items do
    children := children.push ((content item).one.keyed (key item))
  return .emit {kind := .forEach, children}

end LeanGtk

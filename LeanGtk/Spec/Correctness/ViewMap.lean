import LeanGtk.View.Map

/-! # Message mapping laws (Plan.md §4.7 V-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
V-8. Mapping the identity over a view preserves every emitted node. Mapping
a composition produces exactly the nodes of the two successive mappings.
Equality includes all descendants, properties, state declarations and handlers. -/
def view_map : Prop :=
  (∀ (μ : Type) (v : View μ), (View.map id v).nodes = v.nodes) ∧
  (∀ (μ ν ρ : Type) (f : μ → ν) (g : ν → ρ) (v : View μ),
    (View.map (g ∘ f) v).nodes = (View.map g (View.map f v)).nodes)

end LeanGtk.Spec

import LeanGtk.Graphics.Damage

/-! # Damage and incremental rendering guarantees (Plan.md §4.3 R-4) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Outside the computed damage, old and new display lists produce the same pixel colour for
every possible background (R-4). -/
def damage_sound : Prop :=
  ∀ (a b : DisplayList) (p : Px), ¬ (damage a b).contains p → ∀ c : Rgba, ⟦a⟧ p c = ⟦b⟧ p c

/-- PRIMARY SPEC
Clearing and repainting only the damage on the old frame gives a byte-identical new frame
for every canvas and every uniform background colour (R-4). -/
def frame_equation : Prop :=
  ∀ (a b : DisplayList) (bg : Rgba) (s : Surface),
    repaint b (damage a b) bg (frame a bg s) = frame b bg s

end LeanGtk.Spec

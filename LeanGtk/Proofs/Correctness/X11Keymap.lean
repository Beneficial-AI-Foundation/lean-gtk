import LeanGtk.Spec.Correctness.X11Keymap

/-! # Proofs for the X11 key table (Plan.md §4.10 B-6) -/

namespace LeanGtk.Proofs
open X11

/-- The flag of `create` reaches the table, and without it the two selections agree. -/
theorem x11_keymap_core : Spec.x11_keymap_core := by
  intro first last perKeycode syms perModifier codes m made code state down isRepeat
  exact Keymap.select_eq_core (Keymap.create_usesXkb made) code state down isRepeat

/-- The pair that is read starts at column 4. -/
theorem x11_keymap_level3 : Spec.x11_keymap_level3 := by
  intro m code state down isRepeat on first third present plain
  have pair : m.hasPair code 4 = true := by
    simpa [Keymap.hasPair] using present
  have column : m.xkbColumn code state = 4 := by
    have start : m.thirdPair state = 4 := by
      simp [Keymap.thirdPair, Keymap.thirdColumn, Keymap.columnOf, first]
    simp [Keymap.xkbColumn, start, third, pair]
  have chosen := Keymap.select_symbol on code state down isRepeat
    (by rw [column]; exact pair) (by rw [column]; exact plain)
  rw [chosen, column]
  simp

/-- Without a third level both states read the same pair. -/
theorem x11_keymap_plain : Spec.x11_keymap_plain := by
  intro m code state down isRepeat on low high mods
  have empty : m.hasPair code (m.thirdPair state) = false := by
    simp [Keymap.hasPair, low, high]
  refine Keymap.select_congr on code mods.symm ?_ down isRepeat
  simp [Keymap.xkbColumn, empty, Keymap.layout_withoutThirdLevel,
    Keymap.thirdLevel_withoutThirdLevel]

end LeanGtk.Proofs

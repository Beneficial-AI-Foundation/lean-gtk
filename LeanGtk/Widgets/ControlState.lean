import LeanGtk.Tree.ControlState
import LeanGtk.View.Theme

/-! # Widget interaction palettes (Plan.md §4.9 X-4, §5.5) -/

namespace LeanGtk

/-- Default states retain the exact token pairs supplied by the theme. -/
theorem ControlState.idle_colors (theme : Theme) (style : ButtonStyle) (tint : ColorToken) :
    colors {} theme style tint = theme.button style false tint := rfl

/-- Disabled controls always use the same disabled colors regardless of history. -/
theorem ControlState.disabled_colors (st : ControlState) (theme : Theme) (style : ButtonStyle)
    (tint : ColorToken) (h : st.disabled = true) :
    st.colors theme style tint = theme.button style true tint := by
  simp [colors,h]

end LeanGtk

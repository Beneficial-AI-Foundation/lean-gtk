/-!
# Shapes of the mouse pointer (Plan.md §3.7, §4.6 H-1, §5.4)

The thirteen shapes that the core cursor font of X11, macOS, Windows and `wp_cursor_shape_v1` all
have. A view names one with `.pointer` or `.pointerAt`. A backend maps each to its own system, and
shows `arrow` in a new window until it is told another one.
-/

namespace LeanGtk

/-- What the mouse pointer looks like. The system draws it, so the picture differs between them. -/
inductive PointerShape where
  /-- The ordinary arrow. -/
  | arrow
  /-- A hand with a raised finger, for something to press. -/
  | pointer
  /-- The text cursor, for text that can be edited or selected. -/
  | text
  /-- A thin cross, to choose a place. -/
  | crosshair
  /-- For something that can be moved in every direction. -/
  | move
  /-- The program is busy. -/
  | wait
  /-- Help is available here. -/
  | help
  /-- Resize to the left and right. -/
  | horizontal
  /-- Resize up and down. -/
  | vertical
  /-- Resize at the upper left corner. -/
  | northWest
  /-- Resize at the upper right corner. -/
  | northEast
  /-- Resize at the lower left corner. -/
  | southWest
  /-- Resize at the lower right corner. -/
  | southEast
  deriving DecidableEq, Repr, Inhabited

end LeanGtk

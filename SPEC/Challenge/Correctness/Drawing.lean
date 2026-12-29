import LeanGtk.Spec.Correctness.Render
import LeanGtk.Spec.Correctness.Presentation
import LeanGtk.Spec.Correctness.Contrast

namespace LeanGtk.Proofs

/-- The toolkit's reference renderer draws exactly what the drawing commands mean. Every kind of
command has a definition that says, for each pixel, which new colour it gives to an old one. Each
pixel in the area to be painted gets exactly the colour that this definition gives for the whole
list of commands, and all other pixels keep their colour. `frames_transfer` says that the pixels
handed on for display are those of this renderer. -/
theorem render_eq_denote : LeanGtk.Spec.render_eq_denote := sorry

/-- Every change of a window's picture is handed on for display. When the toolkit has prepared a new
picture, every pixel whose colour differs from the picture before, and every pixel if there was
none, lies in a rectangle that is handed on for display, and the bytes of this rectangle are exactly
those of the complete new picture as the reference renderer draws it. What the display server does
with the rectangle is not part of this claim. -/
theorem frames_transfer : LeanGtk.Spec.frames_transfer := sorry

/-- In the four built-in colour schemes (light, dark and two with high contrast), every pair of
colours on the toolkit's own list has the contrast that the web guidelines WCAG ask for: at least
4.5 to 1 if the pair is for text, and at least 3 to 1 if it is for large text, borders or the focus
ring. This is calculated without rounding errors. Colours that a program chooses itself, and pairs
that are not on the list, are not covered. -/
theorem theme_contrast : LeanGtk.Spec.theme_contrast := sorry

end LeanGtk.Proofs

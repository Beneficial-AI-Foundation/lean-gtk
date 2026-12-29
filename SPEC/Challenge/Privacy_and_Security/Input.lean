import LeanGtk.Spec.Security.HitTesting
import LeanGtk.Spec.Stability.X11Events

namespace LeanGtk.Proofs

/-- The view that the toolkit picks for a point of the window is the one in front. Of all views that
take part, contain the point, are visible and enabled and are not cut off there (and whose
surrounding views are not hidden, disabled or cut off there either), it is the one that is painted
last. If there is no such view, none is picked. Which views take part is a rule that the statement
leaves open. A view that does not take part lets the point through to what is behind it. -/
theorem hit_topmost : LeanGtk.Spec.hit_topmost := sorry

/-- On X11, other programs can send a window messages that look like key presses or mouse clicks,
and the display server marks them. When the toolkit turns the basic events of the X11 protocol into
input, it drops every marked one: it gives no input and changes nothing that the toolkit remembers
about the keyboard and the mouse. The same holds for event numbers that the basic protocol does not
have. Input that a program makes through a test extension of the server is not marked and is not
covered. -/
theorem x11_events_reject : LeanGtk.Spec.x11_events_reject := sorry

end LeanGtk.Proofs

import LeanGtk.Spec.Security.Activation
import LeanGtk.Spec.Correctness.WindowRuntime

namespace LeanGtk.Proofs

/-- With the toolkit's own commands, a program can write to the clipboard, open a web address, show
or remove a notification, open a file dialog or start to drag text only shortly after a mouse button
or a key was used. For every sequence of input events, clock readings and commands, the toolkit lets
such a command through only with a number that it gave to an earlier mouse press, mouse release or
first press of a key in this sequence, and only within a set time after it, by the clock readings
that it got (5 seconds by default). An event that the toolkit made up itself does not count. That a
person, and not another program, caused the event is not proved. A choice in the menu bar of macOS
counts as well and is not covered here. -/
theorem activation_trace : LeanGtk.Spec.activation_trace := sorry

/-- On X11 (Linux), where the toolkit can run several windows, it applies this rule each time it
lets such an action through: the action and its number are exactly those of the command that asked
for it, and the window that the command came from is open and has a record of this number that has
not run out. The record of another window does not count. How a record is kept is described by
`activation_trace`. That the record of each window is kept in this way is not part of either claim,
and neither is what the code that talks to the system does afterwards. -/
theorem window_runtime_authority : LeanGtk.Spec.window_runtime_authority := sorry

end LeanGtk.Proofs

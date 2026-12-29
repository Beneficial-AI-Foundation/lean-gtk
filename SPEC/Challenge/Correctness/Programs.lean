import LeanGtk.Spec.Correctness.WindowRuntime

namespace LeanGtk.Proofs

/-- On X11 (Linux), no command of a program is lost, repeated or moved in the toolkit. The toolkit
handles input in turns. After each turn, the state of the program is the result of its update
function for the messages handled in this turn, one after the other. The commands that were let
through or refused in the turn, followed by those that still wait, are exactly those that waited
before, then the clipboard writes that the keys for copy and cut in a text field asked for, then the
new commands of the program, all in their order. Every result is passed on once and in this order,
except that one clipboard request may be put aside in a waiting place. What a command then does
outside the toolkit is not part of this claim. -/
theorem window_runtime_order : LeanGtk.Spec.window_runtime_order := sorry

end LeanGtk.Proofs

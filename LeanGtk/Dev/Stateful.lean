import Lean
import LeanGtk.View.Stateful

/-!
# Local-state declarations (Plan.md §5.3)

Tag a declaration by its compiled module and UTF-8 byte offset. Neither the
checkout path nor the runtime value of the initializer enters the tag.
-/

namespace LeanGtk

open Lean Elab Term

/-- Bind a typed state value and its setter at this declaration site. -/
syntax (name := statefulTerm) "stateful% " term:arg term : term

/-- Expand the declaration while preserving the expected message type. -/
@[term_elab statefulTerm]
def elabStateful : TermElab := fun stx expected => do
  let `(stateful% $init:term $content) := stx | throwUnsupportedSyntax
  let some pos := stx.getPos? | throwErrorAt stx "stateful% requires a source location"
  let tag := Syntax.mkStrLit s!"{← getMainModule}:{pos.byteIdx}"
  elabTerm (← `(LeanGtk.stateful $tag $init $content)) expected

end LeanGtk

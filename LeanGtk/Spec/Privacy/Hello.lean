import LeanGtk.App.Hello

/-! # Commands of the greeting program (Plan.md §4.11 C-2, review/PLAN.md §1c) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
C-2. Hello starts in daytime and applies every update without issuing
commands. It requests no subscriptions and ignores effect replies.
This describes the program alone. The runtime can perform automatic
operations independently of program commands. -/
def hello_no_commands : Prop :=
  let p := Hello.program
  p.init = (false, []) ∧
    (∀ msg state, p.update msg state = (msg state, [])) ∧
    (∀ state, p.subscriptions state = []) ∧
    ∀ id reply, p.onEffect id reply = none

end LeanGtk.Spec

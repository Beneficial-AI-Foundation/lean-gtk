import LeanGtk.Driver.App
import Tests.X11.RestrictedClipboard

/-! Entry point of `tests-restricted-clipboard`, for `scripts/x11-clipboard.sh` (review/PLAN.md §2).
The three runs differ in one thing each: the standard launch, the same without the class for a paste into
a text field, and the same with the class-only launch, where a command of the program may read. -/

open LeanGtk Tests.X11.RestrictedClipboard

def main (args : List String) : IO UInt32 := do
  let all : List Capability := [.fieldPaste,.clipboardWrite,.clipboardRead]
  let classes ← match args with
    | [] | ["--class-only"] => pure all
    | ["--no-field-paste"] => pure (all.erase .fieldPaste)
    | _ => throw (.userError "usage: tests-restricted-clipboard [--no-field-paste | --class-only]")
  let profile ← match profile classes with
    | .ok p => pure p
    | .error e => throw (.userError (toString e))
  let cfg : Driver.Config := {size := ⟨300,60⟩, sharedMemory := false}
  if args == ["--class-only"] then App.runRestricted profile program cfg .classOnly
  else App.runRestricted profile program cfg

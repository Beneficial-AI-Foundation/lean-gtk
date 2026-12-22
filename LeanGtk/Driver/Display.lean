import LeanGtk.Backend.X11.Startup
import Std.Async.System
/-! # Local display grants at startup (Plan.md §3.4, §4.11 C-0) -/
namespace LeanGtk.Driver
/-- Convert a checked boundary result to a driver exception. -/
def checked {α : Type} (r : Result α) : IO α :=
  match r with
  | .ok x => pure x
  | .error e => throw (.userError e.toMessage)

/-- An explicit empty authority path requests anonymous setup. Otherwise
use the selected file, rejecting oversize input before decoding. -/
def credentials (number : Nat) (authority : Option String) : IO (ByteArray × ByteArray) := do
  if authority == some "" then return (.empty,.empty)
  let path ← match authority with
    | some p => pure p
    | none => do
      if let some p ← IO.getEnv "XAUTHORITY" then pure p
      else
        let some home ← IO.getEnv "HOME" | throw (.userError "missing Xauthority path")
        pure (home ++ "/.Xauthority")
  let bytes ← IO.FS.withFile path .read fun f => do
    let mut buf := ByteArray.empty
    repeat
      let b ← f.read (min 65536 (Limits.default.displayReply + 1 - buf.size)).toUSize
      if b.isEmpty then break
      buf := buf ++ b
      checked (Limits.default.check .displayReply buf.size)
    return buf
  checked (X11.Startup.authority .default number (← Std.Async.System.getHostName) bytes)
end LeanGtk.Driver

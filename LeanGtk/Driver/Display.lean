import LeanGtk.Driver.Worker
import LeanGtk.Backend.X11.Startup
import Std.Async.System
/-! # Local display grants at startup (Plan.md §3.4, §4.11 C-0) -/
namespace LeanGtk.Driver
/-- An explicit empty authority path requests anonymous setup. Otherwise
use the selected file, rejecting oversize input before decoding. Only the
default file may be missing, and the setup is anonymous then, as in Xlib. A
file that was named and any other read error end the start. -/
def credentials (number : Nat) (authority : Option String) : IO (ByteArray × ByteArray) := do
  if authority == some "" then return (.empty,.empty)
  let named ← match authority with
    | some p => pure (some p)
    | none => IO.getEnv "XAUTHORITY"
  let path ← match named with
    | some p => pure p
    | none => do
      let some home ← IO.getEnv "HOME" | return (.empty,.empty)
      pure (home ++ "/.Xauthority")
  let file ← try some <$> IO.FS.Handle.mk path .read catch e =>
    match named, e with
    | none, .noFileOrDirectory .. => pure none
    | _, _ => throw e
  let some f := file | return (.empty,.empty)
  let mut bytes := ByteArray.empty
  repeat
    let b ← f.read (min 65536 (Limits.default.displayReply + 1 - bytes.size)).toUSize
    if b.isEmpty then break
    bytes := bytes ++ b
    checked (Limits.default.check .displayReply bytes.size)
  checked (X11.Startup.authority .default number (← Std.Async.System.getHostName) bytes)
end LeanGtk.Driver

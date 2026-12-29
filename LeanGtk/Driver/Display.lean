import LeanGtk.Driver.Worker
import LeanGtk.Backend.X11.NativeRequest
import Std.Async.System
/-! # Local display grants at startup (Plan.md §3.4, §4.11 C-0) -/
namespace LeanGtk.Driver
/-- What the environment says about the authority file. `HOME` counts only without `XAUTHORITY`.
`X11.Native.source` decides what follows from it. -/
def authorityEnvironment : IO X11.Native.Environment := do
  match ← IO.getEnv "XAUTHORITY" with
  | some path => return {authority := some path}
  | none => return {home := ← IO.getEnv "HOME"}

/-- Read the file of a checked plan, rejecting oversize input before decoding. A file that may be
missing gives an anonymous setup then, as in Xlib. Any other read error ends the start. -/
def readAuthority (r : X11.Native.AuthorityRead) : IO (ByteArray × ByteArray) := do
  let limits := {Limits.default with displayReply := r.most}
  let read := IO.FS.withFile r.path .read fun f => do
    let mut buf := ByteArray.empty
    repeat
      let b ← f.read (min 65536 (r.most + 1 - buf.size)).toUSize
      if b.isEmpty then break
      buf := buf ++ b
      checked (limits.check .displayReply buf.size)
    return buf
  let content ← try some <$> read catch e =>
    match r.required, e with
    | false, .noFileOrDirectory .. => pure none
    | _, _ => throw e
  let some bytes := content | return (.empty,.empty)
  checked (X11.Startup.authority limits r.number (← Std.Async.System.getHostName) bytes)

/-- The name and the password for one display, from the file that an ordinary launch selects. An
explicit empty path requests an anonymous setup. -/
def credentials (number : Nat) (authority : Option String) : IO (ByteArray × ByteArray) := do
  let env ← if authority.isNone then authorityEnvironment else pure {}
  match X11.Native.select .ordinary number 0 (X11.Native.source authority env) with
  | .error e => checked (.error e.error)
  | .ok r => match r.plan.authority with
    | none => return (.empty,.empty)
    | some read => readAuthority read
end LeanGtk.Driver

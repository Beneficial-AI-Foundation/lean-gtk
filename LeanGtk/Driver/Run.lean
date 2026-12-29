import LeanGtk.Driver.Posix
import LeanGtk.Driver.Fonts
import LeanGtk.Driver.Win
import LeanGtk.Backend.X11.Host
import LeanGtk.Backend.PlatformCapabilities
/-! # Shared-model X11 host and optional scoped desktop bus (Plan.md §3.4, §4.10–11)

With `late`, a socket pair joins every wait of the loop. An answer from another thread writes one
byte to it. The order that keeps an answer from being overlooked is in `Backend/X11/Host.lean`. A
full pair refuses the byte, but then the wake-up is already pending. Without `late` there is no
pair, and the loop waits as it would without late answers. On Windows `run` uses `Driver.Win`, which has
a call of its own to end a wait. -/
namespace LeanGtk.Driver
open Posix
variable {σ μ ε ρ : Type}

/-- The waits of the X11 loop, which a byte sent to the other end of `ear` ends too. The bytes are
taken before the wait returns. -/
def bell (ear : Socket) : XHost.Bell IO Socket :=
  let taken := fun (r : Ready) => do
    if r.readable then discard (ear.read 4096)
    return r.readable
  { wait := fun a writing ns => do
      let (x,woken) ← a.waitPair ear writing false ns
      return (x,← taken woken)
    waitPair := fun a b writeA writeB ns => do
      let (x,y,woken) ← a.waitThree b ear writeA writeB ns
      return ((x,y),← taken woken) }

private def operations (effect : ε → IO (Option ρ)) (late : Option (LateEffects ε ρ))
    (ear : Option Socket)
    (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) :
    XHost.Ops IO Socket μ ε ρ (_root_.Task μ) where
  checked := checked
  attempt action := do
    try return .ok (← action)
    catch e => return .error (.protocol "D-Bus" e.toString)
  defaultDisplay := do return (← IO.getEnv "DISPLAY").getD ""
  credentials := credentials
  startupFonts := startupFonts
  display := withSocket
  clock := now
  entropy := IO.getRandomBytes 16
  read := Socket.read
  write := @Socket.write
  checkedWrite := Socket.writeChecked
  checkedReport := Socket.writeReported
  claimReport := Socket.writeGuarded
  poll := Socket.poll
  pair := Socket.pollPair
  wait := Socket.wait
  waitPair := Socket.waitPair
  close := Socket.close
  peer := withOptionalBus
  jobs := jobOps effect late
  get := jobs.get
  save := jobs.set
  drive := fun initial step => drive initial step
  reserve := if System.Platform.isOSX then none else some fun size => do
    let segment ← Shm.Segment.create size
    return {fill := segment.write,attach := fun socket packet => socket.attach segment packet}
  bell := ear.map bell

/-- In the compatibility interface, the service write uses the checked
socket path and the permit from the same host and display snapshot. -/
theorem operations_service_write {β : Type} (effect : ε → IO (Option ρ))
    (late : Option (LateEffects ε ρ)) (ear : Option Socket)
    (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) (bus : Socket)
    (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (bytes : ByteArray) (offset : Nat) :
    XHost.serviceIO (operations effect late ear jobs) bus s x out (.ok (.write bytes offset)) =
      bus.writeChecked bytes offset (s.permit x out) := rfl

/-- The service turn's production call is the evidence-bearing POSIX
writer, with the same service, display and output used by the decision. -/
theorem operations_service_report {β : Type} (effect : ε → IO (Option ρ))
    (late : Option (LateEffects ε ρ)) (ear : Option Socket)
    (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) (bus : Socket)
    (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (bytes : ByteArray) (offset : Nat) :
    XHost.serviceCall (operations effect late ear jobs) bus s x out (.ok (.write bytes offset)) =
      bus.writeReported bytes offset (s.permit x out) := rfl

/-- A claim of the clipboard goes through the guarded POSIX writer, with the permit of the
display state that produced it. -/
theorem operations_claim (effect : ε → IO (Option ρ)) (late : Option (LateEffects ε ρ))
    (ear : Option Socket) (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) (socket : Socket)
    (x : X11.Multi.State σ μ ε ρ .default) (f : X11.Multi.ClaimFrame) (bytes : ByteArray)
    (offset : Nat) :
    (operations effect late ear jobs).claimReport socket bytes offset (x.permitClaim f) =
      socket.writeGuarded bytes offset (x.permitClaim f) := rfl

private def host (p : Program σ μ ε ρ) (cfg : Config) (effect : ε → IO (Option ρ))
    (mode : Runtime.Mode μ) (bus : XHost.Channel σ μ ε) (late : Option (LateEffects ε ρ)) :
    IO Stats := do
  let go := fun ear => do
    let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
    let ops := operations effect late ear jobs
    try XHost.connect ops p cfg mode bus
    finally (← jobs.get).cleanup ops.jobs
  let some l := late | go none
  withPair fun out ear => l.late.serve (discard (out.write (ByteArray.empty.push 1))) (go (some ear))

/-- Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked.
This entry point only opens the display connection. On Windows it opens one Win32 window instead
(docs/windows.md); of the settings, those about X11 have no effect there.

With `late` the handler in it takes the effects in place of `effect`, and may leave one to be
answered later from another thread (`Driver.Late`). -/
def run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (late : Option (LateEffects ε ρ) := none) : IO Stats :=
  if System.Platform.isWindows then Win.runWith p cfg effect mode late
  else host p cfg effect mode .display late

/-- Run a restricted application on Linux X11. Choose the profile and the
configuration in trusted host code. Set `sharedMemory := false` and leave
`fontDirectory` unset. The host still resolves the local display, reads its
authority file when configured, queries settings and uses the bundled fonts.
There is no effect handler, late channel, desktop bus or input-method grant.

Every clipboard transfer needs a grant of its own: one window, one gesture of
the user and one deadline. A field paste needs `fieldPaste` in the profile. An
application read also needs a recipient, which the host registers with
`.scoped {reads := .application, recipient := some r}`. `Cmd.clipboardRead` is
refused then. For a program that uses this command, choose `.classOnly`: there
the profile alone decides for all requests of a class.

An unsupported target or grant fails before display setup. The restriction
covers application requests. The host and its native calls require separate
deployment controls. -/
def runRestricted (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ)
    (cfg : Config) (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile)) :
    IO Stats := do
  let target := if System.Platform.isLinux then PlatformCapability.Target.linuxX11 else .unsupported
  if let .error _ := PlatformCapability.checkHelloTarget target then
    return ← checked (.error (.unsupported "restricted applications require Linux X11"))
  let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
  let ops := operations (ε := Empty) Empty.elim none none jobs
  try XHost.connectRestricted {ops with reserve := none} profile p cfg access
  finally (← jobs.get).cleanup ops.jobs

/-- Explicitly grant a second Unix connection and trusted pure service
callbacks alongside the display. Check Stats.busError on return. `late` is as in `run`. -/
def runWithBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (bus : Bus σ μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (late : Option (LateEffects ε ρ) := none) : IO Stats :=
  host p cfg effect mode (.desktop {Model := bus.Model,config := Loop.snapshots bus.config}) late

/-- Grant OpenURI, notification and file dialog access on a dedicated local bus.
Completion messages target only the originating window generation.

`Cmd.openDialog` shows the file chooser of the desktop portal, with the window as its parent. `complete`
gets `.dialog owner outcome` once for each accepted request: `.selected grant`, `.cancelled request` or
`.failed request reason`. On `.failed` a program can show its own `FileChooser`. One dialog can be open at
a time. It may stay open as long as the user likes, and is closed with its window. A folder needs a portal
with version 3 of the file chooser.

`late` is as in `run`. -/
def runWithPortals (p : Program σ μ ε ρ) (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (late : Option (LateEffects ε ρ) := none) : IO Stats :=
  host p cfg effect mode (.desktop (Loop.portals σ μ ε address complete)) late

/-- Explicitly grant a dedicated local IBus endpoint for public editors.
On connection failure continue with local input and report Stats.busError.
The physical-key timeout is in ns, bounded by the secure input delay.
`late` is as in `run`. -/
def runWithIBus (p : Program σ μ ε ρ) (address : DBus.Address) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (timeout : Duration := 250000000)
    (late : Option (LateEffects ε ρ) := none) : IO Stats :=
  host p cfg effect mode (.ibus address timeout) late

end LeanGtk.Driver

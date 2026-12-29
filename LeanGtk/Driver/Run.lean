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

/-- What every host on X11 does alike. The ways to a socket or to shared memory are arguments, so that a host
names only those that it has. `scripts/envscan.lean` relies on this for the sealed start. -/
private def operationsWith (display : X11.Native.DisplayConnect → (Socket → IO Stats) → IO Stats)
    (peer : DBus.Address → (Result (Socket × UInt32) → IO Stats) → IO Stats)
    (reserve : Option (Nat → IO (XHost.Memory IO Socket)))
    (effect : ε → IO (Option ρ)) (late : Option (LateEffects ε ρ)) (ear : Option Socket)
    (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) :
    XHost.Ops IO Socket μ ε ρ (_root_.Task μ) where
  checked := checked
  attempt action := do
    try return .ok (← action)
    catch e => return .error (.protocol "D-Bus" e.toString)
  defaultDisplay := do return (← IO.getEnv "DISPLAY").getD ""
  authorityEnvironment := some authorityEnvironment
  credentials := readAuthority
  startupFonts := startupFonts
  display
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
  peer
  jobs := jobOps effect late
  get := jobs.get
  save := jobs.set
  drive := fun initial step => drive initial step
  reserve
  bell := ear.map bell

private def operations (effect : ε → IO (Option ρ)) (late : Option (LateEffects ε ρ)) (ear : Option Socket)
    (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) : XHost.Ops IO Socket μ ε ρ (_root_.Task μ) :=
  operationsWith Posix.withDisplay withOptionalBus
    (if System.Platform.isOSX then none else some fun size => do
      let segment ← Shm.Segment.create size
      return {fill := segment.write,attach := fun socket packet => socket.attach segment packet})
    effect late ear jobs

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

/-- Every start on X11 opens the display and the authority file through the two functions that take
only the operations of a checked plan. -/
theorem operations_acquire (effect : ε → IO (Option ρ)) (late : Option (LateEffects ε ρ))
    (ear : Option Socket) (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) :
    (operations effect late ear jobs).display = Posix.withDisplay ∧
    (operations effect late ear jobs).credentials = readAuthority := ⟨rfl,rfl⟩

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

/-- The system that the program runs on, with the connection that `run` opens there. -/
def target : PlatformCapability.Target :=
  if System.Platform.isWindows then .win32
  else if System.Platform.isOSX then .macX11
  else if System.Platform.isLinux then .linuxX11
  else .unsupported

/-- Whether a restricted application can start on this host with this adapter. Only X11 on Linux ties every
clipboard transfer to a grant. AppKit, Win32, Wayland and an embedding host have no path for a profile, so
they are refused, also on Linux. -/
def checkTarget (host adapter : PlatformCapability.Target) : Result Unit :=
  match PlatformCapability.checkHelloTarget host,PlatformCapability.checkHelloTarget adapter with
  | .ok (),.ok () => .ok ()
  | _,_ => .error (.unsupported "restricted applications require Linux X11")

/-- Both have to be X11 on Linux. -/
theorem checkTarget_ok {host adapter : PlatformCapability.Target} :
    checkTarget host adapter = .ok () ↔ host = .linuxX11 ∧ adapter = .linuxX11 := by
  cases host <;> cases adapter <;> simp [checkTarget,PlatformCapability.checkHelloTarget]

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

A host that chooses between adapters passes its choice as `adapter`. Every other one than `.linuxX11`, and
every other system, is refused before anything else happens (`runRestricted_refused`).

`native` limits which display and which authority file the start may open, however they were named.
`{displays := .only 7, authority := .only "/run/app/auth"}` pins both, and `{}` permits neither. A start
outside it ends with an error before it opens either. By default any local display and any file may be named,
as for an ordinary program. An unsupported grant
fails before display setup. The restriction
covers application requests. The host and its native calls require separate
deployment controls. -/
def runRestricted (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ)
    (cfg : Config) (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile))
    (adapter : PlatformCapability.Target := .linuxX11)
    (native : X11.Native.Grant := .ordinary) : IO Stats :=
  match checkTarget target adapter with
  | .error e => checked (.error e)
  | .ok () => do
    let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
    let ops := operations (ε := Empty) Empty.elim none none jobs
    try XHost.connectRestricted {ops with reserve := none} profile p cfg access native
    finally (← jobs.get).cleanup ops.jobs

/-- C-1. The refusal is the whole action. On another system than Linux, or for another adapter than X11, a
restricted launch is equal to one `throw`. So it opens no display or window, reads no clock or file, and never
looks at the program, and it does not fall back to `run`. -/
theorem runRestricted_refused (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ)
    (cfg : Config) (access : Windows.Restricted.Scoped.Access μ) {adapter : PlatformCapability.Target}
    (native : X11.Native.Grant) (other : target ≠ .linuxX11 ∨ adapter ≠ .linuxX11) :
    runRestricted profile p cfg access adapter native =
      throw (IO.userError (toString (Error.unsupported "restricted applications require Linux X11"))) := by
  have no : checkTarget target adapter =
      .error (.unsupported "restricted applications require Linux X11") := by
    cases check : checkTarget target adapter with
    | ok => exact absurd (checkTarget_ok.mp check) (by grind)
    | error e =>
      unfold checkTarget at check
      split at check
      · contradiction
      · exact check.symm
  unfold runRestricted
  rw [no]
  rfl

/-- On Linux with X11 the launch is the restricted X11 host with the same profile, the same access and the same
limits for the display and the authority file. -/
theorem runRestricted_x11 (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ)
    (cfg : Config) (access : Windows.Restricted.Scoped.Access μ) (native : X11.Native.Grant)
    (linux : target = .linuxX11) :
    runRestricted profile p cfg access .linuxX11 native = (do
      let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
      let ops := operations (ε := Empty) Empty.elim none none jobs
      try XHost.connectRestricted {ops with reserve := none} profile p cfg access native
      finally (← jobs.get).cleanup ops.jobs) := by
  unfold runRestricted
  rw [checkTarget_ok.mpr ⟨linux,rfl⟩]

/-! ## The sealed start

`runSealed` is a function of its own and not a setting of `runRestricted`. The host has one way to the display,
`withSealedDisplay`, and no way to another socket or to shared memory. `scripts/envscan.lean` checks that a program
that reaches this way reaches no other one. -/

/-- The host of the sealed start. -/
private def sealedOperations (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) :
    XHost.Ops IO Socket μ Empty ρ (_root_.Task μ) :=
  operationsWith Posix.withSealedDisplay
    (fun _ use => use (.error (.unsupported "a sealed application has no second connection"))) none
    Empty.elim none none jobs

/-- C-0. The sealed start gets its display from the function that seals the process, and reads the authority file as
every other start does. -/
theorem sealedOperations_acquire (jobs : IO.Ref (XHost.Registry μ ρ (_root_.Task μ))) :
    (sealedOperations jobs).display = Posix.withSealedDisplay ∧
    (sealedOperations jobs).credentials = readAuthority := ⟨rfl,rfl⟩

/-- What `c/lgtk_launch.c` hands to the program: the number of the display and the path of the authority file. -/
def sealedArguments : List String → Result (Nat × String)
  | [number,authority] =>
    match number.toNat? with
    | some n =>
      if toString n == number && authority.startsWith "/" then .ok (n,authority)
      else .error (.invalidArgument "arguments of the launcher")
    | none => .error (.invalidArgument "arguments of the launcher")
  | _ => .error (.invalidArgument "arguments of the launcher")

/-- Run a restricted application in the sandbox of docs/restricted-linux.md, on Linux X11. The program has to be
started by `c/lgtk_launch.c`. In any other process this throws before the first use of `p`, and so it does if any
part of the sandbox is missing.

The grant has exactly the display and the authority file that are given here. What the settings and the
environment name must be the same two, or the start is refused. The rest is as for `runRestricted`. -/
def runSealed (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ) (cfg : Config)
    (number : Nat) (authority : String)
    (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile)) : IO Stats :=
  match checkTarget target .linuxX11 with
  | .error e => checked (.error e)
  | .ok () => do
    let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
    let ops := sealedOperations jobs
    try XHost.connectRestricted ops profile p cfg access ⟨.only number,.only authority⟩
    finally (← jobs.get).cleanup ops.jobs

/-- C-0. On Linux a sealed start is the restricted X11 host with the sealed operations and a grant for one display
and one file. So `native_start_permitted` and `native_start_refused` cover it. -/
theorem runSealed_x11 (profile : Windows.Restricted.Profile) (p : Program σ μ Empty ρ) (cfg : Config)
    (number : Nat) (authority : String) (access : Windows.Restricted.Scoped.Access μ)
    (linux : target = .linuxX11) :
    runSealed profile p cfg number authority access = (do
      let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
      let ops := sealedOperations jobs
      try XHost.connectRestricted ops profile p cfg access ⟨.only number,.only authority⟩
      finally (← jobs.get).cleanup ops.jobs) := by
  unfold runSealed
  rw [checkTarget_ok.mpr ⟨linux,rfl⟩]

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

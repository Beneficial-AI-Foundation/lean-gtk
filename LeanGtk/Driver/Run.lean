import LeanGtk.Driver.Posix
import LeanGtk.Driver.Fonts
import LeanGtk.Driver.Win
import LeanGtk.Backend.X11.Host
/-! # Shared-model X11 host and optional scoped desktop bus (Plan.md §3.4, §4.10–11) -/
namespace LeanGtk.Driver
open Posix
variable {σ μ ε ρ : Type}

private def operations (effect : ε → IO (Option ρ))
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
  poll := Socket.poll
  pair := Socket.pollPair
  wait := Socket.wait
  waitPair := Socket.waitPair
  close := Socket.close
  peer := withOptionalBus
  jobs := jobOps effect
  get := jobs.get
  save := jobs.set
  drive := fun initial step => drive initial step
  reserve := if System.Platform.isOSX then none else some fun size => do
    let segment ← Shm.Segment.create size
    return {fill := segment.write,attach := fun socket packet => socket.attach segment packet}

private def host (p : Program σ μ ε ρ) (cfg : Config) (effect : ε → IO (Option ρ))
    (mode : Runtime.Mode μ) (bus : XHost.Channel σ μ ε) : IO Stats := do
  let jobs ← IO.mkRef ({} : XHost.Registry μ ρ (_root_.Task μ))
  let ops := operations effect jobs
  try XHost.connect ops p cfg mode bus
  finally (← jobs.get).cleanup ops.jobs

/-- Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked.
This entry point only opens the display connection. On Windows it opens one Win32 window instead
(docs/windows.md); of the settings, those about X11 have no effect there. -/
def run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  if System.Platform.isWindows then Win.runWith p cfg effect mode else host p cfg effect mode .display

/-- Explicitly grant a second Unix connection and trusted pure service
callbacks alongside the display. Check Stats.busError on return. -/
def runWithBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (bus : Bus σ μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  host p cfg effect mode (.desktop {Model := bus.Model,config := Loop.snapshots bus.config})

/-- Grant OpenURI and notification access on a dedicated local bus.
Completion messages target only the originating window generation. -/
def runWithPortals (p : Program σ μ ε ρ) (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  host p cfg effect mode (.desktop (Loop.portals σ μ ε address complete))

/-- Explicitly grant a dedicated local IBus endpoint for public editors.
On connection failure continue with local input and report Stats.busError.
The physical-key timeout is in ns, bounded by the secure input delay. -/
def runWithIBus (p : Program σ μ ε ρ) (address : DBus.Address) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (timeout : Duration := 250000000) : IO Stats :=
  host p cfg effect mode (.ibus address timeout)

end LeanGtk.Driver

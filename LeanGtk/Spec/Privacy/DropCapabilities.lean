import LeanGtk.Backend.X11.History
import LeanGtk.Spec.Privacy.Capabilities

/-! # Restricted file-drop handoffs (Plan.md §4.11 C-0, review/PLAN.md §1b)

The opcode restriction is local to XDND polling. Other display operations
can change properties, and clipboard selection conversion is separate.
-/

namespace LeanGtk.Spec
open X11 X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits}

/-- DestroyWindow, DeleteProperty, SendEvent or GetInputFocus. This
excludes ChangeProperty (advertising) and ConvertSelection (reading). -/
def MaintenancePacket (bytes : ByteArray) : Prop :=
  (bytes[0]? = some 4 ∨ bytes[0]? = some 19 ∨ bytes[0]? = some 25 ∨ bytes[0]? = some 43) ∧
    bytes[0]? ≠ some 18 ∧ bytes[0]? ≠ some 24

/-- SECONDARY SPEC
C-0. Check the first byte produced by the encoder, including when the
sequence allocator substitutes a synchronization round trip. -/
def xdnd_maintenance_packet : Prop :=
  ∀ (lim : Limits) (c next : Client.State lim) (sent : Sequence.Sent),
    XdndWire.MaintenanceWrite c next sent → MaintenancePacket sent.bytes

/-- SECONDARY SPEC
C-0. Unsolicited incoming traffic with no registered handles or transfer
leaves no selected target, request or peer step to drive. -/
def passive_drop_receive : Prop :=
  ∀ (lim : Limits) (s : XdndWire.State lim) (c : Client.State lim) msg t next,
    s.passive = true → s.receive c msg = .ok (t,next) →
      t.passive = true ∧ next.xdnd.window? = none ∧ next.xdnd.request? = none ∧
        next.xdnd.step? next.seq.next = none ∧ t.maintenance next = true

/-- Check registration, drive and deferred writes at their scheduler
sites. No successful application delivery accounts for the drive result.
Only cleanup, negative responses and synchronization can be appended. -/
def DropDenied (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)) : Prop :=
  DropGuard.Blocked b r ∧
  (DropGuard.Driving b.1 → ∀ rt next o d, b.1.runtime = some rt →
    r.value.1.runtime = some next → rt.fileDrop o d ≠ some next) ∧
  (DropGuard.Writing b.1 → ∃ wire, b.1.session = some wire ∧ ∃ w,
    wire.pollXdnd = .ok (some w) ∧ XdndWire.MaintenanceWrite wire.client w.state.client w.sent ∧
    MaintenancePacket w.sent.bytes ∧
    if b.2.1.size + w.sent.bytes.size > lim.displayReply then r = .done b else
      r.value.1.session = some w.state ∧ r.value.2.1 = b.2.1 ++ w.sent.bytes)

/-- PRIMARY SPEC
C-0. Without drag/drop permission the X11 backend cannot register a drop
target, request a conversion through XDND or deliver dropped files.
This holds for finite runs from restricted startup, including host switches,
window reopen, repair and backpressure retries. The next turn is checked
even at prefixes preceding failure. Conflicting deferred work fails
explicitly. Successful turns have a trace and every edge is checked. -/
def restricted_drop_denied : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) name data mode now s out,
    Capability.dragDrop ∉ cfg.policy.grants →
    startRestricted cfg p config name data mode now = .ok (s,out) →
      s.session = none ∧ s.runtime = none ∧ out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        final.profile? = some cfg ∧ ∀ i,
          (∀ b, Before final i b →
            (DropGuard.Writing b.1 → ∀ wire, b.1.session = some wire →
              wire.drops.maintenance wire.client = false →
              iteration b = .error (Windows.Restricted.reason .dragDrop)) ∧
            ∀ r, iteration b = .ok r → DropDenied b r) ∧
          ∀ t next, X11.Multi.step final i = .ok (t,next) →
            (∃ xs, Trace final i xs t next) ∧
              ∀ xs, Trace final i xs t next → ∀ e ∈ xs, DropDenied e.1 e.2

/-- PRIMARY SPEC
C-0. `restricted_drop_denied` for every restricted launch, with a grant for each clipboard transfer
(the default) or with the decision of the profile alone. Without permission for drag and drop the
X11 backend cannot register a drop target, ask for a conversion through XDND or deliver dropped
files. This holds at every point of every turn of a finite run, also before a later failure. Deferred
work that conflicts with it fails with the reason. -/
def launch_drop_denied : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Windows.Restricted.Profile)
    (access : Windows.Restricted.Scoped.Access μ) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) name data mode now s out,
    Capability.dragDrop ∉ cfg.policy.grants →
    startProfile cfg access p config name data mode now = .ok (s,out) →
      s.session = none ∧ s.runtime = none ∧ out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        final.profile? = some cfg ∧ ∀ i,
          (∀ b, Before final i b →
            (DropGuard.Writing b.1 → ∀ wire, b.1.session = some wire →
              wire.drops.maintenance wire.client = false →
              iteration b = .error (Windows.Restricted.reason .dragDrop)) ∧
            ∀ r, iteration b = .ok r → DropDenied b r) ∧
          ∀ t next, X11.Multi.step final i = .ok (t,next) →
            (∃ xs, Trace final i xs t next) ∧
              ∀ xs, Trace final i xs t next → ∀ e ∈ xs, DropDenied e.1 e.2

end LeanGtk.Spec

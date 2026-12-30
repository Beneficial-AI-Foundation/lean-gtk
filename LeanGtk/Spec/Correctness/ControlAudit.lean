import LeanGtk.A11y.Actions
import LeanGtk.Event.Dispatch

/-! # Names and control action parity on an installed tree (Plan.md §4.9 X-2, X-8) -/

namespace LeanGtk.Spec

open EventDispatch

/-- PRIMARY SPEC
Every interactive entry has a nonblank name, even after overrides and
including icon-only controls and fields without visible captions (X-2). -/
def control_names : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (focus : Option NodeId)
      (p : A11y.Policy μ) (e : A11y.Entry), e ∈ (A11y.derive root focus p).entries →
    e.role.interactive → A11y.nonblank e.name = true ∧ e.name ≠ ""

/-- PRIMARY SPEC
For every available tap handler on a valid route, an accepted pointer tap,
Enter, Space and assistive activation all dispatch its one message. Keys
are compared at widget dispatch after shortcut arbitration (X-8). -/
def control_activation : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (t : HitTarget μ lim)
      (p : A11y.Policy μ) (m : μ) (button : UInt8) (sample : PointerEvent) (code : UInt32),
    soundPath t → A11y.Available root t.node p → t.handlers.onTap = some m →
    messages (run t (.up button sample true)) = [m] ∧
    widget t (press code .enter) = some (some m) ∧
    widget t (press code .space) = some (some m) ∧
    A11y.perform root t.id .activate p = .ok (.message m)

/-- PRIMARY SPEC
Each accepted arrow, Home, End or page adjustment has a matching assistive
operation. Both send the actual handler's message for the same step (X-8). -/
def control_steps : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (t : HitTarget μ lim)
      (p : A11y.Policy μ) (m : μ) (code : UInt32) (key : LogicalKey) (op : Adjustment),
    soundPath t → A11y.Available root t.node p → keyAdjustment key = some op →
    t.handlers.onAdjust.bind (· op) = some m →
    widget t (press code key) = some (some m) ∧
    ∃ a : A11y.Action, a.adjustment t.node = some op ∧
      A11y.perform root t.id a p = .ok (.message m)

/-- PRIMARY SPEC
A slider or scrollbar press and a wheel adjustment on a range control
produce the same message as an assistive sample with the same position
or displacement. A captured drag uses the same local geometry (X-8). -/
def control_samples : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (t : HitTarget μ lim)
      (p : A11y.Policy μ) (m : μ), soundPath t → A11y.Available root t.node p →
    (∀ sample : PointerEvent, A11y.roleOf t.node.source = .slider →
      t.handlers.onAdjust.bind (· (.point (sample.position - t.node.origin) t.node.box.size)) = some m →
      messages (run t (.down 1 sample)) = [m] ∧
      (adjustPoint t.node sample.position).message = some m ∧
      A11y.perform root t.id (.point sample.position) p = .ok (.message m)) ∧
    (∀ event : ScrollEvent,
      (A11y.roleOf t.node.source = .slider ∨ A11y.roleOf t.node.source = .spinButton) →
      t.handlers.onAdjust.bind (· (.wheel event.delta)) = some m →
      messages (run t (.input ⟨.scroll event,false⟩)) = [m] ∧
      A11y.perform root t.id (.wheel event.delta) p = .ok (.message m))

/-- PRIMARY SPEC
When a keyboard or composition edit commits a bounded buffer, the changed
notification and assistive replacement with the same text dispatch the
same message, including any field-specific normalization (X-8). A field for
a secret is different on purpose: its user can edit it, and an assistive
replacement is refused with one error, whatever the value and the secret are,
because it would show whether the value is the secret (X-6). -/
def control_edit : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (t : HitTarget μ lim)
      (p : A11y.Policy μ) (value : String) (f : String → μ),
    soundPath t → A11y.Available root t.node p → value.utf8ByteSize ≤ lim.paragraphBytes →
    t.handlers.onChange = some f →
    messages (run t (.changed value)) = [f value] ∧
    (t.handlers.secretInput = none →
      A11y.perform root t.id (.setValue value) p = .ok (.message (f value))) ∧
    (t.handlers.secretInput.isSome →
      A11y.perform root t.id (.setValue value) p =
        .error (.unsupported "unavailable accessibility action"))

end LeanGtk.Spec

import LeanGtk.A11y.Actions
import LeanGtk.Event.Focus

/-! # Accessible projection of installed layouts (Plan.md §4.9 X-1, X-3, X-4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Each presented occurrence has exactly one entry in document and focus traversal
order. Sibling and child identity sequences are preserved, including hidden
nodes and repeated occurrences in a malformed layout (X-1). -/
def accessibility_order : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (focus : Option NodeId)
      (policy : A11y.Policy μ),
    let tree := A11y.derive root focus policy
    let scope := Focus.Scope.ofTree root policy.focusable
    tree.root = root.id ∧ tree.entries.length = (Focus.nodes root).length ∧
    tree.entries.map A11y.Entry.id = (A11y.preorder root).map LaidOut.id ∧
    tree.entries.map A11y.Entry.id = scope.entries.map Focus.Entry.id ∧
    (∀ i : Nat, tree.entries[i]? = (Focus.nodes root)[i]?.map (A11y.describe focus policy)) ∧
    ∀ (i : Nat) (t : LaidOut μ lim), (Focus.nodes root)[i]? = some t →
      ∃ e : A11y.Entry, tree.entries[i]? = some e ∧ e.id = t.id ∧ e.children = t.children.map LaidOut.id

/-- PRIMARY SPEC
Accessible bounds are the full window-relative presented frame with the exact
clipped geometry available as a separate value (X-3). -/
def accessibility_geometry : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (focus : Option NodeId)
      (policy : A11y.Policy μ) (i : Nat) (t : LaidOut μ lim) (e : A11y.Entry),
    (Focus.nodes root)[i]? = some t →
    (A11y.derive root focus policy).entries[i]? = some e →
    e.bounds = t.frame ∧ e.visibleBounds = t.visibleFrame

/-- PRIMARY SPEC
Role, name, current value, checked, expanded, enabled and focused states are
read from the same placed occurrence and current window focus (X-4). -/
def accessibility_state : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (focus : Option NodeId)
      (policy : A11y.Policy μ) (i : Nat) (t : LaidOut μ lim) (e : A11y.Entry),
    (Focus.nodes root)[i]? = some t →
    (A11y.derive root focus policy).entries[i]? = some e →
    e.role = A11y.roleOf t.source ∧ e.name = A11y.nameOf t.source ∧
    e.value = A11y.valueOf t.source ∧ e.checked = t.source.props.checked ∧
    e.expanded = t.source.props.expanded ∧
    e.disabled = (t.style.disabled || t.source.props.disabled) ∧
    (e.focused ↔ focus = some t.id)

/-- PRIMARY SPEC
Successful assistive requests use one live visible enabled occurrence. A focus
request names that occurrence and an edit or activation emits exactly its
current handler's message. Edits respect the text byte limit (X-1, X-4). -/
def accessibility_actions : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (id : NodeId) (a : A11y.Action)
      (policy : A11y.Policy μ) (reply : A11y.Reply μ),
    A11y.perform root id a policy = .ok reply →
    ∃ t ∈ Focus.nodes root, t.id = id ∧ A11y.hidden t = false ∧ A11y.disabled t = false ∧
      (∀ focus, (A11y.derive root focus policy).lookup id = some (A11y.describe focus policy t) ∧
        a.kind ∈ (A11y.describe focus policy t).actions) ∧
      match a with
      | .minimum => (t.source.handlers.onAdjust.bind (· .minimum)).map A11y.Reply.message = some reply
      | .maximum => (t.source.handlers.onAdjust.bind (· .maximum)).map A11y.Reply.message = some reply
      | .pageUp => (t.source.handlers.onAdjust.bind (· .pageUp)).map A11y.Reply.message = some reply
      | .pageDown => (t.source.handlers.onAdjust.bind (· .pageDown)).map A11y.Reply.message = some reply
      | .point p => (t.source.handlers.onAdjust.bind (· (.point (p - t.origin) t.box.size))).map A11y.Reply.message = some reply
      | .wheel p => (t.source.handlers.onAdjust.bind (· (.wheel p))).map A11y.Reply.message = some reply
      | .increment => (t.source.handlers.onAdjust.bind (· .increment)).map A11y.Reply.message = some reply
      | .decrement => (t.source.handlers.onAdjust.bind (· .decrement)).map A11y.Reply.message = some reply
      | .activate => t.source.handlers.onTap.map A11y.Reply.message = some reply
      | .setValue text => text.utf8ByteSize ≤ lim.paragraphBytes ∧
        t.source.handlers.onChange.map (fun f => A11y.Reply.message (f text)) = some reply
      | .focus => reply = .focus id

end LeanGtk.Spec

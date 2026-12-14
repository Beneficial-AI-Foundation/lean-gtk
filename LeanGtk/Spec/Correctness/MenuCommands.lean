import LeanGtk.App.MenuCommands
import LeanGtk.Spec.Correctness.Shortcuts

/-! # Menu and shortcut consistency (Plan.md §4.6 H-7) -/

namespace LeanGtk.Spec
open MenuCommands

/-- PRIMARY SPEC
Each rendered command and its optional keyboard binding use the very same
model predicate and message. Even disabled duplicates in the declarations
are reported at their canonical scope and chord (H-7). -/
def menu_commands : Prop :=
  ∀ (σ μ : Type) (model : σ) (cmds : List (Command σ μ)),
    let t := MenuCommands.build model cmds
    let bindings := (cmds.map (·.row model)).filterMap Row.binding
    t.shortcuts.bindings = bindings ∧
    (∀ a, a ∈ t.shortcuts.conflicts ↔ (bindings.map Shortcut.Binding.address).count a ≥ 2) ∧
    ∀ cmd ∈ cmds,
      let r := cmd.row model
      r ∈ t.rows ∧ r.item.node.props.disabled = !(cmd.enabled model) ∧
      r.item.node.handlers.onTap = (if cmd.enabled model then some cmd.message else none) ∧
      r.binding = cmd.shortcut.map fun c =>
        ⟨c,cmd.message,cmd.scope,cmd.enabled model,cmd.allowRepeat⟩

/-- PRIMARY SPEC
For any chain of active scopes, only a genuine key can be consumed.
Text input, the first eligible shortcut and the widget compete in order.
Exactly the declarative winner is delivered and no two can win (H-7). -/
def menu_consumer : Prop :=
  ∀ (μ : Type) (t : MenuCommands.Table μ) scopes text widget (k : KeyEvent) (synthetic : Bool),
    (∀ d, t.route scopes text widget ⟨.key k,synthetic⟩ = some d ↔
      synthetic = false ∧ Consumes t.shortcuts scopes text widget k d) ∧
    ∀ a b, Consumes t.shortcuts scopes text widget k a →
      Consumes t.shortcuts scopes text widget k b → a = b

end LeanGtk.Spec

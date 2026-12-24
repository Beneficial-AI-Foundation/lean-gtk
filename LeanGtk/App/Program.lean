import LeanGtk.App.Cmd
import LeanGtk.App.Sub
import LeanGtk.App.Scene
import LeanGtk.View.Binding

/-! # Application programs (Plan.md §3.3, §4.11 C-2, §5.2, §5.7–5.9)

The application supplies values and pure functions, and the runtime owns the
activation ledger. App-specific requests leave the toolkit as values of type ε.
-/

namespace LeanGtk

/-- A pure model, message, effect and response program. -/
structure Program (σ μ ε ρ : Type) where
  /-- The first model and the commands to run at the start. -/
  init : σ × List (Cmd μ ε)
  /-- Handle one message: the new model and the commands to run. Messages arrive one at a time, in
  order. -/
  update : μ → σ → σ × List (Cmd μ ε)
  /-- The windows for a model. The runtime evaluates it again after messages. -/
  scene : σ → Scene μ
  /-- The event sources wanted for a model. A source stays active while the list contains it. -/
  subscriptions : σ → List (Sub μ) := fun _ => []
  /-- Turn the host's reply to an application effect into a message. `none` drops the reply, which
  is also the default. -/
  onEffect : EffectId → ρ → Option μ := fun _ _ => none

/-- Evaluate the scene once for this model and validate every declared
window before the runtime installs any of them. -/
def Program.windows {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (model : σ)
    (lim : Limits := .default) (scale : Scale := .one) : Result (WindowSet μ) :=
  (p.scene model).checked lim scale

/-- Build a command-free application from a model and a view of state transformers. -/
def App.simple {σ : Type} (init : σ) (view : σ → View (Update σ)) (title : String := "") :
    Program σ (Update σ) Empty Unit where
  init := (init, [])
  update f s := (f s, [])
  scene s := Window title (view s)

end LeanGtk

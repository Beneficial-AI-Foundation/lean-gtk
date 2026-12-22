import LeanGtk.App.Cmd
import LeanGtk.App.Sub
import LeanGtk.View.Basic
import LeanGtk.View.Binding

/-! # Single-window programs (Plan.md §3.3, §4.11 C-2, §5.2, §5.7–5.9)

The application supplies values and pure functions, and the runtime owns the
activation ledger. App-specific requests leave the toolkit as values of type ε.
-/

namespace LeanGtk

/-- A single application window and its current declarative content. -/
structure Scene (μ : Type) where
  title : String
  content : View μ

/-- Make the window description returned by a program's scene function. -/
def Window {μ : Type} (title : String) (content : ViewM μ PUnit) : Scene μ := ⟨title,content⟩

/-- A pure model, message, effect and response program. -/
structure Program (σ μ ε ρ : Type) where
  init : σ × List (Cmd μ ε)
  update : μ → σ → σ × List (Cmd μ ε)
  scene : σ → Scene μ
  subscriptions : σ → List (Sub μ) := fun _ => []
  onEffect : EffectId → ρ → Option μ := fun _ _ => none

/-- Build a command-free application from a model and a view of state transformers. -/
def App.simple {σ : Type} (init : σ) (view : σ → View (Update σ)) (title : String := "") :
    Program σ (Update σ) Empty Unit where
  init := (init, [])
  update f s := (f s, [])
  scene s := Window title (view s)

end LeanGtk

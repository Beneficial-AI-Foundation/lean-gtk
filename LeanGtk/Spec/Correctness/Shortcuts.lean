import LeanGtk.Event.Shortcut

/-! # Shortcut conflicts, priority and key ownership (Plan.md §4.6 H-7) -/

namespace LeanGtk.Spec

open Shortcut

/-- PRIMARY SPEC
A scope and canonical chord are reported exactly when at least two declarations
bind them, even if the declarations have identical messages or are disabled (H-7). -/
def shortcut_conflicts : Prop :=
  ∀ (μ : Type) (bs : List (Shortcut.Binding μ)) (a : Address),
    a ∈ (Shortcut.build bs).conflicts ↔ (bs.map Shortcut.Binding.address).count a ≥ 2

/-- Winning declaration according to independent scope and declaration order. -/
def Winning {μ : Type} (t : Table μ) (scopes : List Scope) (k : KeyEvent)
    (b : Shortcut.Binding μ) : Prop :=
  ∃ pre s post, scopes = pre ++ s :: post ∧
    (accepts k s b ∧ ∃ xs ys, t.bindings = xs ++ b :: ys ∧
      ∀ x ∈ xs, !(accepts k s x)) ∧
    ∀ earlier ∈ pre, ∀ x ∈ t.bindings, !(accepts k earlier x)

/-- PRIMARY SPEC
The ordered search returns precisely the first eligible declaration in the first
eligible scope, and no two distinct bindings can satisfy that criterion (H-7). -/
def shortcut_resolution : Prop :=
  ∀ (μ : Type) (t : Table μ) (scopes : List Scope) (k : KeyEvent),
    (∀ b, resolve t scopes k = some b ↔ Winning t scopes k b) ∧
    ∀ a b, Winning t scopes k a → Winning t scopes k b → a = b

/-- Declarative consumption rules. A text edit can consume silently. A widget
is eligible only if neither prior stage consumed the key. -/
def Consumes {μ : Type} (t : Table μ) (scopes : List Scope) (text widget : Handler μ)
    (k : KeyEvent) (d : Delivery μ) : Prop :=
  (∃ m, text k = some m ∧ d = ⟨.text,m⟩) ∨
  (text k = none ∧ ∃ b, Winning t scopes k b ∧ d = ⟨.shortcut b.scope,some b.message⟩) ∨
  (text k = none ∧ (∀ b, ¬Winning t scopes k b) ∧
    ∃ m, widget k = some m ∧ d = ⟨.widget,m⟩)

/-- PRIMARY SPEC
Every consumed key is routed according to the priority rules, with at most
one consumer and at most one message (H-7). -/
def shortcut_consumer : Prop :=
  ∀ (μ : Type) (t : Table μ) (scopes : List Scope) (text widget : Handler μ) (k : KeyEvent),
    (∀ d, route t scopes text widget k = some d ↔ Consumes t scopes text widget k d) ∧
    ∀ a b, Consumes t scopes text widget k a → Consumes t scopes text widget k b → a = b

end LeanGtk.Spec

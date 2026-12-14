import LeanGtk.View.Animation

/-! # Declarative transitions (Plan.md §4.8 A-8, §5.2, §5.6) -/

namespace LeanGtk

-- Ordinary pipeline field notation cannot infer the receiver of an
-- anonymous .move from its result type. Keep §5.6 scoped to open LeanGtk.
scoped infixl:65 " |>.combined " => Transition.combined

variable {μ ν : Type}

/-- Set a transition on every emitted root. The last modifier wins.
Use Transition.combined for simultaneous effects on the same subtree. -/
def ViewM.transition (v : ViewM μ PUnit) (effect : Transition) : View μ :=
  v.mapNodes fun n => {n with props := {n.props with transition := some effect}}

/-- The same operation with an explicit View namespace. -/
abbrev View.transition (v : View μ) (effect : Transition) : View μ :=
  ViewM.transition v effect

/-- Remapping messages cannot affect the chosen geometry or fade. -/
theorem Node.mapMessages_transition (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).props.transition = n.props.transition := by
  rw [Node.mapMessages_eq]

/-- For every matching policy the active declaration supplies the transition.
Read a removed subtree's outgoing effect from the previous presentation. -/
theorem Reconcile.atPath_transition (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    (atPath resolve old n p).props.transition = n.props.transition := by
  rw [atPath]
  rfl

end LeanGtk

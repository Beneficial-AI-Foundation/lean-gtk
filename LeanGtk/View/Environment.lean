import LeanGtk.Tree.Env
import LeanGtk.View.Basic

/-! # Environment overrides on view blocks (Plan.md §4.7 V-7, §5.5) -/

namespace LeanGtk

variable {μ α : Type} [Storable α]

/-- Attach a setting to this root without changing identity or adding a wrapper. -/
def Node.environment (n : Node μ) (k : EnvKey α) (x : α) : Node μ :=
  {n with props := {n.props with
    environment := n.props.environment.push (k.name,Storable.encode x)}}

/-- Override the key on every root emitted by the block. Repeated modifiers on
the same node are applied in order, with the last setting taking precedence. -/
def ViewM.environment (v : ViewM μ PUnit) (k : EnvKey α) (x : α) : View μ :=
  v.mapNodes (fun n => n.environment k x)

/-- An override is equivalent to extending the inherited environment after the
previous local declarations. -/
theorem Node.environment_enter (n : Node μ) (e : Env) (k : EnvKey α) (x : α) :
    e.enter (n.environment k x).props = (e.enter n.props).set k x := by
  simp [Node.environment,Env.enter,Env.set]

/-- Every emitted root sees the setting in its propagated context. -/
theorem ViewM.environment_read (v : ViewM μ PUnit) (e : Env) (k : EnvKey α) (x : α)
    (n : Node μ) (h : n ∈ (v.environment k x).nodes) :
    (n.propagate e).here.read k = .ok x := by
  rw [ViewM.environment, ViewM.nodes_mapNodes] at h
  obtain ⟨a,_,rfl⟩ := Array.mem_map.mp h
  rw [Node.propagate]
  simp [Node.environment_enter]

end LeanGtk

import LeanGtk.View.Environment

/-! # Typed subtree settings (Plan.md §4.7 V-7) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
At any valid path, the propagated context reads the nearest enclosing declaration
of a setting. All bindings nearer the node may concern other keys. With no binding
on that path or in the inherited context the key supplies its typed default (V-7). -/
def environment_nearest : Prop :=
  ∀ (μ α : Type) [Storable α] (k : EnvKey α) (n : Node μ) (e : Env) (is : List Nat)
    (bindings : List (String × Value)), n.overridesAt is = some bindings →
    ∃ localEnv, (n.propagate e).locate is = some localEnv ∧
      (∀ before after (x : α), bindings ++ e.bindings =
        before ++ (k.name,Storable.encode x) :: after →
        List.lookup k.name before = none → localEnv.read k = .ok x) ∧
      ((bindings ++ e.bindings).lookup k.name = none → localEnv.read k = .ok k.defaultValue)

/-- PRIMARY SPEC
The view modifier changes exactly its emitted roots. Every such root sees the typed
override and every other key retains its previous value (V-7). -/
def environment_modifier : Prop :=
  ∀ (μ α β : Type) [Storable α] [Storable β] (v : ViewM μ PUnit) (e : Env)
    (k : EnvKey α) (x : α) (j : EnvKey β),
    (v.environment k x).nodes = v.nodes.map (fun n => n.environment k x) ∧
    (∀ n ∈ (v.environment k x).nodes, (n.propagate e).here.read k = .ok x) ∧
    (j.name ≠ k.name → ∀ n ∈ v.nodes,
      ((n.environment k x).propagate e).here.read j = (n.propagate e).here.read j)

/-- SECONDARY SPEC
A malformed nearest binding reports a decoding error instead of exposing an
earlier override or silently defaulting (V-7). -/
def environment_invalid : Prop :=
  ∀ (α : Type) [Storable α] (k : EnvKey α) (e : Env) (v : Value),
    e.bindings.lookup k.name = some v → Storable.decode (α := α) v = none →
    e.read k = .error (.invalidArgument ("invalid environment value for " ++ k.name))

end LeanGtk.Spec

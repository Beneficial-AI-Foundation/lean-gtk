import LeanGtk.Tree.Retained

/-!
# Typed environment propagation (Plan.md §4.7 V-7, §5.5)

Keys have stable names and typed defaults. Reserve a distinct name for each key.
The checked reader decodes the nearest binding with the key's Storable instance.
A malformed binding reports an error. Absence alone selects the default.
A child shares its ancestors' immutable binding list, so siblings cannot leak
overrides into each other.
-/

namespace LeanGtk

/-- A named setting for values of type `α`. The same name denotes the same storage slot. -/
structure EnvKey (α : Type) where
  /-- The name of the setting. Two keys with one name share one value. -/
  name : String
  /-- The value where no view has set one. -/
  defaultValue : α

/-- An immutable stack of bindings, nearest first. -/
structure Env where
  bindings : List (String × Value) := []
  deriving Inhabited

/-- Light or dark appearance. -/
inductive ColorScheme where
  /-- Dark text on light backgrounds. -/
  | light
  /-- Light text on dark backgrounds. -/
  | dark
  deriving DecidableEq, Repr, Inhabited

/-- Standard or increased contrast. -/
inductive Contrast where
  /-- The normal palettes. -/
  | standard
  /-- The high-contrast palettes. -/
  | increased
  deriving DecidableEq, Repr, Inhabited

/-- Leading edge of direction-aware layout. -/
inductive LayoutDirection where
  /-- From left to right. Leading is left. -/
  | ltr
  /-- From right to left. Leading is right. -/
  | rtl
  deriving DecidableEq, Repr, Inhabited

instance : Storable ColorScheme where
  encode | .light => .string "light" | .dark => .string "dark"
  decode | .string "light" => some .light | .string "dark" => some .dark | _ => none
  decode_encode x := by cases x <;> rfl

instance : Storable Contrast where
  encode | .standard => .string "standard" | .increased => .string "increased"
  decode | .string "standard" => some .standard | .string "increased" => some .increased | _ => none
  decode_encode x := by cases x <;> rfl

instance : Storable LayoutDirection where
  encode | .ltr => .string "ltr" | .rtl => .string "rtl"
  decode | .string "ltr" => some .ltr | .string "rtl" => some .rtl | _ => none
  decode_encode x := by cases x <;> rfl

/-- Exact scale factors are stored as an integer over a positive denominator. -/
instance : Storable Rat where
  encode x := .list [.int x.num, .int x.den]
  decode
    | .list [.int n, .int d] =>
      if h : d.toNat ≠ 0 then some (Rat.normalize n d.toNat h) else none
    | _ => none
  decode_encode x := by simp [x.den_nz, Rat.normalize_self]

namespace EnvKey

/-- Preferred color scheme. -/
def colorScheme : EnvKey ColorScheme := ⟨"LeanGtk.colorScheme",.light⟩

/-- Preferred contrast. -/
def contrast : EnvKey Contrast := ⟨"LeanGtk.contrast",.standard⟩

/-- Logical leading direction. -/
def layoutDirection : EnvKey LayoutDirection := ⟨"LeanGtk.layoutDirection",.ltr⟩

/-- Font scale in exact logical units. -/
def textScale : EnvKey Rat := ⟨"LeanGtk.textScale",1⟩

/-- Request reduced motion. -/
def reduceMotion : EnvKey Bool := ⟨"LeanGtk.reduceMotion",false⟩

/-- Language tag. The default is undetermined. -/
def locale : EnvKey String := ⟨"LeanGtk.locale","und"⟩

end EnvKey

variable {α μ : Type}

namespace Env

/-- Add one typed binding to a context. -/
def set [Storable α] (e : Env) (key : EnvKey α) (value : α) : Env :=
  ⟨(key.name,Storable.encode value) :: e.bindings⟩

/-- Apply local overrides in declaration order. The last write on one node wins. -/
def enter (e : Env) (p : NodeProps) : Env := ⟨p.environment.toList.reverse ++ e.bindings⟩

/-- Read the nearest binding, validating its representation before use. -/
def read [Storable α] (e : Env) (key : EnvKey α) : Result α :=
  match e.bindings.lookup key.name with
  | none => .ok key.defaultValue
  | some raw =>
    match Storable.decode raw with
    | some x => .ok x
    | none => .error (.invalidArgument ("invalid environment value for " ++ key.name))

/-- Resolve the direction and scale consumed by the layout engine. -/
def toLayout (e : Env) : Result LayoutEnv := do
  let dir ← e.read .layoutDirection
  let scale ← e.read .textScale
  return { rtl := dir == .rtl, textScale := scale }

/-- The settings that layout, paint and animation read have valid values, or none at all. -/
def Readable (e : Env) : Prop :=
  (∃ x, e.read .layoutDirection = .ok x) ∧ (∃ x, e.read .textScale = .ok x) ∧
  (∃ x, e.read .colorScheme = .ok x) ∧ (∃ x, e.read .contrast = .ok x) ∧
  ∃ x, e.read .reduceMotion = .ok x

/-- The nearest typed binding takes precedence over all inherited values. -/
@[simp] theorem read_set [Storable α] (e : Env) (k : EnvKey α) (x : α) :
    (e.set k x).read k = .ok x := by simp [read,set]

/-- An unrelated override leaves a lookup unchanged. -/
theorem read_other {β : Type} [Storable α] [Storable β] (e : Env) (k : EnvKey α)
    (j : EnvKey β) (x : β) (h : k.name ≠ j.name) :
    (e.set j x).read k = e.read k := by simp [read,set,List.lookup_cons,beq_eq_false_iff_ne.mpr h]

end Env

/-- A context for each node of a view, in declaration order. -/
structure EnvTree where
  here : Env
  children : Array EnvTree

/-- Read the context of a descendant, returning none at an invalid index. -/
def EnvTree.locate (t : EnvTree) : List Nat → Option Env
  | [] => some t.here
  | i :: is => match t.children[i]? with
    | some child => child.locate is
    | none => none

/-- Apply a node's overrides before visiting its children. -/
def Node.propagate (n : Node μ) (e : Env := {}) : EnvTree :=
  let localEnv := e.enter n.props
  ⟨localEnv,n.children.attach.map fun child => child.val.propagate localEnv⟩
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

private theorem Node.propagate_eq (n : Node μ) (e : Env) :
    n.propagate e = ⟨e.enter n.props,n.children.map fun c => c.propagate (e.enter n.props)⟩ := by
  rw [propagate]
  simp

/-- The children of a view, each with the context that it inherits. -/
def EnvTree.walkShape : Walk.Shape (Node μ × Env) where
  kids x := let here := x.2.enter x.1.props; x.1.children.map (·,here)
  ends := ⟨fun x => Node.walkShape.size x.1,fun x c h => by
    obtain ⟨child,mem,rfl⟩ := Array.mem_map.mp h
    exact Node.walkShape.smaller x.1 child mem⟩

/-- `Node.propagate` with its unfinished nodes on the heap, for a view whose levels nobody has checked. -/
def Node.propagateWalk (n : Node μ) (e : Env := {}) : EnvTree :=
  Walk.run EnvTree.walkShape (fun x children => ⟨x.2.enter x.1.props,children⟩) (n,e)

/-- Compiled code propagates through a view of any depth in constant stack. -/
@[csimp] theorem Node.propagate_eq_propagateWalk : @Node.propagate = @Node.propagateWalk := by
  funext μ n e
  rw [propagateWalk,Walk.run_eq]
  induction n using Walk.Shape.induct Node.walkShape generalizing e with
  | step n ih =>
    rw [propagate_eq,Walk.fold_eq]
    simp only [EnvTree.walkShape,Array.map_map]
    congr 1
    exact Array.map_congr_left fun c mem => ih c mem _

/-- Apply overrides from the retained declaration after reconciliation. -/
def Retained.propagate (r : Retained μ) (e : Env := {}) : EnvTree := r.shape.propagate e

/-- Independent description of the overrides along one index path. The target's
most recent override comes first, followed by the overrides nearest its parent. -/
def Node.overridesAt (n : Node μ) : List Nat → Option (List (String × Value))
  | [] => some n.props.environment.toList.reverse
  | i :: is =>
    match n.children[i]? with
    | none => none
    | some child => (child.overridesAt is).map (· ++ n.props.environment.toList.reverse)

/-- Propagation gives precisely the bindings on the root-to-node path, nearest first. -/
theorem Node.propagate_locate (n : Node μ) (e : Env) (is : List Nat) :
    (n.propagate e).locate is =
      (n.overridesAt is).map (fun localBindings => Env.mk (localBindings ++ e.bindings)) := by
  induction is generalizing n e with
  | nil => rw [propagate]; rfl
  | cons i is ih =>
    rw [propagate,EnvTree.locate,overridesAt]
    have he : n.children.attach.map (fun x => x.val.propagate (e.enter n.props)) =
        n.children.map (fun t => t.propagate (e.enter n.props)) := by simp
    dsimp only
    rw [he,Array.getElem?_map]
    cases n.children[i]? with
    | none => rfl
    | some child =>
      simp only [Option.map_some]
      rw [ih]
      simp [Env.enter,Option.map_map,Function.comp_def,List.append_assoc]

end LeanGtk

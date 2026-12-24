import LeanGtk.Event.Input
import LeanGtk.Tree.Node

/-!
# Keyboard shortcuts and consumption (Plan.md §4.6 H-7, §5.7)

Search the active scopes from innermost to outermost. The caller chooses the
scope chain, including whether a modal may fall through to window bindings.
Within a scope the first enabled matching declaration wins. Conflicts include
disabled commands so changing enablement cannot hide a duplicate.
-/

namespace LeanGtk.Shortcut

variable {μ : Type}

/-- A logical key with explicit non-lock modifiers. Physical codes are for raw keys. -/
structure Chord where
  /-- The main key. ASCII letters match in upper and lower case. -/
  key : LogicalKey
  /-- Whether Shift must be held. For all four modifiers, false means that it must not be held. -/
  shift : Bool := false
  /-- Whether Control must be held. -/
  control : Bool := false
  /-- Whether Alt must be held. -/
  alt : Bool := false
  /-- Whether Meta (Command on macOS) must be held. -/
  «meta» : Bool := false
  deriving Repr, DecidableEq

/-- Fold ASCII letter case, keeping Shift independent of Caps Lock. -/
def Chord.normalized (c : Chord) : Chord :=
  match c.key with
  | .character x => {c with key := .character x.toLower}
  | _ => c

/-- Extract a chord without the keyboard lock flags. -/
def Chord.ofKey (k : KeyEvent) : Chord :=
  let m := k.modifiers
  Chord.normalized ⟨k.logical,m.shift,m.control,m.alt,m.meta⟩

/-- Window commands and commands scoped to a particular retained subtree. -/
inductive Scope where
  /-- Active wherever the focus is in the window. -/
  | window
  /-- Active while the focus is on this node or inside it. It is tried before `.window`. -/
  | subtree (id : NodeId)
  deriving Repr, DecidableEq

/-- One binding as supplied by the application for this snapshot. -/
structure Binding (μ : Type) where
  /-- The keys to press. -/
  chord : Chord
  /-- Sent when the chord is pressed. -/
  message : μ
  /-- Where the shortcut works. -/
  scope : Scope := .window
  /-- Whether it works now. A disabled shortcut still counts as a conflict. -/
  enabled : Bool := true
  /-- Whether holding the keys sends the message again and again. -/
  allowRepeat : Bool := false
  deriving Repr

/-- A conflict reports the affected scope and the canonical chord. -/
structure Address where
  scope : Scope
  chord : Chord
  deriving Repr, DecidableEq

/-- Address at which a binding participates in conflict detection and lookup. -/
def Binding.address (b : Binding μ) : Address := ⟨b.scope,b.chord.normalized⟩

/-- The current commands in declaration order with build-time diagnostics. -/
structure Table (μ : Type) where
  bindings : List (Binding μ)
  conflicts : List Address
  deriving Repr

/-- Report each ambiguous address once in first-declaration order. -/
def build (bs : List (Binding μ)) : Table μ :=
  let keys := bs.map Binding.address
  ⟨bs,keys.eraseDups.filter (fun k => keys.count k ≥ 2)⟩

/-- Exactly the addresses with two or more declarations are diagnosed. -/
theorem reported (bs : List (Binding μ)) (a : Address) :
    a ∈ (build bs).conflicts ↔ (bs.map Binding.address).count a ≥ 2 := by
  simp only [build,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => List.count_pos_iff.mp (by omega)

/-- Key releases never activate a command. Auto-repeat requires explicit opt-in. -/
def accepts (k : KeyEvent) (s : Scope) (b : Binding μ) : Bool :=
  k.down && b.enabled && (!k.repeat || b.allowRepeat) && b.address == ⟨s,Chord.ofKey k⟩

/-- First eligible binding per scope, including deterministic fallback on conflicts. -/
def lookup (t : Table μ) (k : KeyEvent) (s : Scope) : Option (Binding μ) :=
  t.bindings.find? (accepts k s)

/-- Resolve a key against only the supplied active scopes. -/
def resolve (t : Table μ) (scopes : List Scope) (k : KeyEvent) : Option (Binding μ) :=
  scopes.findSome? (lookup t k)

/-- A winning binding has no eligible predecessor in its scope or any earlier scope. -/
theorem first (t : Table μ) (scopes : List Scope) (k : KeyEvent) (b : Binding μ) :
    resolve t scopes k = some b ↔
      ∃ pre s post, scopes = pre ++ s :: post ∧
        (accepts k s b ∧ ∃ xs ys, t.bindings = xs ++ b :: ys ∧
          ∀ x ∈ xs, !(accepts k s x)) ∧
        ∀ earlier ∈ pre, lookup t k earlier = none := by
  simp only [resolve,List.findSome?_eq_some_iff,lookup,List.find?_eq_some_iff_append]

/-- A key may be consumed without emitting an application message. -/
inductive Consumer where
  | text
  | shortcut (scope : Scope)
  | widget
  deriving Repr, DecidableEq

/-- A single dispatch result for the runtime. -/
structure Delivery (μ : Type) where
  consumer : Consumer
  message : Option μ
  deriving Repr, DecidableEq

/-- Outer none declines. Inner none consumes silently, e.g. during composition. -/
abbrev Handler (μ : Type) := KeyEvent → Option (Option μ)

/-- Text input gets first refusal. Lookup and widget handling run only on a miss. -/
def route (t : Table μ) (scopes : List Scope) (text widget : Handler μ)
    (k : KeyEvent) : Option (Delivery μ) :=
  match text k with
  | some msg => some ⟨.text,msg⟩
  | none =>
    match resolve t scopes k with
    | some b => some ⟨.shortcut b.scope,some b.message⟩
    | none => (widget k).map (Delivery.mk .widget)

/-- Route real keyboard input, excluding synthetic transitions and other channels. -/
def routeEvent (t : Table μ) (scopes : List Scope) (text widget : Handler μ)
    (e : Event) : Option (Delivery μ) :=
  match e.raw with
  | .key k => if e.synthetic then none else route t scopes text widget k
  | _ => none

end LeanGtk.Shortcut

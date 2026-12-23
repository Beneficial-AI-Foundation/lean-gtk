import LeanGtk.Layout.Fast.Session
import LeanGtk.Tree.ToLayout

/-! # Placement sessions for a measured tree (Plan.md §4.5 L-5, §8.4 P-3, S7)

Prepare a retained tree once with Retained.toLayout. Start a fresh session
when the measured tree changes. For each resize compare the current result
with reference on that same tree and request. The two most recently used
distinct placements include all attached text, geometry and diagnostics.
-/

namespace LeanGtk.LayoutSession

variable {μ : Type} {lim : Limits}

/-- Reference arm for a measured placement trial. -/
def reference (t : MeasuredTree μ lim) (q : Request) : Result (LayoutResult μ lim) :=
  t.place q.constraints q.origin q.clip

/-- The attachment and identity checks of MeasuredTree.place for a supplied pass. -/
def finish (t : MeasuredTree μ lim) (q : Request) (pass : LayoutPass) :
    Result (LayoutResult μ lim) := do
  let root ← t.attach pass.box (t.displace q.origin) q.clip
  if !root.matchesTree t.source then throw (.invalidArgument "layout changed identity order")
  return ⟨root,pass,q.constraints⟩

/-- One full placement or its exact error. -/
structure Entry (μ : Type) (lim : Limits) where
  request : Request
  result : Result (LayoutResult μ lim)

/-- Placement state tied to one measured tree. None in childHits means
the complete placement was reused without a parent or child layout call.
Some records actual hits in input order, including the empty array for a leaf. -/
structure Session (t : MeasuredTree μ lim) (capacity : Nat) where
  core : Core t.layoutEnv capacity
  current : Entry μ lim
  previous : Option (Entry μ lim)
  childHits : Option (Array Bool)

variable {t : MeasuredTree μ lim} {capacity : Nat}

/-- A placement miss retains child allocation histories but reattaches
all absolute positions and reruns the identity check. -/
def placeMiss (t : MeasuredTree μ lim) (core : Core t.layoutEnv capacity)
    (previous : Option (Entry μ lim)) (q : Request) : Session t capacity :=
  let (next,pass,hits) := core.resize q.constraints
  ⟨next,⟨q,finish t q pass⟩,previous,some hits⟩

/-- Install the first placement from a cold set of child boundaries. -/
def start (t : MeasuredTree μ lim) (capacity : Nat) (q : Request) : Session t capacity :=
  placeMiss t (.start t.node t.layoutEnv capacity) none q

/-- Update the two most recent placements. On a hit keep the child
caches untouched, including their proposal order. -/
def Session.resize (s : Session t capacity) (q : Request) : Session t capacity :=
  if s.current.request = q then {s with childHits := none} else
  match s.previous with
  | some e =>
    if e.request = q then ⟨s.core,e,some s.current,none⟩
    else placeMiss t s.core (some s.current) q
  | none => placeMiss t s.core (some s.current) q

/-- Coherence of the underlying child boundaries and both placements. -/
def Session.Valid (s : Session t capacity) : Prop :=
  s.core.node = t.node ∧
    s.current.result = reference t s.current.request ∧
    ∀ e, s.previous = some e → e.result = reference t e.request

end LeanGtk.LayoutSession

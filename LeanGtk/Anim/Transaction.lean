import LeanGtk.Anim.ReduceMotion

/-!
# Animatable presentation attributes (Plan.md §4.8 A-6, §5.6)

A matched owner has a transaction even when its target did not change.
Presentation can continue such a track, start or replace an animated change,
or cancel a prior track for an unanimated change.
-/

namespace LeanGtk.Anim

/-- Independent channels of a retained node, in stable declaration order. -/
inductive Attribute where
  | frame | textOrigin | opacity | foreground | background
  deriving DecidableEq, Repr

/-- Absolute layout coordinates, group opacity and resolved premultiplied colors. -/
structure Attributes where
  frame : Rect
  textOrigin : Point
  opacity : UInt8
  foreground : Rgba
  background : Rgba
  deriving DecidableEq, Repr

/-- A typed value at a particular channel. -/
def Attribute.Value : Attribute → Type
  | .frame => Rect
  | .textOrigin => Point
  | .opacity => UInt8
  | .foreground | .background => Rgba

/-- Read the corresponding field without a dynamic type cast. -/
def Attributes.get (x : Attributes) : (k : Attribute) → k.Value
  | .frame => x.frame
  | .textOrigin => x.textOrigin
  | .opacity => x.opacity
  | .foreground => x.foreground
  | .background => x.background

instance (k : Attribute) : DecidableEq k.Value := by
  cases k <;> simp only [Attribute.Value] <;> infer_instance

/-- A pair of model targets with the winning request and destination preference.
Targets are independent of any in-flight presented sample. -/
structure Transaction where
  before : Attributes
  after : Attributes
  request : Option Animation
  reduceMotion : Bool
  deriving DecidableEq, Repr

namespace Transaction

/-- Use before and after each accepted message whenever available. If several
updates share a single before/after pair, the last explicit request wins.
A plain update carries no request and does not cancel an earlier one. -/
def latest {μ : Type} (accepted : List (μ × Option Animation)) : Option Animation :=
  accepted.foldl (fun prev item => item.2 <|> prev) none

/-- A changed target without a request must jump to the new value. An unchanged
target can continue an existing track even when no request was supplied. -/
def changed (t : Transaction) (k : Attribute) : Bool :=
  decide (t.before.get k ≠ t.after.get k)

/-- The selected descriptor for this change, including immediate requests. -/
def animation (t : Transaction) (k : Attribute) : Option Animation :=
  if t.changed k then t.request.map (ReduceMotion.resolve t.reduceMotion) else none

/-- Exactly the channels that receive a request. -/
def channels (t : Transaction) : List Attribute :=
  [.frame,.textOrigin,.opacity,.foreground,.background].filter (fun k => (t.animation k).isSome)

/-- A selected channel has different typed values and an applicable request. -/
theorem animation_iff (t : Transaction) (k : Attribute) (a : Animation) :
    t.animation k = some a ↔ t.before.get k ≠ t.after.get k ∧
      ∃ b, t.request = some b ∧ ReduceMotion.resolve t.reduceMotion b = a := by
  simp [animation,changed,Option.map_eq_some_iff]

/-- Channel enumeration includes all and only the requested differences. -/
theorem mem_channels (t : Transaction) (k : Attribute) :
    k ∈ t.channels ↔ t.before.get k ≠ t.after.get k ∧ t.request.isSome := by
  have all : k ∈ ([.frame,.textOrigin,.opacity,.foreground,.background] : List Attribute) := by
    cases k <;> simp
  simp only [channels,List.mem_filter,all,true_and,animation,changed]
  by_cases h : t.before.get k ≠ t.after.get k <;> simp [h]

end Transaction
end LeanGtk.Anim

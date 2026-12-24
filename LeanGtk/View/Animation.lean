import LeanGtk.Tree.Reconcile
import LeanGtk.View.Map

/-! # Declarative animation requests (Plan.md §4.8 A-6, §5.2, §5.6)

The message delivered to update keeps its original type. The tap handler
and its explicit request travel on the same declaration, so even two buttons
sending identical messages can request different animations. Implicit
triggers belong to the declaration's subtree and survive message mapping.
-/

namespace LeanGtk

/-- An explicit transaction attached to a typed action before view construction. -/
structure AnimatedAction (μ : Type) where
  /-- How to animate the changes that the message causes. -/
  animation : Animation
  /-- The message to send. -/
  message : μ

/-- Request an animation when this action is accepted. -/
def withAnimation {μ : Type} (animation : Animation) (message : μ) : AnimatedAction μ :=
  ⟨animation,message⟩

/-- Extract a typed message and its optional tap transaction. The action
determines the emitted message type even in an unannotated view. -/
class TapAction (α : Type) (μ : outParam Type) where
  message : α → μ
  animation : α → Option Animation

-- Defaulting to the ordinary action lets expected message types guide
-- constructor notation and unannotated update lambdas.
@[default_instance] instance (priority := low) {μ : Type} : TapAction μ μ where
  message := id
  animation _ := none

instance {μ : Type} : TapAction (AnimatedAction μ) μ where
  message := AnimatedAction.message
  animation a := some a.animation

/-- Install both parts together. Replacing an animated action with a plain
one clears the old request even when the new message happens to be equal. -/
def Node.withTap {α μ : Type} [TapAction α μ] (n : Node μ) (action : α) : Node μ :=
  { n with handlers := {n.handlers with onTap := some (TapAction.message action)}
           props := {n.props with tapAnimation := TapAction.animation action} }

/-- A plain tap has the original handler semantics and no transaction. -/
@[simp] theorem Node.withTap_plain {μ : Type} (n : Node μ) (action : μ) :
    n.withTap action = {n with handlers := {n.handlers with onTap := some action}
                               props := {n.props with tapAnimation := none}} := rfl

/-- Append an implicit scope without changing identity. Repeated modifiers
remain distinct and are ordered from inner to outer. -/
def ViewM.animation {μ α : Type} [Storable α] (v : ViewM μ PUnit) (a : Animation)
    (value : α) : View μ :=
  v.mapNodes fun n =>
    let triggers := n.props.animations.push ⟨a,Storable.encode value⟩
    {n with props := {n.props with animations := triggers}}

/-- A change in the animation descriptor alone cannot trigger implicit
animation. Compare slots only after matching their owning node identities. -/
def AnimationTrigger.changed (old current : AnimationTrigger) : Bool :=
  old.value != current.value

/-- For a fixed storable type the trigger detects exactly changes of value. -/
theorem AnimationTrigger.changed_iff {α : Type} [Storable α] (a b : Animation) (x y : α) :
    changed ⟨a,Storable.encode x⟩ ⟨b,Storable.encode y⟩ = true ↔ x ≠ y := by
  simp only [changed,bne_iff_ne]
  constructor
  · exact fun h e => h (congrArg Storable.encode e)
  · intro h e
    have := congrArg (Storable.decode (α := α)) e
    simp at this
    exact h this

/-- Mapping replaces only the message, preserving both animation channels. -/
theorem Node.mapMessages_animation {μ ν : Type} (n : Node μ) (f : μ → ν) :
    (n.mapMessages f).props.tapAnimation = n.props.tapAnimation ∧
    (n.mapMessages f).props.animations = n.props.animations ∧
    (n.mapMessages f).handlers.onTap = n.handlers.onTap.map f := by
  rw [Node.mapMessages_eq]
  exact ⟨rfl,rfl,rfl⟩

/-- At any reconciled subtree the current message and animation metadata
replace the old declaration, regardless of the sibling matching policy. -/
theorem Reconcile.atPath_animation {μ : Type} (resolve : Resolver μ) (old : Option (Retained μ))
    (n : Node μ) (p : IdPath) :
    let r := atPath resolve old n p
    r.props.tapAnimation = n.props.tapAnimation ∧ r.props.animations = n.props.animations ∧
      r.handlers.onTap = n.handlers.onTap := by
  rw [atPath]
  exact ⟨rfl,rfl,rfl⟩

end LeanGtk

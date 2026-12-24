import LeanGtk.App.Route
import LeanGtk.View.Theme

/-! # Shared widget interaction state (Plan.md §4.9 X-4, §5.5)

Read state from the same presentation and routing snapshot used by the
painter. No widget-local copy of hover, grab or focus survives a rebuild.
-/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-- Interaction flags of this presentation node, including inherited disablement. -/
def LaidOut.controlState (t : LaidOut μ lim) (route : Route.State μ lim α) : ControlState :=
  (ControlInput.ofRoute route).resolve t.id t.style.disabled

/-- Palette chosen by the built-in button painter before explicit color overrides. -/
def LaidOut.buttonColors (t : LaidOut μ lim) (route : Route.State μ lim α) :
    Result ButtonColors := do
  return (t.controlState route).colors (← t.env.theme) t.style.buttonStyle t.style.tint

/-- Inherited disablement masks all transient flags, even before grab repair. -/
theorem LaidOut.control_disabled (t : LaidOut μ lim) (route : Route.State μ lim α)
    (disabled : t.style.disabled = true) : t.controlState route = {disabled := true} := by
  simp [controlState,ControlInput.resolve,disabled]

/-- Enabled widgets consult the actual focus scope owner. -/
theorem LaidOut.control_focused (t : LaidOut μ lim) (route : Route.State μ lim α) :
    (t.controlState route).focused ↔ t.style.disabled = false ∧ route.focus = some t.id := by
  cases hd : t.style.disabled <;> simp [controlState,ControlInput.resolve,ControlInput.ofRoute,hd]

/-- A pointer press must still hover its original recipient. A keyboard
press must still own focus. Either is suppressed on a disabled widget. -/
theorem LaidOut.control_pressed (t : LaidOut μ lim) (route : Route.State μ lim α) :
    (t.controlState route).pressed ↔ t.style.disabled = false ∧
      ((route.grab.map (·.recipient.target.id) = some t.id ∧
        route.hover.map (·.target.id) = some t.id) ∨
       (route.focus = some t.id ∧ route.keyboard.map Prod.fst = some t.id)) := by
  cases hd : t.style.disabled
  · simp only [controlState,ControlInput.resolve,ControlInput.ofRoute,hd,
      Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,true_and]
    split
    · rename_i same
      rw [same,and_self]
    · grind
  · simp [controlState,ControlInput.resolve,hd]

/-- Without a pointer grab, only the key that activated the focused widget can show a press. -/
theorem LaidOut.control_released (t : LaidOut μ lim) (route : Route.State μ lim α)
    (free : route.grab = none) (h : (t.controlState route).pressed) :
    route.focus = some t.id ∧ ∃ key, route.keyboard = some (t.id,key) := by
  obtain ⟨_,⟨held,_⟩ | ⟨focus,key⟩⟩ := (t.control_pressed route).mp h
  · simp [free] at held
  · obtain ⟨⟨id,code⟩,found,rfl⟩ := Option.map_eq_some_iff.mp key
    exact ⟨focus,code,found⟩

/-- Without a grab and without an activating key nothing is drawn as pressed. -/
theorem LaidOut.control_idle (t : LaidOut μ lim) (route : Route.State μ lim α)
    (free : route.grab = none) (keys : route.keyboard = none) :
    (t.controlState route).pressed = false := by
  cases h : (t.controlState route).pressed
  · rfl
  · obtain ⟨_,_,held⟩ := t.control_released route free h
    simp [keys] at held

end LeanGtk

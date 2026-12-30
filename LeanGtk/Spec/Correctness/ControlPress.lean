import LeanGtk.App.ControlState

/-! # No control stays visually pressed (Plan.md §4.6 H-4)

`ControlInput.ofRoute` and `ControlInput.resolve` are the functions with which the runtime and
the painter compute the flags of a control. The statements are about these flags. That the
runtime paints again when they change is tested, not stated here.
-/

namespace LeanGtk.Spec

open Route

/-- The flags that the painter gives a node for this routing state. -/
abbrev Parts.drawn {μ α : Type} {lim : Limits} (s : State μ lim α) (t : LaidOut μ lim) :
    ControlState :=
  (ControlInput.ofRoute s).resolve t.id t.style.disabled

/-- PRIMARY SPEC
A control is drawn as pressed exactly while it is enabled and one of two presses is still going
on: the pointer grab belongs to it and the pointer is over it, or it has the keyboard focus and
the key that activated it is recorded as down. A disabled control is drawn as neither pressed,
hovered nor focused (H-4). -/
def control_pressed_while_held : Prop :=
  ∀ (μ α : Type) (lim : Limits) (s : State μ lim α) (t : LaidOut μ lim),
    ((Parts.drawn s t).pressed ↔ t.style.disabled = false ∧
      ((s.grab.map (·.recipient.target.id) = some t.id ∧
          s.hover.map (·.target.id) = some t.id) ∨
        (s.focus = some t.id ∧ s.keyboard.map Prod.fst = some t.id))) ∧
    (t.style.disabled = true → Parts.drawn s t = {disabled := true})

/-- PRIMARY SPEC
Every press comes to an end on the screen. After the button that holds a control is let go,
after a new frame in which the held control is gone, hidden or disabled, and after the pointing
device that holds it disappears, no control is drawn as pressed by the pointer; only the focused
control can still be, by a key. After a key is let go,
no control is drawn as pressed by that key. After the window loses the keyboard focus or its
input, and after it is closed, no control is drawn as pressed at all (H-4). -/
def control_press_ends : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
      (t : LaidOut μ lim),
    let byKey := fun (out : State μ lim α) =>
      out.focus = some t.id ∧ ∃ key, out.keyboard = some (t.id,key)
    (∀ (p : PointerEvent) (h : Grab.Held μ lim), s.root.isSome → s.grab = some h →
      p.action = .up h.button → h.button ∈ s.stream.held →
      let out := (native cfg s now (.pointer p)).state
      (Parts.drawn out t).pressed → byKey out) ∧
    (∀ (root : LaidOut μ lim) (fresh : Bool),
      let session := (Lifecycle.step s.session (some root.source)).1
      (Grab.repair { root, session, accept := cfg.accept } s.grab).state = none →
      let out := (present cfg s now root fresh).state
      (Parts.drawn out t).pressed → byKey out) ∧
    (s.root.isSome → (∀ h, s.grab = some h → h.button ∈ s.stream.held) →
      let out := (cancelPointer cfg s now).state
      (Parts.drawn out t).pressed → byKey out) ∧
    (∀ k : KeyEvent, k.down = false →
      let out := (native cfg s now (.key k)).state
      (Parts.drawn out t).pressed →
        out.grab.map (·.recipient.target.id) = some t.id ∨
        ∃ key, key ≠ k.physical ∧ out.keyboard = some (t.id,key)) ∧
    (∀ raw : RawEvent, raw.resets = true →
      (Parts.drawn (native cfg s now raw).state t).pressed = false) ∧
    (Parts.drawn (Route.close cfg s).state t).pressed = false

end LeanGtk.Spec

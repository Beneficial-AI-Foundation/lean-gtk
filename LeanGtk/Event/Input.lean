import LeanGtk.Event.Keys
import LeanGtk.Core.Geom
import LeanGtk.Core.Magnify
import LeanGtk.Core.Limits

/-! # Device-independent input (Plan.md §3.3, §4.6 H-3, H-7, H-10)

A raw event is a decoded value, before stream repair. The runtime supplies time
from its own clock. No peer timestamp becomes an activation timestamp.
-/

namespace LeanGtk

/-- Per-window pointer transitions. Each backend supplies a stable byte per button. -/
inductive PointerAction where
  /-- The pointer came into the window. -/
  | enter
  /-- The pointer left the window. -/
  | leave
  /-- The pointer moved. -/
  | move
  /-- A button was pressed. 1 is the primary, 2 the middle and 3 the secondary button. -/
  | down (button : UInt8)
  /-- A button was released. -/
  | up (button : UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Pointer coordinates use signed logical lengths, including outside during a grab. -/
structure PointerEvent where
  /-- What happened. -/
  action : PointerAction
  /-- Where, in logical pixels from the top left corner of the content. Outside the window it can be
  negative. -/
  position : Point
  /-- The modifier keys at that moment. -/
  modifiers : Modifiers := {}
  /-- Optional wrapping device timestamp for measuring pointer gestures.
  It is untrusted and must never supply the runtime or activation clock. -/
  gestureTimeMs : Option UInt32 := none
  deriving DecidableEq, Repr, Inhabited

/-- Scroll displacement and the pointer position to hit-test. -/
structure ScrollEvent where
  /-- Where the pointer is, in logical pixels from the top left corner of the content. -/
  position : Point
  /-- How far to scroll, in logical pixels. Positive values go right and down in the content. One
  step of a wheel is 48 on X11. -/
  delta : Point
  /-- The modifier keys at that moment. -/
  modifiers : Modifiers := {}
  /-- The device reports fine distances, as a touchpad does. False for the steps of a wheel on
  X11. -/
  precise : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Committed text and a separate composition buffer with a scalar cursor. -/
inductive TextEvent where
  /-- Finished text to insert. -/
  | commit (text : String)
  /-- Unfinished text of an input method. `cursor` counts characters (Unicode scalars) from its
  start. -/
  | preedit (text : String) (cursor : Nat)
  /-- Drop the unfinished text. -/
  | cancel
  /-- Put `new` in the place of `old`, which an input method wrote a moment ago, as the accent menu of
  a held key does on macOS. It is carried out only if `old` stands directly before the caret, nothing
  is selected and there is no unfinished text. Otherwise nothing changes, and `new` is not inserted
  either. A secure field ignores it. `TextBuffer.exchange` has the exact conditions. -/
  | replace (old new : String)
  deriving DecidableEq, Repr, Inhabited

/-- The most characters (Unicode scalars) that a `TextEvent.replace` can take away. -/
def TextEvent.replaceable : Nat := 16

/-- Whether this event exchanges text that is already there. -/
def TextEvent.replaces : TextEvent → Bool
  | .replace .. => true
  | _ => false

/-- Window lifecycle, focus, exposure and geometry notifications. -/
inductive WindowEvent where
  /-- The window got (`true`) or lost the keyboard focus. -/
  | focus (active : Bool)
  /-- The window became visible. -/
  | mapped
  /-- The window was hidden, for example minimized. -/
  | unmapped
  /-- The connection to the display server ended. The program ends as well. -/
  | disconnected
  /-- The user asked to close the window. Without a `Sub.windowEvents` subscription it closes. -/
  | closeRequested
  /-- The window is gone. -/
  | closed
  /-- The content has this new size, in logical pixels. -/
  | resized (size : Size)
  /-- The window's pixels were lost and must be drawn again. The runtime does that by itself. -/
  | expose
  deriving DecidableEq, Repr, Inhabited

/-- Stream input after backend decoding, before clamping and validation. -/
inductive RawEvent where
  /-- The pointer moved, or a button changed. -/
  | pointer (sample : PointerEvent)
  /-- A wheel or touchpad scrolled. -/
  | scroll (sample : ScrollEvent)
  /-- Two fingers pinched on a trackpad. -/
  | magnify (sample : MagnifyEvent)
  /-- A key was pressed or released. -/
  | key (sample : KeyEvent)
  /-- Text from the keyboard or an input method. -/
  | text (sample : TextEvent)
  /-- A change of the window itself. -/
  | window (sample : WindowEvent)
  deriving DecidableEq, Repr, Inhabited

/-- Keep cancellation releases distinct from physical input for handlers and activation. -/
structure Event where
  /-- The event, with coordinates and sizes limited to the allowed range. -/
  raw : RawEvent
  /-- Made by the runtime to complete the stream, for example the release of a button when the focus
  is lost. It never counts as a user action. -/
  synthetic : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The event of a pinch inside an input event. -/
def Event.magnify? (e : Event) : Option MagnifyEvent :=
  match e.raw with
  | .magnify m => some m
  | _ => none

namespace RawEvent

/-- Barriers at which the backend can no longer be relied on to deliver a release. -/
def resets : RawEvent → Bool
  | .window (.focus false) | .window .unmapped | .window .disconnected
  | .window .closed => true
  | _ => false

private def side (lim : Limits) : Int := (lim.side : Int) * 64

private def bound (lim : Limits) (x : Len) : Len :=
  ⟨max (-(side lim)) (min (side lim) x.units)⟩

private def point (lim : Limits) (p : Point) : Point := ⟨bound lim p.x, bound lim p.y⟩

private def extent (lim : Limits) (x : Len) : Len :=
  ⟨max 0 (min (side lim) x.units)⟩

/-- Clamp every coordinate, preserving the sign of off-window pointer positions
and scroll deltas. Window sizes are additionally clamped at zero. The change of a pinch is limited by
`MagnifyEvent.bounded`. -/
def clamp (lim : Limits) : RawEvent → RawEvent
  | .pointer p => .pointer { p with position := point lim p.position }
  | .scroll p => .scroll { p with position := point lim p.position, delta := point lim p.delta }
  | .magnify p => .magnify { p.bounded with position := point lim p.position }
  | .window (.resized s) => .window (.resized ⟨extent lim s.w, extent lim s.h⟩)
  | e => e

/-- Bounds on a signed logical position, in 1/64 pixel units. -/
def PositionInRange (lim : Limits) (p : Point) : Prop :=
  -(side lim) ≤ p.x.units ∧ p.x.units ≤ side lim ∧
  -(side lim) ≤ p.y.units ∧ p.y.units ≤ side lim

/-- Every coordinate and size is within its configured range (H-3). -/
def InRange (lim : Limits) : RawEvent → Prop
  | .pointer p => PositionInRange lim p.position
  | .scroll p => PositionInRange lim p.position ∧ PositionInRange lim p.delta
  | .magnify p => PositionInRange lim p.position ∧ p.InRange
  | .window (.resized s) =>
    0 ≤ s.w.units ∧ s.w.units ≤ side lim ∧ 0 ≤ s.h.units ∧ s.h.units ≤ side lim
  | _ => True

private theorem point_ok (lim : Limits) (p : Point) : PositionInRange lim (point lim p) := by
  simp only [PositionInRange, point, bound, side]; omega

/-- Coordinate saturation works even with a zero size limit. -/
theorem clamp_ok (lim : Limits) (e : RawEvent) : InRange lim (e.clamp lim) := by
  cases e with
  | pointer p => exact point_ok _ _
  | scroll p => exact ⟨point_ok _ _, point_ok _ _⟩
  | magnify p => exact ⟨point_ok _ _, p.bounded_ok⟩
  | window w =>
    cases w <;> try exact True.intro
    simp only [clamp, InRange, extent, side]; omega
  | _ => exact True.intro

/-- Clamping a second time changes nothing, for pointer samples. -/
theorem clamp_pointer (lim : Limits) (p : PointerEvent) :
    ((RawEvent.pointer p).clamp lim).clamp lim = (RawEvent.pointer p).clamp lim := by
  have side : 0 ≤ side lim := by simp only [RawEvent.side]; omega
  have twice (x : Len) : bound lim (bound lim x) = bound lim x :=
    congrArg Len.mk (by simp only [bound]; omega)
  simp only [clamp,point,twice]

end RawEvent
end LeanGtk

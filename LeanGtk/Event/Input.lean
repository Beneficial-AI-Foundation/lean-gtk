import LeanGtk.Event.Keys
import LeanGtk.Core.Geom
import LeanGtk.Core.Limits

/-! # Device-independent input (Plan.md §3.3, §4.6 H-3, H-7, H-10)

A raw event is a decoded value, before stream repair. The runtime supplies time
from its own clock. No peer timestamp becomes an activation timestamp.
-/

namespace LeanGtk

/-- Per-window pointer transitions. Each backend supplies a stable byte per button. -/
inductive PointerAction where
  | enter | leave | move
  | down (button : UInt8)
  | up (button : UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Pointer coordinates use signed logical lengths, including outside during a grab. -/
structure PointerEvent where
  action : PointerAction
  position : Point
  modifiers : Modifiers := {}
  /-- Optional wrapping device timestamp for measuring pointer gestures.
  It is untrusted and must never supply the runtime or activation clock. -/
  gestureTimeMs : Option UInt32 := none
  deriving DecidableEq, Repr, Inhabited

/-- Scroll displacement and the pointer position to hit-test. -/
structure ScrollEvent where
  position : Point
  delta : Point
  modifiers : Modifiers := {}
  precise : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Committed text and a separate composition buffer with a scalar cursor. -/
inductive TextEvent where
  | commit (text : String)
  | preedit (text : String) (cursor : Nat)
  | cancel
  deriving DecidableEq, Repr, Inhabited

/-- Window lifecycle, focus, exposure and geometry notifications. -/
inductive WindowEvent where
  | focus (active : Bool)
  | mapped | unmapped | disconnected | closeRequested | closed
  | resized (size : Size)
  | expose
  deriving DecidableEq, Repr, Inhabited

/-- Stream input after backend decoding, before clamping and validation. -/
inductive RawEvent where
  | pointer (sample : PointerEvent)
  | scroll (sample : ScrollEvent)
  | key (sample : KeyEvent)
  | text (sample : TextEvent)
  | window (sample : WindowEvent)
  deriving DecidableEq, Repr, Inhabited

/-- Keep cancellation releases distinct from physical input for handlers and activation. -/
structure Event where
  raw : RawEvent
  synthetic : Bool := false
  deriving DecidableEq, Repr, Inhabited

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
and scroll deltas. Window sizes are additionally clamped at zero. -/
def clamp (lim : Limits) : RawEvent → RawEvent
  | .pointer p => .pointer { p with position := point lim p.position }
  | .scroll p => .scroll { p with position := point lim p.position, delta := point lim p.delta }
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

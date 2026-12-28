import LeanGtk.Core.Geom

/-!
# The pinch gesture of a trackpad (Plan.md §3.7, §4.6 H-3/H-4; issue #45)

One event of a pinch: a phase, a place and the change of the magnification since the last event. The
change is a ratio in fixed point, a signed count of 1/65536. An item shown at scale `s` is afterwards
shown at `s * (1 + change / 65536)`. This is the meaning of `magnification` of an `NSEvent`, which a
backend sends times 65536.

The number comes from the system. `MagnifyEvent.bounded` is the one place that limits it: to -32768,
which halves the scale, and to 65536, which doubles it. So a factor is always positive, whatever the
system says. The factors of a gesture multiply, so two changes do not add up to one. The macOS loop
may merge changes that waited together into the one with their product (`Mac.Merge`).
-/

namespace LeanGtk

/-- Where an event stands in its pinch gesture. -/
inductive MagnifyPhase where
  /-- The gesture starts. The view is chosen now and gets all of its events. -/
  | began
  /-- The fingers moved. -/
  | changed
  /-- The gesture is over. -/
  | ended
  /-- The gesture was broken off, by the system or by the runtime. No more events follow, as after
  `ended`. -/
  | cancelled
  deriving DecidableEq, Repr, Inhabited

/-- No event of the same gesture follows. -/
def MagnifyPhase.last : MagnifyPhase → Bool
  | .ended | .cancelled => true
  | .began | .changed => false

/-- One event of a pinch. In `RawEvent.magnify` the place counts from the top left corner of the
content of the window. A view with `.onMagnify` gets it relative to its own top left corner. -/
structure MagnifyEvent where
  /-- Where in the gesture this event stands. -/
  phase : MagnifyPhase
  /-- Where the mouse pointer is, in logical pixels. -/
  position : Point
  /-- Change of the magnification since the last event, in 1/65536. Positive makes larger. It can
  come with `began` and `ended` too. -/
  change : Int := 0
  deriving DecidableEq, Repr, Inhabited

namespace MagnifyEvent

/-- The smallest change of one event. It halves the scale. -/
def least : Int := -32768

/-- The largest change of one event. It doubles the scale. -/
def most : Int := 65536

/-- Limit the change to `least` and `most`. A cancellation changes nothing. -/
def bounded (e : MagnifyEvent) : MagnifyEvent :=
  {e with change := if e.phase = .cancelled then 0 else max least (min most e.change)}

/-- The change is within its limits, and there is none in a cancellation. -/
def InRange (e : MagnifyEvent) : Prop :=
  least ≤ e.change ∧ e.change ≤ most ∧ (e.phase = .cancelled → e.change = 0)

instance (e : MagnifyEvent) : Decidable e.InRange := by unfold InRange; infer_instance

/-- Every number becomes a permitted one. -/
theorem bounded_ok (e : MagnifyEvent) : e.bounded.InRange := by
  simp only [InRange,bounded,least,most]
  split <;> simp_all <;> omega

/-- A permitted change stays as it is. -/
theorem bounded_same (e : MagnifyEvent) (h : e.InRange) : e.bounded = e := by
  obtain ⟨phase,position,change⟩ := e
  simp only [InRange,bounded,least,most] at h ⊢
  congr 1
  split
  · exact (h.2.2 (by assumption)).symm
  · omega

/-- What to multiply a scale by: 1 for no change. -/
def factor (e : MagnifyEvent) : Rat := 1 + (e.change : Rat) / 65536

/-- A single event makes nothing larger than twice or smaller than half its size. -/
theorem factor_bounds (e : MagnifyEvent) (h : e.InRange) : 1/2 ≤ e.factor ∧ e.factor ≤ 2 := by
  obtain ⟨lo,hi,_⟩ := h
  have lo := Rat.intCast_le_intCast.mpr lo
  have hi := Rat.intCast_le_intCast.mpr hi
  simp only [least,most,factor] at *
  constructor <;> grind

/-- The scale after this event, between `low` and `high`. It is rounded to a multiple of 1/1048576:
a product of many factors would otherwise be a fraction that grows with every event. -/
def zoom (e : MagnifyEvent) (scale low high : Rat) : Rat :=
  if e.change = 0 then scale
  else max low (min high ((roundHalf (scale * e.factor * 1048576) : Rat) / 1048576))

/-- An event without a change keeps the exact scale. -/
theorem zoom_same (e : MagnifyEvent) (scale low high : Rat) (h : e.change = 0) :
    e.zoom scale low high = scale := by simp [zoom,h]

/-- A scale within the limits stays within them, whatever the event says. -/
theorem zoom_bounds (e : MagnifyEvent) (scale low high : Rat) (l : low ≤ scale) (h : scale ≤ high) :
    low ≤ e.zoom scale low high ∧ e.zoom scale low high ≤ high := by
  unfold zoom
  split
  · exact ⟨l,h⟩
  · grind

/-- Away from the limits the result is the product, up to half a step of the rounding. -/
theorem zoom_near (e : MagnifyEvent) (scale low high : Rat)
    (l : low ≤ scale * e.factor - 1/2097152) (h : scale * e.factor + 1/2097152 ≤ high) :
    scale * e.factor - 1/2097152 ≤ e.zoom scale low high ∧
      e.zoom scale low high ≤ scale * e.factor + 1/2097152 := by
  unfold zoom
  split
  · rename_i zero
    simp only [factor,zero] at *
    constructor <;> grind
  · have near := (roundHalf_eq_iff (scale * e.factor * 1048576) _).mp rfl
    grind

end MagnifyEvent
end LeanGtk

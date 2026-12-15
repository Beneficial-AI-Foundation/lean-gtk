import LeanGtk.App.Activation

/-! # Pure subscriptions (Plan.md §3.3, §5.7–5.8) -/

namespace LeanGtk

/-- Monotone frame time and elapsed interval in nanoseconds. -/
structure FrameInfo where
  time : Instant
  delta : Duration
  deriving Repr, DecidableEq, Inhabited

/-- Appearance inputs supplied by a host or the headless driver. -/
structure Appearance where
  dark : Bool := false
  highContrast : Bool := false
  reduceMotion : Bool := false
  textScale : Rat := 1
  deriving Repr, DecidableEq, Inhabited

/-- A pure description of messages requested while the subscription is active. -/
inductive Sub (μ : Type) where
  | frames (f : FrameInfo → μ)
  | every (interval : Duration) (msg : μ)
  | rawKeys (f : KeyEvent → μ)
  | windowEvents (f : WindowEvent → μ)
  | appearance (f : Appearance → μ)
  | activated (f : Event → UserActivation → μ)

end LeanGtk

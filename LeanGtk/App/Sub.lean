import LeanGtk.App.Activation

/-! # Pure subscriptions (Plan.md §3.3, §5.7–5.8) -/

namespace LeanGtk

/-- The clock of `Sub.frames`. It counts only while frames run, so it is not the time of day and not
the time since the program started. -/
structure FrameInfo where
  /-- Animation time in nanoseconds: the sum of all deltas so far. It never goes back. -/
  time : Instant
  /-- Nanoseconds since the frame before. Zero on the first frame of a subscription, and at most
  `Host.Config.frameCap` (100 ms by default) after a pause. -/
  delta : Duration
  deriving Repr, DecidableEq, Inhabited

/-- Appearance inputs supplied by a host or the headless driver. -/
structure Appearance where
  /-- The desktop prefers a dark color scheme. -/
  dark : Bool := false
  /-- The desktop asks for increased contrast. -/
  highContrast : Bool := false
  /-- The desktop asks for less motion. Transitions and animations then finish at once. -/
  reduceMotion : Bool := false
  /-- Factor for all text sizes. Zero and negative values count as 1. -/
  textScale : Rat := 1
  deriving Repr, DecidableEq, Inhabited

/-- A pure description of messages requested while the subscription is active. -/
inductive Sub (μ : Type) where
  /-- Send a message for every animation frame. The program does not rest while this is in the
  list. -/
  | frames (f : FrameInfo → μ)
  /-- Send `msg` every `interval` nanoseconds, first after one whole interval. After a delay it is
  sent once, not once per missed interval. -/
  | every (interval : Duration) (msg : μ)
  /-- Send every key press and release of the focused window, also those that a control or a
  shortcut has used. -/
  | rawKeys (f : KeyEvent → μ)
  /-- Send the window events of all windows. With this subscription a window stays open on
  `.closeRequested` until the program closes it. -/
  | windowEvents (f : WindowEvent → μ)
  /-- Send the desktop's appearance settings when the host reports them. -/
  | appearance (f : Appearance → μ)
  /-- Send every key press, button press and button release by the user, with the token that
  commands such as `Cmd.openURI` need. Key repeats do not count. -/
  | activated (f : Event → UserActivation → μ)

end LeanGtk

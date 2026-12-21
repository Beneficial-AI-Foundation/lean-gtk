import LeanGtk.Event.Input
import LeanGtk.Core.Error
import Std.Data.TreeSet.Basic

/-! # Pollable physical keyboard (Plan.md §1.4 R-NES-3, §5.8)

Feed raw key subscriptions in arrival order. Process each returned edge immediately
so that a tap between two frames remains visible. Poll the resulting state when
simulating a frame. Physical codes belong to the active backend and keyboard.
-/

namespace LeanGtk

/-- Keys currently held for one window. The input queue budget bounds the
number of distinct simultaneous presses, even with missing releases. -/
structure KeyState (lim : Limits) where
  private mk ::
  private held : Std.TreeSet UInt32

namespace KeyState
variable {lim : Limits}

/-- No keys are initially pressed. -/
def empty (lim : Limits := .default) : KeyState lim := ⟨∅⟩

/-- Poll by physical code, independent of modifiers and keyboard layout. -/
def pressed (s : KeyState lim) (code : UInt32) : Bool := s.held.contains code

/-- Apply one raw sample and return its edge, preserving explicit repeat
presses and identifying repeated downs from hosts without a repeat bit.
A stray release is harmless and always clears the corresponding physical key. -/
def update (s : KeyState lim) (key : KeyEvent) : Result (KeyState lim × KeyEvent) := do
  if !key.down then
    return (⟨s.held.erase key.physical⟩, {key with «repeat» := false})
  if s.pressed key.physical then
    return (s, {key with «repeat» := true})
  lim.check .eventQueue (s.held.size + 1)
  return (⟨s.held.insert key.physical⟩, key)

/-- Feed window subscriptions too. Focus loss and other input reset barriers
invalidate held keys whose releases may now go to another window. -/
def window (s : KeyState lim) (event : WindowEvent) : KeyState lim :=
  if (RawEvent.window event).resets then empty lim else s

end KeyState
end LeanGtk

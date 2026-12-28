/-! # Key repeat, the timer, pure (Plan.md §4.10 B-6, §4.7 V-9)

A Wayland compositor sends one key down and one key up, and with `wl_keyboard.repeat_info` how fast a
held key repeats. The program makes the repeats itself. This module says when: it knows key codes and
the caller's times in nanoseconds, no text, no event and no time of the peer.

The loop asks `due` how long it may sleep, and `step` whether a repeat is due now. Both read the same
time, so a loop that wakes at `due` gets its repeat. The next one counts from `now`: a program that
stalled sends one repeat, not all that it missed. The clock may stand still or go backwards; then no
repeat comes until it reaches `due`.
-/

namespace LeanGtk.Wayland

/-- The key that repeats. -/
structure KeyRepeat.Held where
  /-- Its evdev code, as in `wl_keyboard.key`. -/
  code : UInt32
  /-- The absolute time of the next repeat, in nanoseconds. -/
  due : Nat

/-- Repeats per second before the first `repeat_info`; a keyboard older than version 4 sends none. It
is the default of the X server, so such a keyboard feels the same on both drivers. -/
def KeyRepeat.defaultRate : Nat := 25

/-- The delay in milliseconds before the first `repeat_info`: the default of the X server, too. -/
def KeyRepeat.defaultDelay : Nat := 660

/-- The highest rate, in repeats per second; a compositor that asks for more gets this one. A repeat
every 5 ms is already more than one for each frame at 144 Hz, and leaves the loop time to read the
release. -/
def KeyRepeat.highestRate : Nat := 200

/-- What the compositor asked for, and the key that repeats now. A new keyboard starts with `{}`. -/
structure KeyRepeat where
  /-- Repeats per second as the compositor sent it. 0 means that no key repeats. -/
  rate : Nat := KeyRepeat.defaultRate
  /-- Milliseconds from the press to the first repeat. -/
  delay : Nat := KeyRepeat.defaultDelay
  /-- The key that repeats, if there is one. -/
  held : Option KeyRepeat.Held := none

namespace KeyRepeat

/-- Nanoseconds from one repeat to the next. The rate is taken between 1 and `highestRate`, so this
is between 5 ms and 1 s for every number. At rate 0 no key is held and nothing asks. -/
def interval (rate : Nat) : Nat := 1000000000 / min (max rate 1) highestRate

/-- A key went down; `repeats` is what the keymap says about it. A key that repeats takes over and
starts its delay. A key that does not repeat changes nothing, so a held letter goes on when Shift is
pressed. A second press of the held key without a release, which only a bad peer sends, starts the
delay again. -/
def press (s : KeyRepeat) (now : Nat) (code : UInt32) (repeats : Bool) : KeyRepeat :=
  if repeats && s.rate != 0 then {s with held := some ⟨code,now + s.delay * 1000000⟩} else s

/-- A key went up. Only the release of the held key ends the repeat. -/
def release (s : KeyRepeat) (code : UInt32) : KeyRepeat :=
  if s.held.any (·.code == code) then {s with held := none} else s

/-- End the repeat: for `wl_keyboard.leave`, a new keymap and the loss of the keyboard. -/
def stop (s : KeyRepeat) : KeyRepeat := {s with held := none}

/-- `wl_keyboard.repeat_info`, in repeats per second and milliseconds. Rate 0 ends a repeat in
progress, and a later rate does not bring it back. Any other change leaves the time of the next repeat
as it is, so a peer that sends this often can neither hurry nor hold up a repeat; the new rate counts
from that repeat on, the new delay from the next press on. -/
def info (s : KeyRepeat) (rate delay : Nat) : KeyRepeat :=
  {rate,delay,held := if rate == 0 then none else s.held}

/-- When to wake up for the next repeat. Without a held key there is no such time. -/
def due (s : KeyRepeat) : Option Nat := s.held.map (·.due)

/-- The key to repeat at `now`, if its time has come, and the state after it. -/
def step (s : KeyRepeat) (now : Nat) : Option UInt32 × KeyRepeat :=
  match s.held with
  | none => (none,s)
  | some key =>
    if key.due ≤ now then (some key.code,{s with held := some {key with due := now + interval s.rate}})
    else (none,s)

end KeyRepeat
end LeanGtk.Wayland

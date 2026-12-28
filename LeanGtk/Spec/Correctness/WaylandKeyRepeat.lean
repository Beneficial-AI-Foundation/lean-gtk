import LeanGtk.Backend.Wayland.KeyRepeat

/-! # Key repeat on Wayland (Plan.md §4.10 B-6, §4.7 V-9)

A history is a list of what the seat and the loop did, each with the time at which the loop said so.
The times are arbitrary: nothing here assumes that they grow.
-/

namespace LeanGtk.Spec
open Wayland

namespace WaylandKeyRepeat

/-- One thing that happens to the timer. -/
inductive Act where
  /-- A key went down, and the keymap says whether it repeats. -/
  | press (code : UInt32) (repeats : Bool)
  /-- A key went up. -/
  | release (code : UInt32)
  /-- The compositor sent a rate and a delay. -/
  | info (rate delay : Nat)
  /-- The focus, the keymap or the keyboard went. -/
  | stop
  /-- The loop asked whether a repeat is due. -/
  | look

/-- What happened, the oldest first, each with its time in nanoseconds. -/
abbrev History := List (Nat × Act)

/-- The timer after one more act. -/
def act (s : KeyRepeat) : Nat × Act → KeyRepeat
  | (now,.press code repeats) => s.press now code repeats
  | (_,.release code) => s.release code
  | (_,.info rate delay) => s.info rate delay
  | (_,.stop) => s.stop
  | (now,.look) => (s.step now).2

/-- The timer of a new keyboard after a history. -/
def after (history : History) : KeyRepeat := history.foldl act {}

/-- The key that repeats when the loop asks at `now` after a history. -/
def repeated (history : History) (now : Nat) : Option UInt32 := ((after history).step now).1

/-- The rate and the delay in force: the last that the compositor sent, else the default. -/
def asked (history : History) : Nat × Nat :=
  history.foldl (fun old x => match x.2 with | .info rate delay => (rate,delay) | _ => old)
    (KeyRepeat.defaultRate,KeyRepeat.defaultDelay)

/-- Whether an act ends the repeat of this key: its release, the press of a key that repeats (the
same key starts anew), rate 0, or the loss of focus, keymap or keyboard. -/
def Ends (code : UInt32) : Act → Prop
  | .press _ repeats => repeats = true
  | .release other => other = code
  | .info rate _ => rate = 0
  | .stop => True
  | .look => False

/-- The history is `before`, then the press of `code` at `t` as a key that repeats, at a rate other
than 0, then `since`, and nothing in `since` ends the repeat. -/
def Holds (history before : History) (t : Nat) (code : UInt32) (since : History) : Prop :=
  history = before ++ (t,.press code true) :: since ∧ (asked before).1 ≠ 0 ∧
    ∀ x ∈ since, ¬ Ends code x.2

end WaylandKeyRepeat
open WaylandKeyRepeat

/-- PRIMARY SPEC
B-6. After any history, and whatever the clock did, a key repeats at a moment exactly if three things
hold. It was pressed as a key that repeats, and nothing has ended that since: not its release, no other
such key, no rate 0, no loss of focus, keymap or keyboard. The delay in force at the press has passed.
And since each earlier repeat of this press the interval in force at that repeat has passed. So
nothing repeats without a held key, after its end or before the delay, and a held key does repeat. -/
def wayland_key_repeat_exact : Prop :=
  ∀ (history : History) (now : Nat) (code : UInt32),
    repeated history now = some code ↔
      ∃ before t since, Holds history before t code since ∧
        t + (asked before).2 * 1000000 ≤ now ∧
        ∀ early u late, since = early ++ (u,.look) :: late →
          let earlier := before ++ (t,.press code true) :: early
          repeated earlier u ≠ none → u + KeyRepeat.interval (asked earlier).1 ≤ now

/-- PRIMARY SPEC
V-9. The time at which the loop wakes and the answer it then gets agree. After any history there is
such a time exactly if a key is held that repeats, so an idle program is not woken. A repeat comes at
every moment from that time on and at none before. After a repeat the next time is one interval after
now, however late the loop came, so a second question at the same moment gives nothing and a program
that stalled sends no burst. A question without a repeat changes nothing. -/
def wayland_key_repeat_wakes : Prop :=
  ∀ history : History,
    ((after history).due ≠ none ↔ ∃ before t code since, Holds history before t code since) ∧
    ∀ now,
      (repeated history now ≠ none ↔ ∃ first, (after history).due = some first ∧ first ≤ now) ∧
      (repeated history now ≠ none →
        (after (history ++ [(now,.look)])).due =
          some (now + KeyRepeat.interval (asked history).1) ∧
        repeated (history ++ [(now,.look)]) now = none) ∧
      (repeated history now = none → after (history ++ [(now,.look)]) = after history)

/-- SECONDARY SPEC
B-6. The interval is one second divided by the rate, up to 200 repeats a second. Whatever number the
compositor sends, it is at least 5 ms and at most one second. -/
def wayland_key_repeat_interval : Prop :=
  ∀ rate, 5000000 ≤ KeyRepeat.interval rate ∧ KeyRepeat.interval rate ≤ 1000000000 ∧
    (0 < rate → rate ≤ 200 → KeyRepeat.interval rate = 1000000000 / rate)

end LeanGtk.Spec

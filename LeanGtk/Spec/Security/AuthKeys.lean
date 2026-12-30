import LeanGtk.Backend.Wayland.HoldHistory

/-! # What is typed for a password prompt does not reach the program (Plan.md §4.11 C-1, C-5, §4.10 B-6)

These are extensions of C-1 and C-5: Plan.md does not have authentication. The first five statements are about the
rule itself (`Authentication.Hold`), for every finite sequence of questions, answers, events and times, in any order.
The last one says that the Wayland backend uses it, in every run and whatever the program does.

There are two beginnings. `held = false` is `initial`. With `held = true` an earlier run of the driver ended while keys
were kept away, and all of this holds from there too.

**Not said here.** That a prompt is on the screen, and that the display server gives it the keyboard. That the driver
calls `repeated` only when nothing is left to read: for the loop this is `wayland_repeat_waits`, and that `poll` tells
the truth is an assumption. That the host names the right effects as questions (`asks`); `Driver.Wayland.run` takes them
from the same `Door` that sends them. What a user types who stops for longer than `Limits.promptQuiet` in the middle
of a password. What another program gets. -/

namespace LeanGtk.Spec
open Authentication Authentication.Hold

/-- PRIMARY SPEC
A question to the authentication service keeps keys away from the program, from the moment at which it leaves the
runtime. Then no press, no repeat and no text passes. It is the same from the start on, without a question, if an
earlier run ended in that time (`held`). The only key that passes is the release of a key whose press this run got. So
the program does not learn which key was typed for the prompt, not even from its release (C-1, C-5, extension). -/
def auth_keys_kept : Prop :=
  ∀ (held : Bool) (lim : Limits) (xs : List Input),
    (start true).holding = true ∧ (start true).questions = [] ∧
    (∀ ids now, ids ≠ [] → ((start held).run lim (xs ++ [.asked ids now])).holding = true) ∧
    (((start held).run lim xs).holding = true → ∀ now e, typed e = true →
      (((start held).run lim xs).event lim now e).2 = true →
      ∃ k, e = .key k ∧ k.down = false ∧ Got held lim k.physical xs)

/-- PRIMARY SPEC
While keys are kept away the program does not see the modifiers either. Shift that is down for a password is in no event
that passes, from the pointer, the wheel or the release of a key. Two events that differ only in the modifiers, and for a
key in the character that the layout gives with them, look the same to it. That includes the press of the pointer that
ends it: each event is shown as things were before it. What comes after that press, also in the same group, has the
modifiers that are down then. Without a question nothing is changed (C-1, C-5, extension). -/
def auth_modifiers_kept : Prop :=
  ∀ (lim : Limits) (s : Hold) (now : Instant),
    (s.holding = true → ∀ e, Bare (s.shown e) ∧ ∀ f, plain e = plain f → s.shown e = s.shown f) ∧
    (s.holding = false → ∀ e, s.shown e = e) ∧
    ∀ pre e post, s.seen lim now (pre ++ e :: post) = s.seen lim now pre ++
      (s.events lim now pre).shown e :: ((s.events lim now pre).event lim now e).1.seen lim now post

/-- PRIMARY SPEC
Only the user ends it. If keys were kept away before an input and are not after it, then no question is open, and the
input is one of these two:

* A press of a button of the pointer in a window of the program.
* The notice that nothing is left to read, while a window of the program has the keyboard. Since the last key, the
  last text, the last question, the last answer and the last time that a window got the keyboard, at least
  `Limits.promptQuiet` has passed. It also has passed since the start of this run, whose clock begins at 0, if keys
  were kept away from there on. The time before the start does not count.

So neither a second question nor an answer, a withdrawal, a change of the focus or another window makes it shorter
(C-1, C-5, extension). -/
def auth_keys_end : Prop :=
  ∀ (held : Bool) (lim : Limits) (xs : List Input) (i : Input),
    ((start held).run lim xs).holding = true → ((start held).run lim (xs ++ [i])).holding = false →
    (∀ pre ids now post id, xs = pre ++ .asked ids now :: post → id ∈ ids →
      ∃ t, .answered id t ∈ post) ∧
    ((∃ now p b, i = .event now (.pointer p) ∧ p.action = .down b) ∨
      ∃ now, i = .rest now ∧ ((start held).run lim xs).focused = true ∧
        (held = true → (∀ ys, ys <+: xs → ((start held).run lim ys).holding = true) → lim.promptQuiet ≤ now) ∧
        ∀ pre x post, xs = pre ++ x :: post →
          (∀ ys, ys <+: post → ((start held).run lim (pre ++ x :: ys)).holding = true) →
          ∀ t, ((start held).run lim pre).wakes x = some t → t + lim.promptQuiet ≤ now)

/-- PRIMARY SPEC
The keyboard comes back. Take any run in which keys are kept away and every question is answered. One press of the
pointer ends it. A user without a pointer ends it by waiting: while a window has the keyboard there is a time at
which it ends, and `Limits.promptQuiet` after the last key at the latest. After either of them the next press passes
(C-1, C-5, extension). -/
def auth_keys_back : Prop :=
  ∀ (held : Bool) (lim : Limits) (xs : List Input), let s := (start held).run lim xs
    s.holding = true → s.questions = [] →
    (∀ now p b, p.action = .down b → (s.step lim (.event now (.pointer p))).holding = false) ∧
    (s.focused = true → ∃ since, s.since = some since ∧ s.due lim = some (since + lim.promptQuiet) ∧
      ∀ now, since + lim.promptQuiet ≤ now → (s.step lim (.rest now)).holding = false) ∧
    ∀ i, (s.step lim i).holding = false → ∀ now k, k.down = true → k.«repeat» = false →
      ((s.step lim i).event lim now (.key k)).2 = true

/-- PRIMARY SPEC
Nothing changes in a process in which nobody ever asked: every event passes, in every run without a question that
begins with `initial`. A run that begins with `held` is another matter, also if its own program never asks: there an earlier
run did (C-1, extension). -/
def auth_keys_unasked : Prop :=
  ∀ (lim : Limits) (xs : List Input), (∀ ids now, .asked ids now ∈ xs → ids = []) →
    ∀ now e, ((initial.run lim xs).event lim now e).2 = true

/-- SECONDARY SPEC
No key hangs. The release of a key whose press the program got passes, also while keys are kept away. This holds as
long as fewer keys are down than `Limits.eventQueue` (C-1, extension, H-3). -/
def auth_keys_released : Prop :=
  ∀ (held : Bool) (lim : Limits) (xs : List Input) (code : UInt32), Got held lim code xs →
    (∀ pre, pre <+: xs → ((start held).run lim pre).down.size < lim.eventQueue) →
    ∀ now k, k.down = false → k.physical = code → (((start held).run lim xs).event lim now (.key k)).2 = true

open Wayland.Backend Wayland.Backend.History in
/-- PRIMARY SPEC
The Wayland backend keeps this rule, in every run from its start and for every next call, whatever the program does.

* Its keys are those of a run of the rule, from the beginning that `start` was given: `initial`, or that of a run after
  one that ended too early. So the statements above hold for it.
* It keeps them away in the same turn in which a question leaves the runtime, so before the driver can send it. The
  question is open until its effect ends.
* While keys are kept away, the runtime handles no key and no text, except the release of a key that the program had
  got. That is about all events that the runtime reports as handled. They are those that its router gets.
* In that time no event that the runtime reports as handled has a modifier, of whatever kind it is. This is said for
  the whole time in which a question is open, and after it for every turn at whose start no press of the pointer waits.
  For the turn with the press see `auth_modifiers_kept`.
* In that time a key that is held gives the program no turn when it repeats (`repeated`), not even one with the time. So a letter
  that is held looks like Shift, which does not repeat. It is said for keys that are still kept away after the look at that time.
* Keys pass again only after a press of the pointer that came from the display server, or after `repeated` at a time
  that is late enough, and never while a question is open.

(C-1, C-5, extension, B-6.) -/
def wayland_keys_kept : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant),
    (∀ asks held s out, start p cfg mode startTime asks held = .ok (s,out) →
      s.asks = asks ∧ s.keys = Hold.start held ∧
      ∀ t, Reached s t → ∃ xs, t.keys = (Hold.start held).run lim xs) ∧
    ∀ (calls : List (Call μ ρ)) (s : State σ μ ε ρ lim) (last : LeanGtk.Backend.Output μ ε),
      Execution p cfg mode startTime calls (.ok (s,last)) →
      (∃ held xs, s.keys = (Hold.start held).run lim xs) ∧
      ∀ (op : Call μ ρ) (t : State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε), op.invoke s = .ok (t,out) →
        t.asks = s.asks ∧
        (∀ host ∈ out.outputs, ∀ id ∈ questions s.asks host.records,
          t.keys.holding = true ∧ id ∈ t.keys.questions) ∧
        (∀ id ∈ s.keys.questions, id ∈ t.keys.questions ∨ op.Ends id) ∧
        (s.keys.holding = true → ∀ host ∈ out.outputs, ∀ e ∈ host.events, typed e.raw = true →
          ∃ k, e.raw = .key k ∧ k.down = false ∧ s.keys.down.contains k.physical = true) ∧
        (s.keys.holding = true → (s.keys.questions ≠ [] ∨ ∀ e, s.Heard e → pressed e.raw = false) →
          ∀ host ∈ out.outputs, ∀ e ∈ host.events, Bare e.raw) ∧
        (∀ now, op = .repeated now → (s.keys.rest lim (s.time now)).holding = true → out.outputs = #[]) ∧
        (s.keys.holding = true → t.keys.holding = false → s.keys.questions = [] ∧
          ((∃ e q b, s.Heard e ∧ e.synthetic = false ∧ e.raw = .pointer q ∧ q.action = .down b) ∨
            ∃ now since, op = .repeated now ∧ s.keys.focused = true ∧ s.keys.since = some since ∧
              since + lim.promptQuiet ≤ s.time now))

end LeanGtk.Spec

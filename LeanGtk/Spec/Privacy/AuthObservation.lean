import LeanGtk.Backend.Wayland.AuthSession

/-! # What an application learns when the desktop authenticates its user (Plan.md §4.11 C-1, C-5, §4.9 X-6, review/PLAN.md §5c)

The statement compares two sessions of `Wayland.AuthSession` whose users type different credentials into the prompt of the service. It
stands beside `auth_keys_kept`, `auth_modifiers_kept` and `wayland_keys_kept`, which say what `Authentication.Hold` lets pass. -/

namespace LeanGtk.Spec
open Authentication Wayland Wayland.AuthSession

/-- PRIMARY SPEC
C-1, C-5, X-6. **A program that asks the desktop to authenticate its user learns the approved outcome, and nothing of what the user typed
for it.** **Assumed, and not proved here:** while the prompt is open, the service and the system isolate it. The compositor gives the
keyboard and the pointer to the prompt alone, the agent and polkit keep the credentials to themselves, and no other program or
channel tells them to the application.

This is about the driver for Wayland with `authentication`, as `Wayland.AuthSession` writes it down. The runtime, the rule about the keys and
the connection to the service are those that run. `auth_session_backend` says that every run of the real backend is a run of it. That the
loop around the backend brings the outcomes and the requests to the right place is code with input and output, and only tested. The
credentials are nowhere in the model. What can depend on them is what the service sends, and keys that come to the window when the prompt has gone
before the user has stopped typing.

The program is any program, also a hostile one, with any effects and any number of requests. Take two sessions from the same
launch with the same public schedule (`AuthSession.Together`). They may differ in these:

* Everything at the connection to the service: the bytes, how many and when, errors, and its beginning and end.
* Which key it is, and which text, wherever `Hold` keeps a key or a text away in both. The same for a key that is held and repeats.
* Shift, Control and the other modifiers, in every event of the pointer, the wheel and a released key, while keys are kept away.
  For a released key also the character that the layout gives with them.

Then the application observes the same in both, turn by turn: its whole state, and everything that comes out of it. And the second
half says how far the freedom goes: while keys are kept away, which is so from each request on, every press and every text may be another.

**Public**, so equal in both: when the outcome comes, which request it is for, and the outcome itself. Also the number, the times and the
kind (key or text) of the keys that come to the window after the prompt has gone, also the times at which a held one repeats, and every other input of the program.

**Not covered:**

* A pause longer than `Limits.promptQuiet` in the middle of a password after the prompt has gone, and a press of the pointer there. After
  either of them keys pass again, and the program gets what is typed then. This is a documented limit.
* The modifiers that are down when keys pass again, for example a Caps Lock that was switched on for the password. They must be equal.
* Another window of the same process that was open before the request in another thread. It has a rule of its own.
* The time that anything takes, the memory of the process, and what other programs see.
* The input and output of the driver: that it hands on every request, and that no byte of the service goes another way.

**By launch:** `held` is a run after one in the same process that ended while keys were kept away. X11, macOS and Windows, and Wayland without
`authentication`, have no service. Every request gets `unavailable` there if the host wraps its handler with `Door.elsewhere`
(`auth_adapter_elsewhere`). Without that the request goes to the handler of the host, like any other effect. -/
def auth_result_only : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (held : Bool) (time : Instant),
    let s : State σ μ ε lim := start door mode p cfg held time
    (∀ es fs, Together door mode p s s es fs → observed door mode p s es = observed door mode p s fs) ∧
    ∀ (t : State σ μ ε lim) e, t.keys.holding = true → Hold.typed e = true → (∀ k, e = .key k → k.down = true) → Kept t e

open Wayland.Backend Wayland.Backend.History in
/-- PRIMARY SPEC
C-1, C-5, B-6. **`auth_result_only` is about what runs.** Take any program and any finite run of the Wayland backend (`Execution`), with every call
that the driver can make, in any order and with any bytes. If the backend was started with the requests of this `door` as its questions, as
`Driver.Wayland.run` does with `authentication`, then one of these holds:

* The window has not appeared, and the program has not started.
* The run is recorded, and there is a run of `Wayland.AuthSession` from its start that ends with the same state of the runtime, the same last
  output, the same keys that may pass, and the same saved geometry and stamps of the display. The outputs of all turns are the same, one by one.

The last part says how the service comes in. Whatever arrives from it changes the connection and nothing else, and the application
observes nothing. An outcome that the driver takes is for the backend an ordinary input: the end of the effect that asked, with `Door.reply`.

**Not said, a documented limit:** which event stands for which bytes of the display server. There is a run of the sessions with these outputs, and two
runs of the backend are not made a pair of `AuthSession.Together` by this alone. `auth_delivery_only` says it for the events that have been decoded. For
the bytes one would have to show for the seat, the session and the whole backend, and for frames that are cut at any byte, that they use the code
of a key and the modifiers only to make events. Three things of a key that is kept away do stay in the backend:

* The serial of its press. A copy in that time sends the last one to the compositor, which had made it. It is in the bytes for the compositor and in no
  output for the program.
* The modifiers that are down, and the lock keys. The first event after that time shows them, see `auth_result_only`.
* Which key is held. Each of its repeats starts the quiet time anew, and a key like Shift does not repeat.

Nor is it said that the driver gives the backend such an input only for an outcome that it took, that it hands every request to the connection,
and at which time. That is in `Driver/Wayland.lean` and `Driver/Authentication.lean`, and tested against a mock of polkit. -/
def auth_session_backend : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ),
    (∀ (cfg : Backend.Config μ lim) (startTime time : Instant) (calls : List (Call μ ρ))
      (s : Backend.State σ μ ε ρ lim) (out : LeanGtk.Backend.Output μ ε),
      Execution p cfg mode startTime calls (.ok (s,out)) → s.asks = door.asks →
        s.runtime = none ∧ out.outputs = #[] ∨
        ∃ epoch rt last entries, Recorded p cfg mode startTime calls (s,out) epoch rt last entries ∧ s.runtime = some rt ∧
          ∃ (rc : Runtime.Config μ lim) (held : Bool) (es : List (AuthSession.Event μ ρ)),
            let first : AuthSession.State σ μ ε lim := start door mode p rc held time
            Joined (run door mode p first es) rt last (kept s) ∧
              first.last :: (observed door mode p first es).map (·.2) = entries.map (·.output)) ∧
    ∀ s : AuthSession.State σ μ ε lim,
      (∀ i, step door mode p s (.service i) = ({s with desk := s.desk.step door.config i},[])) ∧
      ∀ told desk time, s.desk.next = some (told,desk) → step door mode p s (.fetch time) =
        step door mode p {s with desk} (.turn (.input .direct (.effectDone told.effect (door.reply told))) time)

open Wayland.Backend Wayland.Backend.History in
/-- PRIMARY SPEC
C-1, C-5, B-6. **What waits for the program in the Wayland backend may be another key, and the program gets the same.** This is about the backend alone.
Take any state, with the decoded events of the display server that wait in it (`queue`), and any other list of events in their place. Let the backend
make its turns without new input, as the driver does (`pumped`). If before each turn the two lists differ only in what `Hold` hides at that
moment (`Hidden`), then after any number of turns the outputs are the same, one by one: all of `Backend.Output`, with the bytes for the compositor, the
time to wake up and the end. The two states are the same too, but for the events that still wait. Or both fail with the same error.

`Hidden` is said about the events before `Hold` has seen them. The part that the next turn takes may differ in these:

* Which key or which text it is, if `Hold` keeps it away in both.
* The modifiers of the pointer, the wheel and a released key, while keys are kept away, and the character of that key.

What comes later in the lists may be anything of the same shape, until its turn: made by the validator or not, a sample of the pointer or not. So
both have the same number of events. A letter gives a key and a text and Shift only a key, so these two are no such pair. A repeat that is kept
away is in no list: `wayland_keys_kept` says that it gives no turn, for a letter as for any other key.

**What is not trivial:** the event of each turn is given by the state, so there is no "some run" as in `auth_session_backend`. Everything else that
a turn does is in it too: the clipboard, the frames, the answers to effects that wait, the end.

**What is trivial:** both begin with the same state of the connection, of the program and of everything else. So nothing is said about what the decoder has
done with the key before.

**Not said:** that two streams of bytes with different keys lead to such a pair. They leave different states of the connection: `auth_session_backend`
names the serial for a copy, the modifiers after that time and the held key. -/
def auth_delivery_only : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Backend.State σ μ ε ρ lim) (fs : List Event),
    (∀ n a b, pumped s n = .ok a → pumped (s.withQueue fs) n = .ok b → Hidden a.1 (queue b.1)) →
      ∀ n, (pumped s n).map (fun a => (a.1.withQueue [],a.2)) =
        (pumped (s.withQueue fs) n).map (fun b => (b.1.withQueue [],b.2))

end LeanGtk.Spec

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

This is about a **model** of the driver for Wayland with `authentication` (`Wayland.AuthSession`): the runtime, the rule about the keys and
the connection to the service are those that run, and the driver around them is written down as a function. The credentials are
nowhere in the model. What can depend on them is what the service sends, and keys that come to the window when the prompt has gone
before the user has stopped typing.

The program is any program, also a hostile one, with any effects and any number of requests. Take two sessions from the same
launch with the same public schedule (`AuthSession.Together`). They may differ in these:

* Everything at the connection to the service: the bytes, how many and when, errors, and its beginning and end.
* Which key it is, and which text, wherever `Hold` keeps a key or a text away in both.
* Shift, Control and the other modifiers, in every event of the pointer, the wheel and a released key, while keys are kept away.
  For a released key also the character that the layout gives with them.

Then the application observes the same in both, turn by turn: its whole state, and everything that comes out of it. And the second
half says how far the freedom goes: while keys are kept away, which is so from each request on, every press and every text may be another.

**Public**, so equal in both: when the outcome comes, which request it is for, and the outcome itself. Also the number, the times and the
kind (key or text) of the keys that come to the window after the prompt has gone, and every other input of the program.

**Not covered:**

* A pause longer than `Limits.promptQuiet` in the middle of a password after the prompt has gone, and a press of the pointer there. After
  either of them keys pass again, and the program gets what is typed then. This is a documented limit.
* The modifiers that are down when keys pass again, for example a Caps Lock that was switched on for the password. They must be equal.
* Another window of the same process that was open before the request in another thread. It has a rule of its own.
* The time that anything takes, the memory of the process, and what other programs see.
* The input and output of the driver: that it hands on every request, and that no byte of the service goes another way.

**By launch:** `held` is a run after one in the same process that ended while keys were kept away. X11, macOS and Windows, and Wayland without
`authentication`, have no service, and every request gets `unavailable` (`auth_adapter_elsewhere`). -/
def auth_result_only : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (held : Bool) (time : Instant),
    let s : State σ μ ε lim := start door mode p cfg held time
    (∀ es fs, Together door mode p s s es fs → observed door mode p s es = observed door mode p s fs) ∧
    ∀ (t : State σ μ ε lim) e, t.keys.holding = true → Hold.typed e = true → (∀ k, e = .key k → k.down = true) → Kept t e

end LeanGtk.Spec

import LeanGtk.Backend.Wayland.Loop

/-! # Another program cannot stop the Wayland loop (Plan.md §4.10 B-7; docs/wayland-clipboard-plan.md
§5.8)

Both statements are about the pure loop. `Wayland.Loop.Desk` is a model of what the native endpoint owns. No
proof connects it with the C code: the driver test counts the real descriptors instead.
-/

namespace LeanGtk.Spec
open Wayland.Loop
open Wayland.Transfer (late)

/-- PRIMARY SPEC
B-7. Whatever another program does with a pipe, the loop goes on.

* If the loop cannot plan an action, then it could not plan one with no transfer open either.
* Every action bears all that a pipe can do (`State.Bears`). After one read of a pipe (bytes, nothing,
  its end or an error, at any time) and after one write the loop has a next state. In it the read is still open,
  or has ended with a text or a reason, and the write is still open, done, or one refusal. Nothing else
  changes but the time. A descriptor that the system cannot use is one refusal, one that it can use at most
  one. An answer of `poll` fails only if it fails without its bits for pipes.
* Silence ends a transfer: `poll` waits no longer than the first latest time, rounded up to a millisecond,
  and what is late then ends, a read with a reason and each write as one refusal.
* The end of a read goes to the backend. Bytes that are not a text are a reason too. While the backend has
  an open read, a reason is one refusal, counted once, before the waiting reads that the backend refuses in
  the same turn. The turn fails for every reason or for none. The reason that is counted for a text field is
  always the same (`Transfer.Reader.told`), because the real one can have the size of the text.

It does not say that the turn of the backend cannot fail. That can happen with a text, when the program or
the window fails in it, and with a reason, when the state of the backend is out of order. -/
def wayland_peer_harmless : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (s : State σ μ ε ρ τ δ lim),
    (∀ now e, s.plan now = .error e → s.calm.plan now = .error e) ∧
    (∀ now a, s.plan now = .ok a → s.Bears now a) ∧
    (∀ (t : Transfers lim) now,
      (∀ first, (t.expire now).1.latest = some first → now < first) ∧
      (∀ key data, t.reading = .flowing key data → data.expired now →
        (t.expire now).1.reading = .ended (.error late)) ∧
      (t.expire now).2.length = (t.writes.entries.filter (·.2.expired now)).length) ∧
    (∀ result t, s.paste result = .ok t →
      ∃ out, Wayland.Backend.pasted s.program result = .ok (t.program,out)) ∧
    (∀ bytes why, Clipboard.decode lim bytes = .error why → s.paste (.ok bytes) = s.paste (.error why)) ∧
    (∀ reader, s.program.reader = some reader → ∀ why other,
      (∀ e, s.paste (.error why) = .error e → s.paste (.error other) = .error e) ∧
      ∀ t, s.paste (.error why) = .ok t →
        (∃ rest, t.program.refused = reader.told why :: rest ∧
          t.stats = s.stats.refuse (reader.told why :: rest)) ∧
        ∃ u, s.paste (.error other) = .ok u)

/-- PRIMARY SPEC
B-7. No descriptor is lost and none is closed twice. Take any run of the loop from its start, with any
answers of the system, the compositor and the other programs, and stop it anywhere.

* Every action that can come next names only descriptors that are open (`Desk.Allows`).
* No descriptor was made twice, and each is either closed, once, or still open. Closing the endpoint
  (`Desk.finish`) closes those that are open: then every one has been closed exactly once.
* No descriptor was given to the compositor twice, and none that came from it was given back. The memory of
  a pool and the write end of a pipe are what is given. The process closes its own copy of these too.
* If there was any descriptor, the endpoint is open, so that `cleanup` closes it.
* The loop knows every open descriptor: it counts the waiting ones, and each pipe and sink belongs to an
  open transfer or is closed next.

The memory of a surface itself, the socket and what fails inside one native call are not in the model. -/
def wayland_descriptor_once : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ δ lim) (d : Desk), History p cfg mode s d →
    (∀ now a, s.plan now = .ok a → d.Allows a) ∧
    d.made.Nodup ∧ (d.closed ++ d.held).Perm d.made ∧
    d.finish.held = [] ∧ d.finish.closed.Perm d.made ∧ d.finish.closed.Nodup ∧
    d.handed.Nodup ∧ (∀ fd ∈ d.handed, fd ∈ d.made ∧ ∀ n, fd ≠ .received n) ∧
    (d.made ≠ [] → s.linked) ∧
    d.queue.length = s.queued ∧
    (∀ key ∈ d.sinks.map (·.1),
      (s.transfers.writes.find key).isSome ∨ .sink key ∈ s.transfers.closing) ∧
    (∀ key writer, d.pipe = some (key,writer) → .pipe key ∈ s.transfers.closing ∨
      s.transfers.reading = .asked key ∨ ∃ data, s.transfers.reading = .flowing key data)

end LeanGtk.Spec

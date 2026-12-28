import LeanGtk.Backend.Mac.Backend

/-! # Choices in the macOS menu reach the program (Plan.md §4.10 S-7, §4.11 C-1; docs/menu-choice-plan.md §5.4)

What `Mac.Menu.Snapshot.late` gives for a choice, and when, is said by `menu_choice_late` and
`menu_older_bounded`. These statements say that the backend uses it, for the record of a choice as it comes
from the shim. That the loop hands every record to `step` and adds `refused` to `Loop.Stats` is outside
them, and so is the shim. `State.installed` is the menu that the shim shows. -/

namespace LeanGtk.Spec
open Mac Mac.Backend

/-- PRIMARY SPEC
S-7, C-1. Take a window with a menu whose earlier input is done and whose queue has a place for a message.
A turn for the record of a choice is one of two things. If `late` gives a message and a ledger, the turn
is the ordinary turn of the window in which this message waits with this ledger, and nothing is refused.
If `late` gives nothing, the turn is the ordinary turn of the unchanged window, with exactly one refusal,
which names the row. The ledger given to `late` has the time that a key would get at this place. The
queue is no real condition: after the start, and after every turn, it is empty once the earlier input is
done, and a window starts only with a queue that has places. -/
def mac_menu_delivered : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits),
    (∀ (s : State σ μ ε ρ lim) (b : ByteArray) (revision : UInt64) (tag : UInt32) (cause : Activation.Cause),
      Service.decode lim b = .ok (.menu revision tag (cause := cause)) →
      s.services.menu.isSome = true → s.drained = true → s.runtime.host.queue.items.size < lim.eventQueue →
      let host := s.runtime.host
      let found := s.installed.late (host.route.activation.tick lim host.clock.now) revision tag cause
      (∀ ledger msg, found = some (ledger,msg) →
        let offered := Host.enqueue {host with route.activation := ledger} [msg]
        offered.retry = [] ∧ step s (.display b) = step (s.hosted offered.state) .pump ∧
          ∀ r, step s (.display b) = .ok r → r.1.refused = []) ∧
      (found = none →
        step s (.display b) =
          (step s .pump).map (fun r => (r.1.refusing [.notFound "row of a menu choice"],r.2)) ∧
        ∀ r, step s (.display b) = .ok r → r.1.refused = [.notFound "row of a menu choice"])) ∧
    (∀ (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray) (mode : Runtime.Mode μ)
      (now : Instant) (services : Service.Config σ μ) (r : State σ μ ε ρ lim × Backend.Output μ ε),
      start p cfg geometry mode now services = .ok r →
      0 < lim.eventQueue ∧ (r.1.drained = true → r.1.runtime.host.queue.items = #[])) ∧
    ∀ (s : State σ μ ε ρ lim) (r : State σ μ ε ρ lim × Backend.Output μ ε),
      s.Turn r → r.1.drained = true → r.1.runtime.host.queue.items = #[]

/-- PRIMARY SPEC
S-7. Take any turn that published a frame, in a window whose menu was published before. Let `fresh` be the
menu that `publish` makes of the table of the new model. If it has the rows that the shim shows
already, the turn asks the shim for no menu, and the revision stays. A choice with that revision, which
is what the shim still sends, then gets exactly what the same row of `fresh` gives: the message of the
new model, and a token under the same conditions. -/
def mac_menu_quiet : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : State σ μ ε ρ lim) (r : State σ μ ε ρ lim × Backend.Output μ ε)
    (build : σ → MenuCommands.Table μ) (out : HostOutput μ ε) (fresh : Menu.Snapshot μ lim) (packet : ByteArray),
    s.Turn r → r.2.outputs = #[out] → out.published = true →
    s.services.menu = some build → s.installed.revision ≠ 0 →
    s.installed.publish (build r.1.runtime.model) s.services.title = .ok (fresh,packet) →
    fresh.groups = s.installed.groups →
    r.1.requests = [] ∧ r.1.installed.revision = s.installed.revision ∧
      ∀ ledger tag cause, r.1.installed.late ledger s.installed.revision tag cause =
        fresh.choose ledger fresh.revision tag cause

end LeanGtk.Spec

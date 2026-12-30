import LeanGtk.App.LoginChange

/-! # Two runs with different passwords stay related (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.step)

**So far this group has the actions of the host between two turns.** The turns themselves, `step` and `resume`,
are not proved yet, and docs/login-observer.md says what they need. -/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **Every action of the host between two turns keeps two runs related and shows the same.** The action is any
`History.Change`: the answer to a request for the clipboard, the text for a paste or its absence, a drop of files, the
choice of the clock, an interruption, and the end of a request that nobody waits for. The two actions may differ in
the text of a paste (`Login.Change.Related`). If the first run does it, the second does it too, the machines are related
afterwards and the observer sees the same. If the first run refuses it, the second refuses it with the same
error, and the observer sees the same. The host's functions must not look at a private text (`Login.Discreet`). -/
def login_step_changes : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim), Login.Related m n →
    (∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Login.Discreet lim v.cfg.host) →
    ∀ c d, Login.Change.Related m n c d →
      (∀ m', History.Between m c m' → ∃ n', History.Between n d n' ∧ Login.Related m' n' ∧
        LoginObserver.look .host {} m' = LoginObserver.look .host {} n') ∧
      ∀ e, Login.changes m c = .error e → Login.changes n d = .error e ∧
        LoginObserver.look (.rejected e) {} m = LoginObserver.look (.rejected e) {} n

/-- SECONDARY SPEC
X-6. `Login.changes` in the statement above is the relation of the histories: it succeeds with exactly the machines that
`History.Between` allows. -/
def login_changes_exact : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim) (c : History.Change Login.Msg lim),
    History.Between m c n ↔ Login.changes m c = .ok n

end LeanGtk.Spec

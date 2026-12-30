import LeanGtk.App.ScopedHistory

/-! # The activation ledgers of the default restricted launch (Plan.md §4.11 C-1, C-5; review/PLAN.md §3b)

`Spec/Security/ActivationHistory.lean` has these statements for an ordinary application and for one that is
restricted by classes of requests. The default restricted launch on X11 gives a grant for each clipboard
transfer and runs other functions, so its history is another relation, `Windows.Restricted.Scoped.Trail`. The
statements here are about that relation. `Scoped.contribution` says what each of its calls adds to the ledgers. -/

namespace LeanGtk.Spec
open Windows Windows.Restricted WindowRoster

/-- PRIMARY SPEC
C-1. `live_ledger_replay` for the default restricted launch. Take any history of such an application. Each stored
ledger, also that of a window that is about to go, is the replay of what the calls of the history added for that window.
It accepts a token exactly if a genuine event of the validated input of one call issued it for this window, not
longer ago than the time limit. That event has the same place in what the validator made of the raw input and in what
the call reported.

This names a gesture of the model. It does not say that a person caused it, or for which action. -/
def scoped_ledger_replay : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    let calls := Scoped.contribution profile p cfg mode
    (∀ o, (Activation.Trace.replay lim (History.traceBy calls entries o)).issued ≤ m.state.serial) ∧
    ∀ (o : Owner) w, m.state.windows[o]? = some w →
      let ledger := w.host.route.activation
      ledger = Activation.Trace.replay lim (History.traceBy calls entries o) ∧
      ledger.issued ≤ m.state.serial ∧
      ∀ token, ledger.accepts lim token = true ↔
        ∃ t, History.ValidatedMintBy calls entries o token t ∧
          t ≤ ledger.now ∧ ledger.now ≤ t + lim.activationWindow ∧
          ∃ pos, History.Position.IssuesBy calls entries o token t pos ∧
            ∃ prior raw source out, pos.call.prior = some prior ∧
              prior.state.windows[o]? = some source ∧ pos.call.report? = some out ∧
              ((pos.call.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
               (pos.call.stage = .resume out ∧ prior.turn? = some (o,.native raw,source))) ∧
              (Validator.run lim source.host.route.stream [raw]).events[pos.eventIndex]? =
                some pos.event ∧ out.events[pos.eventIndex]? = some (o,pos.event)

/-- PRIMARY SPEC
C-1. `serial_unique_across_windows` for the default restricted launch. Every token that was ever issued has a serial
number below the global counter. If two tokens have the same number, at any two moments of the history, then they are
one token: of the same window, issued at the same time by the same event of the same call. This holds also after the
token has expired, and after its window has closed and another one has its key. -/
def scoped_serial_unique : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    let calls := Scoped.contribution profile p cfg mode
    (∀ o token t, Activation.Trace.Mint lim (History.traceBy calls entries o) token t →
      token.serial < m.state.serial ∧ ∃ pos, History.Position.IssuesBy calls entries o token t pos) ∧
    ∀ left right, left <+: entries → right <+: entries →
      ∀ o q a b t u pos other,
        History.Position.IssuesBy calls left o a t pos →
        History.Position.IssuesBy calls right q b u other →
        a.serial = b.serial →
        o = q ∧ a = b ∧ t = u ∧ pos.before = other.before ∧ pos.call = other.call ∧
          pos.left = other.left ∧ pos.event = other.event ∧ pos.right = other.right ∧
          pos.eventIndex = other.eventIndex

/-- PRIMARY SPEC
C-1. `window_host_ledgers` for the default restricted launch. Between two budgets nothing changes the counter of the
tokens, the clock, the set of windows or the ledger of any window: not between two recorded calls, not after the last
one, and not in the one step of the host that the history records, a restart of the monitor of protected actions.

The first two parts hold because the relation lets the host do nothing else (`Scoped.Keeps`). That the X11 connection
does nothing else is a part of `scoped_handoff_has_mint`. -/
def scoped_host_ledgers : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    let same (a b : Machine σ μ ε ρ lim) :=
      b.state.serial = a.state.serial ∧ b.state.global.clock = a.state.global.clock ∧
        b.state.roster = a.state.roster ∧ ∀ o, History.ledger? b o = History.ledger? a o
    (∀ last, entries.getLast? = some last → same last.result m) ∧
    (∀ (pre : List (History.Entry σ μ ε ρ lim)) a b, pre ++ [a,b] <+: entries →
      ∃ prior, b.prior = some prior ∧ same a.result prior) ∧
    ∀ e ∈ entries, ∀ change, e.stage = .host change →
      (∃ o, change = .interrupt o) ∧ ∃ prior, e.prior = some prior ∧ same prior e.result

/-- SECONDARY SPEC
C-1. `window_history_prefix` for the default restricted launch. Each part of a history from its start is itself the
history of the machine that its last call left, with clocks, lifetimes and serial numbers in order. -/
def scoped_history_prefix : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ pre (last : History.Entry σ μ ε ρ lim), pre ++ [last] <+: entries →
      Scoped.Trail profile p cfg config mode last.result (pre ++ [last]) ∧
      History.Fresh last.result (pre ++ [last])
        (History.traceBy (Scoped.contribution profile p cfg mode) (pre ++ [last]))

/-- SECONDARY SPEC
C-1. `window_mint_scope` for the default restricted launch. A stored ledger accepts a token that was issued earlier
exactly if it is the ledger of the window that the token was issued for and the time limit has not passed. A command
with the token can still fail another check. -/
def scoped_mint_scope : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ earlier, earlier <+: entries → ∀ o token t pos,
      History.Position.IssuesBy (Scoped.contribution profile p cfg mode) earlier o token t pos →
      ∀ (target : Owner) w, m.state.windows[target]? = some w →
        (w.host.route.activation.accepts lim token = true ↔
          o = target ∧ w.host.route.activation.now ≤ t + lim.activationWindow)

/-- PRIMARY SPEC
C-1, C-5. `serialized_paste_input` for the default restricted launch. A text that somebody hands to the application as the
answer to a paste never gets in as an input, whatever its window and its ticket are and whatever the profile allows. This
holds for every machine, so also for each one of a history. The answer to a paste has one way in: the end of the
transfer that has the grant (`scoped_reply`). -/
def scoped_paste_input : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (profile : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (ticket : Nat) (text : String),
    Scoped.stepMachine profile p m (.pasted o ticket text) mode = .error (reason .fieldPaste)

end LeanGtk.Spec

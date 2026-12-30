import LeanGtk.App.RestrictedRun

/-! # The runtime of a restricted application, over a whole run (Plan.md §4.7 V-5, V-10, §4.11 C-1; review/PLAN.md §3b)

`window_runtime_run` and `window_runtime_source` in `Spec/Correctness/WindowRuntime.lean` are for an application without a
profile. The budgets of a restricted one are other functions, and there are two kinds: one restricted by classes of requests
(`Windows.History.Run (some profile)`), and the default one on X11, with a grant for each clipboard transfer
(`Windows.Restricted.Scoped.Trail`). The statements here are for both. -/

namespace LeanGtk.Spec
open Windows Windows.Restricted WindowRoster

/-- What `restricted_runtime_run` says of the machine `m` after the calls `entries`. `commands` is what the program may
ask for, and `host` is what the host may read for it from the clipboard. -/
def RestrictedRun {σ μ ε ρ : Type} {lim : Limits} (commands host : Capability.Policy) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (entries : List (History.Entry σ μ ε ρ lim)) : Prop :=
  let batch := folded mode p p.init.1 (History.processed entries)
  m.state.model = batch.model ∧
  ∃ (issued : List (Answer μ ε)) (every : List (Bool × Cmd μ ε)),
    issued.filterMap (·.1) ++ m.waiting.map Prod.snd = every.map Prod.snd ∧
    Mixed every (p.init.2 ++ batch.commands) ∧
    (∀ x ∈ issued, Answered commands host x) ∧
    (History.reported entries).Sublist (issued.map Prod.snd) ∧
    (History.slotted entries).Sublist (issued.map Prod.snd) ∧
    issued.length = (History.reported entries).length + (History.slotted entries).length

/-- PRIMARY SPEC
V-10, V-5, C-1. `window_runtime_run` for a restricted application: a start, any inputs and continuations, and between them
what the host does. The first part is for an application that is restricted by classes of requests, the second for the
default restricted launch on X11.

The model is the update function applied to all messages since the start. All answers, put in one list, are in the order
of the commands: the commands that were answered and those that still wait are the commands of `init` followed by those of all
updates. Between these are only clipboard writes that the keys of a text field asked for (`Mixed`). So no command is
lost, repeated or moved, also if it is refused. A command of a class that the profile does not allow gets a refusal that
says only the class. Any other command gets a receipt with that command, or a refusal with the reason. The answers that belong
to no command are for clipboard reads: one that the profile allows, or a refusal (`Answered`). In the default launch the program
can ask for no read itself, and each accepted read is one that the host has chosen.

The host got each of these answers once and in order, in the reports or in the clipboard slot. This statement does not
say when a command that waits is answered, or that its receipt is right: `restricted_queue_order` and
`scoped_handoff_has_mint` are about that. -/
def restricted_runtime_run : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run (some profile) p cfg mode serialize m entries →
    RestrictedRun profile.policy profile.policy mode p m entries) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    RestrictedRun (Scoped.commands profile).policy profile.policy mode p m entries

/-- PRIMARY SPEC
V-5. `window_runtime_source` for a restricted application, again for both launches. In every run the declared windows,
from which all frames are drawn, are those of one value of the model: the value after all messages so far, or an earlier one if
the last declaration was refused, if the application is ending, or if the current input is not finished. So all windows that
one turn draws show the same value. A window that is not drawn, or whose drawing failed, keeps its old picture. -/
def restricted_runtime_source : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (serialize : Bool) (m : Machine σ μ ε ρ lim) entries,
    History.Run (some profile) p cfg mode serialize m entries →
    ∃ past, past <+: History.processed entries ∧ p.windows (folded mode p p.init.1 past).model lim
      m.state.cfg.context.scale = .ok m.state.declared) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (config : Scoped.Config μ) (mode : Runtime.Mode μ) (m : Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∃ past, past <+: History.processed entries ∧ p.windows (folded mode p p.init.1 past).model lim
      m.state.cfg.context.scale = .ok m.state.declared

end LeanGtk.Spec

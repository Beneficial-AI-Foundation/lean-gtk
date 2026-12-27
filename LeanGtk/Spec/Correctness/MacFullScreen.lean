import LeanGtk.Backend.Mac.Loop

/-! # Full screen of the AppKit window (Plan.md §3.4, §4.10 B-9; docs/requests-plan.md §5.10)

The statements are about `State.plan` and `perform`, the functions that the driver runs. `Screen` holds what
the loop knows: `has` is what the window had by the last report, `wish` what the last shown view asks for,
`fresh` says that AppKit was not asked for this wish yet, and `until?` that a change is under way. That the
shim reports every change that is over, and what AppKit makes of a request, is trusted.
-/

namespace LeanGtk.Spec
open Mac Mac.Loop

/-- PRIMARY SPEC
B-9. The loop asks AppKit for a state of full screen only if the shown view wants it, the window had the
other one by the last report, AppKit was not asked for this wish before, and no change is under way. The
frame, the title and the bounds of this view are handed over then, and the window is not ending.

Afterwards a change is under way, so nothing is asked until its report comes or `Screen.patience` is over.
The wish counts as asked for, except if the shim says that another change was in the way. A host that
cannot do it is asked once for a wish, and one refusal is counted. -/
def mac_full_screen_asked : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (on : Bool)
    (resume : Option Bool → Result (State σ μ ε ρ τ lim)), s.plan t = .ok (.fullScreen on resume) →
    s.screen.wish = on ∧ s.screen.has = !on ∧ s.screen.fresh = true ∧ s.screen.until? = none ∧
    s.ending = false ∧ s.owed = none ∧ s.unset = none ∧ s.unbounded = false ∧
    (∀ taken, ∃ n, resume (some taken) = .ok n ∧ n.stats = s.stats ∧ n.screen.fresh = !taken ∧
      n.screen.until? = some (s.time t + Screen.patience)) ∧
    ∃ n, resume none = .ok n ∧ n.stats.refused = s.stats.refused + 1 ∧ n.screen.fresh = false

/-- PRIMARY SPEC
B-9. What the user does is not undone. Whatever the host answers, one turn of the loop finds a new wish only
in a view that was published in this turn, and only if this view asks for another state than the view
before. What the window has changes only by a record that was read during a wait.

A view that merely agrees with the report which the program was told in the same turn is no new wish. -/
def mac_full_screen_wish : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))), s.plan t = .ok act →
    act.Every fun r => ∀ n, r = .ok n →
      ((n.screen.wish = s.screen.wish ∧ (n.screen.fresh = true → s.screen.fresh = true)) ∨
        (n.screen.wish ≠ s.screen.wish ∧ ∃ b w, n.program = some b ∧
          s.asks b.runtime.model = .ok w ∧ n.screen.wish = w.full)) ∧
      (n.screen.has = s.screen.has ∨ ∃ ms resume, act = .poll ms resume)) ∧
  ∀ (s : Screen) (told : Option Bool) (wish : Bool), (s.view told wish).fresh = true →
    s.fresh = true ∨ (wish ≠ s.wish ∧ told ≠ some wish)

/-- PRIMARY SPEC
B-9. A wish made during a change is not lost. When the report of a change is read, the window has the
reported state. If no view changes the wish in this turn, then a request is due exactly if the wish was not
asked for yet and the window does not have it. While a request is due, the loop neither waits for input nor
ends, except with the window or the program. A report that does not come holds nothing up: the loop does not
wait any longer when `Screen.patience` is over.

The exception is a window that closes at this moment because the time of `Config.stopAfter` is over. -/
def mac_full_screen_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (∀ ms resume on sample n, s.plan t = .ok (.poll ms resume) → s.program.isSome →
      resume (some (Service.fullScreenRecord on)) sample = .ok n →
      s.expired (max (s.time t) sample) = true ∨
        (n.screen.has = on ∧ (n.screen.wish = s.screen.wish → n.screen.due =
          if s.screen.fresh && s.screen.wish != on then some s.screen.wish else none))) ∧
    (∀ ms resume, s.plan t = .ok (.poll ms resume) → s.program.isSome →
      s.screen.late (s.time t) = false ∧ (s.screen.due = none ∨ s.ending = true)) ∧
    ∀ stats, s.plan t = .ok (.done stats) → s.ending = true

/-- PRIMARY SPEC
B-9. The program is told every reported state. A report that is read waits for the program. No turn loses
it: it goes on waiting, or the program is told, or the window closes because the time of `Config.stopAfter`
is over. The loop reads no other record before that, and it ends only with the window or the program.

`Backend.State.tell` gives the program `Runtime.State.fullScreenInput` as its next input.
`scale_report_full_screen` says what that does: one message for each `Sub.fullScreen`. -/
def mac_full_screen_told : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (∀ ms resume on sample n, s.plan t = .ok (.poll ms resume) → s.program.isSome →
      resume (some (Service.fullScreenRecord on)) sample = .ok n →
      s.expired (max (s.time t) sample) = true ∨ n.untold = some on) ∧
    ∀ act on, s.plan t = .ok act → s.untold = some on → 128 ≤ lim.displayReply → s.program.isSome →
      (∀ ms resume, act ≠ .poll ms resume) ∧ (∀ stats, act = .done stats → s.ending = true) ∧
      act.Every fun r => ∀ n, r = .ok n →
        n.untold = some on ∨ s.expired (s.time t) = true ∨
        ∃ b out, s.program = some b ∧ b.tell on = .ok out ∧ n.program = some out.1

/-- PRIMARY SPEC
B-9. While the view asks for full screen, while the window has it and during a change, the window is given
no largest size, because AppKit would give such a window no full screen. Otherwise it is given the bounds of
the view as they are. After every change that is over, a window with bounds gets them again before the loop
waits for input. -/
def mac_full_screen_size : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (∀ (m : Type → Type) [Monad m] [LawfulMonad m] (ops : Ops m μ ε ρ τ) settings next,
      ops.now = pure t → s.plan t = .ok (.configure settings next) →
      perform ops s = do
        ops.configure (if s.screen.wish || s.screen.has || s.screen.until?.isSome
          then {settings with most := (0,0)} else settings)
        return Sum.inr <$> next) ∧
    (∀ on, (s.screen.report on).stale = true ∧ s.screen.lapse.stale = true) ∧
    ∀ ms resume, s.plan t = .ok (.poll ms resume) → s.program.isSome →
      s.screen.stale = false ∨ (s.settings.least = (0,0) ∧ s.settings.most = (0,0))

/-- SECONDARY SPEC
B-1, B-6. Only two records report full screen, one for each state: 128 bytes within the display budget, the
tag 19, 1 or 0, and zeros. Both are read, and any other record with this tag is refused. -/
def mac_full_screen_record : Prop :=
  ∀ (lim : Limits) (on : Bool),
    (∀ b, Service.decode lim b = .ok (.fullScreen on) →
      b = Service.fullScreenRecord on ∧ b.size = 128 ∧ b.size ≤ lim.displayReply) ∧
    (128 ≤ lim.displayReply →
      Service.decode lim (Service.fullScreenRecord on) = .ok (.fullScreen on))

end LeanGtk.Spec

import LeanGtk.App.LoginRoute.Dispatch

/-! # The clock in two runs (Plan.md §4.6 H-2, §4.9 X-6, review/PLAN.md §4b.route)

A sample of the clock can recognize a long press, end the wait for the second press of a double tap and break off a press on
a protected view that lasts too long. None of this looks at a text. And the window wakes up at the same time in both runs
(`deadline_alike`), so the time of a wake-up tells nothing.

The general part is in `App/LoginRoute/Dispatch.lean`. No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- A press on a protected view becomes too long at the same time. -/
theorem holdDeadline_alike {s t : State μ lim α} (same : s.Alike t) : holdDeadline s = holdDeadline t := by
  have approved : s.approved = t.approved := same.part (·.approved)
  have since : s.approvedAt = t.approvedAt := same.part (·.approvedAt)
  have held : s.grab.isSome = t.grab.isSome := part_alike same.grab (·.isSome) fun _ => Option.isSome_map
  unfold holdDeadline
  rw [approved,since,held]

/-- **`Route.deadline`.** The window wakes up at the same time in both runs. -/
theorem deadline_alike {s t : State μ lim α} (same : s.Alike t) : deadline s = deadline t := by
  have hold := holdDeadline_alike same
  have contests := same.contest
  unfold deadline
  rw [hold]
  refine congrArg (fun o : Option Instant => (o.toList ++ (holdDeadline t).toList).min?) ?_
  change s.contest.bind _ = t.contest.bind _
  cases x : s.contest <;> cases y : t.contest <;> rw [x,y] at contests <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at contests
  rename_i c d
  obtain ⟨_,arena,_⟩ := c
  obtain ⟨_,arena',_⟩ := d
  cases (congrArg (·.arena) contests : arena = arena')
  rfl

/-- **`Route.expired`.** A press that lasts too long is broken off in both runs or in neither. -/
theorem expired_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    (tells : cfg.Tells) {s t : State μ lim α} (same : s.Alike t) : (expired cfg s).Alike r (expired cfg t) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have late : s.overdue = t.overdue := by unfold State.overdue; rw [holdDeadline_alike same,clock]
  have contexts := context_alike cfg same
  unfold expired
  rw [late]
  split
  · have ended : (match context cfg s with
        | none => {state := s}
        | some ctx => dispatch cfg ctx s (Grab.finish s.grab) : Output μ lim α).Alike r
        (match context cfg t with
        | none => {state := t}
        | some ctx => dispatch cfg ctx t (Grab.finish t.grab)) := by
      cases x : context cfg s <;> cases y : context cfg t <;> rw [x,y] at contexts <;> cases contexts
      · exact .quiet same
      · exact finish_alike refl unread tells _ _ same
    exact {ended with state := {ended.state with
      grab := rfl
      rest := congrArg (fun u : State μ lim α => {u with approved := none,approvedCommand := none}) ended.state.rest}}
  · exact .quiet same

/-- **`Route.clock`.** A sample of the clock. -/
theorem clock_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    (tells : cfg.Tells) {s t : State μ lim α} (same : s.Alike t) (now : Instant) :
    (clock cfg s now).Alike r (clock cfg t now) := by
  have time : s.activation = t.activation := same.part (·.activation)
  have late := expired_alike refl unread tells (same.at_ (t.activation.tick lim now))
  have next := merge_alike late (advance_alike refl unread late.state (.tick (t.activation.tick lim now).now))
  unfold clock
  rw [time]
  dsimp only
  revert next
  generalize merge _ _ = a
  generalize merge _ _ = b
  intro next
  have held : a.state.grab.isNone = b.state.grab.isNone := part_alike next.state.grab (·.isNone) fun _ => Option.isNone_map
  have waits : a.state.contest.any (awaitingSecond ·.arena) = b.state.contest.any (awaitingSecond ·.arena) :=
    part_alike next.state.contest (·.any (awaitingSecond ·.arena)) fun o => by cases o <;> rfl
  rw [held,waits]
  split
  · exact {next with state := {next.state with contest := rfl,rest := next.state.rest}}
  · exact next

end LeanGtk.Route

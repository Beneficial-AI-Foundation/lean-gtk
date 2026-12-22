import LeanGtk.App.Scheduler

/-! # Frame and timer guarantees (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Spec

open Scheduler

/-- PRIMARY SPEC
A-4. Host time never decreases, and a frame advances animation time by
exactly the published delta, bounded by its cap. -/
def scheduler_clock : Prop :=
  ∀ (c : Clock) sample cap,
    let t := c.tick sample
    let (next, info) := t.frame cap
    c.now ≤ t.now ∧ sample ≤ t.now ∧ next.now = t.now ∧
    info.time = next.animation ∧ info.time = c.animation + info.delta ∧
    info.delta ≤ cap ∧ c.animation ≤ next.animation ∧ next.animation ≤ c.animation + cap

/-- PRIMARY SPEC
A-5. A frame is requested precisely for dirty state, active animation or
pending dispatch. Dirty state or pending dispatch gives an immediate wake. -/
def scheduler_frame : Prop :=
  ∀ lim (μ : Type) (q : Timers lim μ) clock interval d,
    let out := plan clock interval d q
    (out.frame = true ↔ d.dirty ∨ d.animating ∨ d.pending) ∧
    (d.dirty ∨ d.pending → out.wakeAt = some clock.now)

/-- PRIMARY SPEC
V-9. A scheduler requests no wake exactly when it needs no frame and has
no pending timer input. In that state it requests neither frame nor wake. -/
def scheduler_idle : Prop :=
  ∀ lim (μ : Type) (q : Timers lim μ) clock interval d,
    let out := plan clock interval d q
    (out.wakeAt = none ↔ out.frame = false ∧ q.entries = []) ∧
    (d = {} → q.entries = [] → out = ⟨false,none⟩)

/-- PRIMARY SPEC
V-9. The earliest registered timer sets the wake deadline when otherwise idle.
An overdue timer requests immediate service. It never wakes in the past. -/
def scheduler_wake : Prop :=
  ∀ lim (μ : Type) (q : Timers lim μ) clock interval,
    match (plan clock interval {} q).wakeAt with
    | none => q.entries = []
    | some w => clock.now ≤ w ∧ (∃ t ∈ q.entries, w = max clock.now t.due) ∧
        ∀ t ∈ q.entries, w ≤ max clock.now t.due

/-- PRIMARY SPEC
V-9. One timer message is ready for dispatch exactly when a timer is due. -/
def scheduler_due : Prop :=
  ∀ lim (μ : Type) (q : Timers lim μ) now,
    (q.fire now).isSome = true ↔ ∃ t ∈ q.entries, t.due ≤ now

/-- PRIMARY SPEC
A-5. When only animation requests a frame, wake at the earlier of the next
frame deadline and any registered timer. A clock sample between frames
does not reset the frame interval. -/
def scheduler_pacing : Prop :=
  ∀ lim (μ : Type) (q : Timers lim μ) c interval,
    let out := plan c interval { animating := true } q
    let target := max c.now (c.lastFrame.getD c.now + max 1 interval)
    out.wakeAt = some (min target (max c.now (q.deadline.getD target)))

end LeanGtk.Spec

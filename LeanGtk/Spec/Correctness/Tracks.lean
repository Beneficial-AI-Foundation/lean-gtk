import LeanGtk.Anim.Presentation
import LeanGtk.App.Scheduler

/-! # Target, lifetime and sparse presentation guarantees (Plan.md §4.8, §4.9) -/

namespace LeanGtk.Spec
open Anim

/-- PRIMARY SPEC
A-6 and X-7. Every retained channel targets its new model value. Reducing
motion clears even unchanged live tracks. Otherwise unchanged channels
retain only active matching timelines, while changed channels start or
retarget exactly for a positive-duration request. -/
def track_updates : Prop :=
  ∀ (lim : Limits) (now : Nat) (tx : Transaction) (previous : Option Tracks) (k : Attribute),
    let next := Tracks.update lim now tx previous
    let old := Tracks.prior previous now tx k
    next.target = tx.after ∧
    (∀ t, next.get k = some t → t.target = tx.after.get k) ∧
    (tx.reduceMotion = true → next.get k = none) ∧
    (tx.reduceMotion = false → tx.before.get k = tx.after.get k → next.get k = old) ∧
    (tx.before.get k ≠ tx.after.get k →
      match tx.animation k with
      | none => next.get k = none
      | some a =>
        if a.duration lim = 0 then next.get k = none
        else next.get k = some (match old with
          | none => Timeline.start lim a now (tx.before.get k) (tx.after.get k)
          | some t => t.retarget lim a now (tx.after.get k)))

/-- PRIMARY SPEC
A-3. A positive-duration replacement of a matching live channel is active
at once and preserves the full sampled frame, including velocity. The sparse
presentation value agrees at the instant of replacement. -/
def track_retarget : Prop :=
  ∀ (lim : Limits) (now : Nat) (tx : Transaction) (s : Tracks) (k : Attribute)
    (t : Timeline k.Value) (a : Animation),
    s.get k = some t → t.active now → t.target = tx.before.get k →
    tx.animation k = some a → 0 < a.duration lim →
    let next := Tracks.update lim now tx (some s)
    let replacement := t.retarget lim a now (tx.after.get k)
    next.live now k = some replacement ∧ replacement.frame now = t.frame now ∧
      (next.sample now).2.get k = (s.sample now).2.get k

/-- PRIMARY SPEC
A-2 and A-7. Only running timelines override presentation fields. Each active
field equals its typed timeline sample. Absent and completed fields report
the model target with no override. Pruning cannot change later samples. -/
def track_sample : Prop :=
  ∀ (s : Tracks) (now : Nat) (k : Attribute),
    let out := s.sample now
    (out.1 k = true ↔ ∃ t, s.get k = some t ∧ t.active now) ∧
    (∀ t, s.get k = some t → t.active now → out.2.get k = t.sample now) ∧
    (out.1 k = false → out.2.get k = s.target.get k) ∧
    ∀ later, now ≤ later → (s.prune now).sample later = s.sample later

/-- PRIMARY SPEC
A-5. Heterogeneous deadline scheduling requests a future frame exactly
when some channel overrides the presentation at this animation timestamp. -/
def track_demand : Prop :=
  ∀ (s : Tracks) (clock : Scheduler.Clock),
    Scheduler.running clock s.deadlines = s.active clock.animation ∧
    (s.active clock.animation = true ↔ ∃ k, (s.sample clock.animation).1 k = true)

/-- SECONDARY SPEC
A-6. Continuing an old track requires both remaining lifetime and a match
to the old target for the same typed attribute. -/
def track_prior : Prop :=
  ∀ (s : Tracks) (now : Nat) (tx : Transaction) (k : Attribute) (t : Timeline k.Value),
    Tracks.prior (some s) now tx k = some t ↔
      s.get k = some t ∧ t.active now ∧ t.target = tx.before.get k

end LeanGtk.Spec

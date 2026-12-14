import LeanGtk.Anim.Timeline

/-!
# Reduce motion for finite tracks (Plan.md §4.9 X-7, §4.8 A-2)

Pass the resolved setting for the node. Resolve each new request before
scheduling it. On a setting change, replace already scheduled tracks with
`settle` before sampling or planning the next frame.
-/

namespace LeanGtk.Anim.ReduceMotion

/-- Apply the accessibility preference to any descriptor, including custom
cubics and springs with arbitrary response and damping. -/
def resolve (reduce : Bool) (a : Animation) : Animation :=
  if reduce then .immediate else a

/-- Disabling motion takes precedence over all requested durations. -/
@[simp] theorem duration (a : Animation) (lim : Limits) :
    (resolve true a).duration lim = 0 := rfl

/-- With motion allowed the descriptor is unchanged. -/
@[simp] theorem resolve_off (a : Animation) : resolve false a = a := rfl

variable {α : Type} [Animatable α]

/-- Create a track using the setting at the point of presentation. -/
def start (reduce : Bool) (lim : Limits) (a : Animation) (now : Nat) (source target : α) :
    Timeline α :=
  Timeline.start lim (resolve reduce a) now source target

/-- Stop an existing track at its destination. Clear the source, velocity
and spring weights, preserving the original diagnostic and start time.
Turning motion back on cannot restart the discarded motion. -/
def settle (reduce : Bool) (s : Timeline α) : Timeline α :=
  if reduce then
    { s with initial := .rest s.target, duration := 0, motion := .curve .linear }
  else s

/-- A disabled preference leaves live motion alone. -/
@[simp] theorem settle_off (s : Timeline α) : settle false s = s := rfl

/-- Repeated preference updates leave an already stopped track unchanged. -/
@[simp] theorem settled (reduce : Bool) (s : Timeline α) :
    settle reduce (settle true s) = settle true s := by
  cases reduce <;> rfl

variable [SpringSpace α]

/-- Use the current preference on replacement, even when the prior track
was created under a different preference. -/
def retarget (reduce : Bool) (s : Timeline α) (lim : Limits) (a : Animation)
    (now : Nat) (target : α) : Timeline α :=
  s.retarget lim (resolve reduce a) now target

/-- A zero-duration schedule presents exactly its target at rest from the
start and contributes no subsequent frame demand. -/
theorem instant (s : Timeline α) (h : s.duration = 0) (time : Nat) (ht : s.startTime ≤ time) :
    s.frame time = .rest s.target ∧ s.active time = false := by
  exact ⟨s.frame_end time (by simpa [Timeline.deadline,h] using ht), by simp [Timeline.active,h]⟩

/-- A settled track presents the destination even if it had a delayed start. -/
theorem settle_frame (s : Timeline α) (time : Nat) :
    (settle true s).frame time = .rest s.target := by
  let t := settle true s
  by_cases h : t.deadline ≤ time
  · exact t.frame_end time h
  · have before := Nat.lt_of_not_ge h
    have hz : t.duration = 0 := rfl
    have early : time < t.startTime := by simpa [Timeline.deadline,hz] using before
    exact t.frame_initial time (Nat.le_of_lt early) before

end LeanGtk.Anim.ReduceMotion

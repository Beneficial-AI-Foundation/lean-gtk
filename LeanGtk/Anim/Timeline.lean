import LeanGtk.Anim.Animatable
import LeanGtk.Anim.Spring

/-!
# Finite timelines (Plan.md §4.8 A-2 and A-3, §5.2, §5.6)

Durations and timestamps are nanoseconds. A zero duration snaps at the
start itself. Springs integrate each component in its own coordinate system,
so changing the direction or length of a move keeps the old velocity vector.
-/

namespace LeanGtk

/-- Finite animation requests. Repetition is outside this type. -/
inductive Animation where
  /-- Follow an easing curve for `duration` nanoseconds, at most `Limits.animDuration`. Zero
  finishes at once. -/
  | curve (easing : Anim.Curve) (duration : Nat)
  /-- Move like a spring. If the target changes on the way, the speed is kept. -/
  | oscillator (config : Anim.Spring.Config)
  deriving DecidableEq, Repr

namespace Animation

/-- Immediate transition, including when reduce motion is active. -/
def immediate : Animation := .curve .linear 0

/-- Constant rate. The default duration is 300 ms. -/
def linear (duration : Nat := 300000000) : Animation := .curve .linear duration

/-- Accelerate from rest. -/
def easeIn (duration : Nat := 300000000) : Animation := .curve .easeIn duration

/-- Decelerate to rest. -/
def easeOut (duration : Nat := 300000000) : Animation := .curve .easeOut duration

/-- Accelerate and decelerate symmetrically. -/
def easeInOut (duration : Nat := 300000000) : Animation := .curve .easeInOut duration

/-- Spring with exact response in seconds and dimensionless damping ratio. -/
def spring (response : Rat := 0.35) (damping : Rat := 0.8) : Animation :=
  .oscillator { response, damping }

/-- Effective lifetime after applying all relevant caps. -/
def duration (a : Animation) (lim : Limits) : Nat :=
  match a with
  | .curve _ ns => min ns lim.animDuration
  | .oscillator c => c.duration lim

/-- Cap and parameter diagnostics accompany the effective lifetime. -/
def diagnostic (a : Animation) (lim : Limits) : Option Error :=
  match a with
  | .curve _ ns =>
    match lim.check .animDuration ns with
    | .ok _ => none
    | .error e => some e
  | .oscillator c => c.diagnostic lim

/-- All finite animations respect the global cap. -/
theorem duration_le (a : Animation) (lim : Limits) : a.duration lim ≤ lim.animDuration := by
  cases a with
  | curve => exact Nat.min_le_right ..
  | oscillator c => exact (Anim.Spring.duration_bounds lim c).2

end Animation

namespace Anim

/-- Reassemble independently moving components in `Animatable.components`
order. The argument supplies a fallback for malformed component lists. -/
class SpringSpace (α : Type) where
  assemble : α → List Int → α

instance : SpringSpace Len where
  assemble a | [x] => ⟨x⟩ | _ => a

instance : SpringSpace Point where
  assemble a | [x,y] => ⟨⟨x⟩,⟨y⟩⟩ | _ => a

instance : SpringSpace Size where
  assemble a | [x,y] => ⟨⟨x⟩,⟨y⟩⟩ | _ => a

instance : SpringSpace Rect where
  assemble a | [x,y,z,w] => ⟨⟨x⟩,⟨y⟩,⟨z⟩,⟨w⟩⟩ | _ => a

private def byte (x : Int) : UInt8 := (min x.toNat 255).toUInt8

instance : SpringSpace UInt8 where
  assemble a | [x] => byte x | _ => a

private def underAlpha (x : Int) (a : UInt8) : UInt8 :=
  if (byte x).toNat ≤ a.toNat then byte x else a

private theorem underAlpha_le (x : Int) (a : UInt8) : (underAlpha x a).toNat ≤ a.toNat := by
  unfold underAlpha
  split <;> omega

instance : SpringSpace Rgba where
  assemble c
    | [r,g,b,v] =>
      let a := byte v
      ⟨underAlpha r a, underAlpha g a, underAlpha b a, a,
        underAlpha_le .., underAlpha_le .., underAlpha_le ..⟩
    | _ => c

/-- Presented value and precise component states at a timestamp. -/
structure Frame (α : Type) where
  value : α
  axes : List Spring.State
  deriving DecidableEq, Repr

/-- An endpoint or curve sample carries no spring velocity. -/
def Frame.rest {α : Type} [Animatable α] (x : α) : Frame α :=
  ⟨x, Animatable.components.map fun f => Spring.State.ofUnits (f x)⟩

/-- Compiled motion for one track. -/
inductive Motion where
  | curve (easing : Curve)
  | spring (weights : Spring.Weights)
  deriving DecidableEq, Repr

/-- A finite track. Only its initial sample is retained on retarget. -/
structure Timeline (α : Type) where
  initial : Frame α
  target : α
  startTime : Nat
  duration : Nat
  motion : Motion
  diagnostic : Option Error
  deriving DecidableEq, Repr

namespace Timeline
variable {α : Type}

/-- Schedule a track from a presented sample, preserving all spring axes. -/
def schedule (lim : Limits) (a : Animation) (time : Nat) (initial : Frame α) (target : α) :
    Timeline α :=
  let motion := match a with
    | .curve c _ => Motion.curve c
    | .oscillator c => Motion.spring c.weights
  ⟨initial, target, time, a.duration lim, motion, a.diagnostic lim⟩

/-- The first time at which the final value is mandatory. -/
def deadline (s : Timeline α) : Nat := s.startTime + s.duration

/-- A track needs further frames only before its deadline. -/
def active (s : Timeline α) (time : Nat) : Bool := s.duration != 0 && time < s.deadline

variable [Animatable α]

/-- Schedule from rest at an absolute time. -/
def start (lim : Limits) (a : Animation) (time : Nat) (source target : α) : Timeline α :=
  schedule lim a time (.rest source) target

variable [SpringSpace α]

/-- Evaluate a nonrepeating track. A target sample at the deadline wins
over the initial sample if the two timestamps coincide. -/
def frame (s : Timeline α) (time : Nat) : Frame α :=
  if s.deadline ≤ time then .rest s.target
  else if time ≤ s.startTime then s.initial
  else
    let elapsed := time - s.startTime
    match s.motion with
    | .curve c =>
      let p := c.eval (.ratio elapsed s.duration)
      .rest (Animatable.interpolate s.initial.value s.target p)
    | .spring w =>
      let axes := s.initial.axes.zipWith (fun state f =>
        w.integrate (f s.target) (elapsed / Spring.stepNs) state) Animatable.components
      ⟨SpringSpace.assemble s.initial.value (axes.map Spring.State.position), axes⟩

/-- The typed presented value. -/
def sample (s : Timeline α) (time : Nat) : α := (s.frame time).value

/-- Replace the target using a single current sample, independent of track history. -/
def retarget (s : Timeline α) (lim : Limits) (a : Animation) (time : Nat) (target : α) :
    Timeline α :=
  schedule lim a time (s.frame time) target

/-- A track presents its target at rest from the deadline onward. -/
theorem frame_end (s : Timeline α) (time : Nat) (h : s.deadline ≤ time) :
    s.frame time = .rest s.target := ite_eq_left h

/-- Before or at the start, the initial sample persists until the deadline. -/
theorem frame_initial (s : Timeline α) (time : Nat) (h : time ≤ s.startTime)
    (before : time < s.deadline) : s.frame time = s.initial := by
  rw [frame, ite_eq_right (Nat.not_le.mpr before), ite_eq_left h]

/-- Explicit precedence for instantaneous transitions. -/
theorem frame_start (s : Timeline α) :
    s.frame s.startTime = if s.duration = 0 then .rest s.target else s.initial := by
  split
  · exact s.frame_end _ (by unfold deadline; omega)
  · exact s.frame_initial _ (Nat.le_refl _) (by unfold deadline; omega)

/-- Exact continuity of the complete frame, including spring velocities.
An instantaneous replacement snaps instead. -/
theorem frame_retarget (s : Timeline α) (lim : Limits) (a : Animation) (time : Nat) (target : α) :
    (s.retarget lim a time target).frame time =
      if a.duration lim = 0 then .rest target else s.frame time :=
  frame_start (s.retarget lim a time target)

/-- After a spring retarget every component integrates from the prior
sample's actual state, including velocity and subunit remainder. -/
theorem retarget_axes (s : Timeline α) (lim : Limits) (c : Spring.Config)
    (time later : Nat) (target : α) (ht : time < later) (he : later < time + c.duration lim) :
    ((s.retarget lim (.oscillator c) time target).frame later).axes =
      (s.frame time).axes.zipWith (fun state f =>
        c.weights.integrate (f target) ((later - time) / Spring.stepNs) state)
          Animatable.components := by
  let next := s.retarget lim (.oscillator c) time target
  have h₁ : ¬ next.deadline ≤ later := Nat.not_le.mpr he
  have h₂ : ¬ later ≤ next.startTime := Nat.not_le.mpr ht
  rw [frame, ite_eq_right h₁, ite_eq_right h₂]
  rfl

end Timeline
end Anim
end LeanGtk

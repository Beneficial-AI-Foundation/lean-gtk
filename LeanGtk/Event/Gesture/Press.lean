import LeanGtk.Event.Input

/-!
# Tap, double tap and long press (Plan.md §4.6 H-6 and §5.6)

One recogniser instance observes one attempt. Start another at the next press
after a terminal result. Times come from the host monotonic clock in nanoseconds.
The movement bound uses exact squared Euclidean distance, including excursions
that return to the starting point. No timer needs to manufacture pointer input.
-/

namespace LeanGtk.Gesture.Press

/-- Select the recognition policy for an attempt. -/
inductive Kind where
  | tap | doubleTap | longPress
  deriving DecidableEq, Repr

/-- Slop is measured in 1/64 pixel units. The double interval is release to press. -/
structure Config where
  kind : Kind
  button : UInt8 := 1
  slop : Nat := 8 * 64
  tapLimit : Nat := 250000000
  doubleInterval : Nat := 300000000
  threshold : Nat := 500000000
  deriving DecidableEq, Repr

/-- Timed input, a clock wakeup, loss of ownership, or end of the stream. -/
inductive Input where
  | event (now : Nat) (e : Event)
  | tick (now : Nat)
  | cancel
  | finish
  deriving DecidableEq, Repr

/-- Timestamped pointer position. -/
structure Sample where
  time : Nat
  pos : Point
  deriving DecidableEq, Repr

/-- Squared distance in fixed-point units, with no rounding or overflow. -/
def distSq (a b : Point) : Nat :=
  (b.x.units - a.x.units).natAbs ^ 2 + (b.y.units - a.y.units).natAbs ^ 2

/-- One down and all observations through the latest sample. -/
structure Stroke where
  start : Sample
  last : Sample
  peak : Nat
  deriving DecidableEq, Repr

/-- Start tracking with zero displacement. -/
def beginStroke (a : Sample) : Stroke := ⟨a,a,0⟩

/-- Remember the greatest displacement from the initial press. -/
def record (s : Stroke) (a : Sample) : Stroke :=
  ⟨s.start,a,max s.peak (distSq s.start.pos a.pos)⟩

/-- A double tap carries both separate press-release records. -/
inductive Recognition where
  | tap (s : Stroke)
  | doubleTap (first second : Stroke)
  | longPress (s : Stroke)
  deriving DecidableEq, Repr

/-- Timing and movement limits for one tap, including equality at either limit. -/
def TapOK (c : Config) (s : Stroke) : Prop :=
  s.start.time ≤ s.last.time ∧ s.last.time ≤ s.start.time + c.tapLimit ∧
  s.peak ≤ c.slop ^ 2 ∧ distSq s.start.pos s.last.pos ≤ s.peak

instance (c : Config) (s : Stroke) : Decidable (TapOK c s) := by unfold TapOK; infer_instance

/-- Both taps must be near each other and the second must follow the first. -/
def Close (c : Config) (a b : Stroke) : Prop :=
  a.last.time ≤ b.start.time ∧ b.start.time ≤ a.last.time + c.doubleInterval ∧
  distSq a.start.pos b.start.pos ≤ c.slop ^ 2

instance (c : Config) (a b : Stroke) : Decidable (Close c a b) := by unfold Close; infer_instance

/-- Conditions enforced at the output boundary, even if supplied a foreign state. -/
def Valid (c : Config) : Recognition → Prop
  | .tap s => c.kind = .tap ∧ TapOK c s
  | .doubleTap a b => c.kind = .doubleTap ∧ TapOK c a ∧ TapOK c b ∧ Close c a b
  | .longPress s => c.kind = .longPress ∧ s.start.time + c.threshold ≤ s.last.time ∧
      s.peak ≤ c.slop ^ 2 ∧ distSq s.start.pos s.last.pos ≤ s.peak

instance (c : Config) (r : Recognition) : Decidable (Valid c r) := by
  cases r <;> simp only [Valid] <;> infer_instance

/-- Terminal states are absorbing. -/
inductive Outcome where
  | ended | cancelled | failed
  deriving DecidableEq, Repr

/-- A double tap waits between strokes without retaining a pressed pointer. -/
inductive State where
  | waiting
  | held (s : Stroke) (first : Option Stroke := none)
  | between (first : Stroke)
  | done (result : Outcome)
  deriving DecidableEq, Repr

/-- Button-specific observations. Other buttons still update the pointer position. -/
inductive Action where
  | down (a : Sample)
  | up (a : Sample)
  | move (a : Sample)
  | clock (now : Nat)
  | cancel
  | finish
  deriving DecidableEq, Repr

/-- A synthetic release is a cancellation, never a completed tap. -/
def observe (c : Config) : Input → Action
  | .finish => .finish
  | .cancel => .cancel
  | .tick t => .clock t
  | .event t e =>
    if e.raw.resets then .cancel else
    match e.raw with
    | .pointer p =>
      let a := Sample.mk t p.position
      match p.action with
      | .down b => if b = c.button then (if e.synthetic then .cancel else .down a) else .move a
      | .up b => if b = c.button then (if e.synthetic then .cancel else .up a) else .move a
      | _ => .move a
    | .scroll e => .move ⟨t,e.position⟩
    | _ => .clock t

private def fail : State × Option Recognition := (.done .failed,none)

private def during (c : Config) (s : Stroke) (first : Option Stroke) (a : Sample)
    (release : Bool) : State × Option Recognition :=
  let next := record s a
  if a.time < s.last.time ∨ next.peak > c.slop ^ 2 then fail
  else if c.kind = .longPress then
    if next.start.time + c.threshold ≤ a.time then (.done .ended,some (.longPress next))
    else if release then fail else (.held next first,none)
  else if s.start.time + c.tapLimit < a.time then fail
  else if !release then (.held next first,none)
  else if c.kind = .tap then (.done .ended,some (.tap next))
  else match first with
    | none => (.between next,none)
    | some prev => (.done .ended,some (.doubleTap prev next))

private def advance (c : Config) : State → Action → State × Option Recognition
  | .done r, _ => (.done r,none)
  | _, .cancel => (.done .cancelled,none)
  | _, .finish => fail
  | .waiting, .down a => (.held (beginStroke a) none,none)
  | .waiting, _ => (.waiting,none)
  | .held s f, .up a => during c s f a true
  | .held s f, .move a => during c s f a false
  | .held s f, .clock t => during c s f ⟨t,s.last.pos⟩ false
  | .held _ _, .down _ => fail
  | .between s, .down a =>
    if Close c s (beginStroke a) then (.held (beginStroke a) (some s),none) else fail
  | .between s, .clock t | .between s, .move ⟨t,_⟩ =>
    if t < s.last.time ∨ t > s.last.time + c.doubleInterval then fail else (.between s,none)
  | .between _, .up _ => fail

/-- A Mealy transition emits only a validated terminal result. -/
def step (c : Config) (s : State) (i : Input) : State × Option Recognition :=
  match advance c s (observe c i) with
  | (next,none) => (next,none)
  | (_,some r) => if Valid c r then (.done .ended,some r) else fail

/-- Consume a prefix, allowing the arena to inspect or resume the state. -/
def feed (c : Config) (s : State) (xs : List Input) : State :=
  xs.foldl (fun st x => (step c st x).1) s

/-- Supply a real pointer event with the configured button for tests and traces. -/
def pointer (a : Sample) (act : PointerAction) : Input :=
  .event a.time {raw := .pointer {action := act,position := a.pos}}

/-- A terminal state ignores all further inputs, including cancellation and finish. -/
@[simp] theorem done_step (c : Config) (r : Outcome) (i : Input) :
    step c (.done r) i = (.done r,none) := by simp [step,advance]

/-- A successful transition closes the entire attempt. -/
theorem sound (c : Config) (s : State) (i : Input) (r : Recognition)
    (h : (step c s i).2 = some r) :
    Valid c r ∧ (step c s i).1 = .done .ended := by
  unfold step at *
  split at h <;> simp_all [fail] <;> split at h <;> simp_all

/-- Finishing an incomplete recognition fails, leaving earlier terminal results intact. -/
theorem finish (c : Config) (s : State) :
    ∃ o, step c s .finish = (.done o,none) := by
  cases s <;> simp [step,advance,observe,fail]

/-- Cancellation never emits a gesture. -/
theorem cancel (c : Config) (s : State) :
    step c s .cancel = (match s with
      | .done o => (.done o,none)
      | _ => (.done .cancelled,none)) := by
  cases s <;> simp [step,advance,observe]

/-- No suffix can reopen a finished attempt. -/
@[simp] theorem feed_done (c : Config) (o : Outcome) (xs : List Input) :
    feed c (.done o) xs = .done o := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [feed] using ih

private theorem track (c : Config) (h : c.kind = .tap) (s : Stroke) (xs : List Sample) :
    let st := feed c (.held s none) (xs.map fun a => pointer a .move)
    st = .done .failed ∨ ∃ t, st = .held t none ∧ t.start = s.start ∧ s.peak ≤ t.peak ∧
      ∀ a ∈ xs, distSq s.start.pos a.pos ≤ t.peak := by
  induction xs generalizing s with
  | nil => exact .inr ⟨s,rfl,rfl,Nat.le_refl _,by simp⟩
  | cons a xs ih =>
    have hs : (step c (.held s none) (pointer a .move)).1 = .done .failed ∨
        (step c (.held s none) (pointer a .move)).1 = .held (record s a) none := by
      by_cases hbad : a.time < s.last.time ∨ c.slop ^ 2 < (record s a).peak <;>
        by_cases hlate : s.start.time + c.tapLimit < a.time <;>
        simp [step,pointer,observe,RawEvent.resets,advance,during,h,fail,hbad,hlate]
    simp only [List.map_cons,feed,List.foldl_cons]
    rcases hs with hs | hs
    · rw [hs]
      exact .inl (feed_done ..)
    · rw [hs]
      rcases ih (record s a) with ht | ⟨t,ht,hstart,hp,hxs⟩
      · exact .inl ht
      · refine .inr ⟨t,ht,hstart,Nat.le_trans (Nat.le_max_left ..) hp,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_trans (Nat.le_max_right ..) hp
        · exact hxs x hx

/-- On a physical press, arbitrary pointer moves and a physical release,
a tap implies that every intermediate sample stayed within slop. -/
theorem tap_path (c : Config) (h : c.kind = .tap) (a b : Sample) (xs : List Sample)
    (r : Stroke)
    (hit : (step c (feed c .waiting
      (pointer a (.down c.button) :: xs.map (fun x => pointer x .move)))
      (pointer b (.up c.button))).2 = some (.tap r)) :
    r.start = a ∧ r.last = b ∧ ∀ x ∈ xs, distSq a.pos x.pos ≤ c.slop ^ 2 := by
  have hd : (step c .waiting (pointer a (.down c.button))).1 =
      .held (beginStroke a) none := by
    simp [step,pointer,observe,RawEvent.resets,advance]
  simp only [feed,List.foldl_cons,hd] at hit
  have ht := track c h (beginStroke a) xs
  unfold feed at ht
  rcases ht with hf | ⟨t,he,ha,_,hall⟩
  · rw [hf,done_step] at hit; contradiction
  · rw [he] at hit
    have hv := (sound _ _ _ _ hit).1
    have hr : record t b = r := by
      by_cases hbad : b.time < t.last.time ∨ c.slop ^ 2 < (record t b).peak <;>
        by_cases hlate : t.start.time + c.tapLimit < b.time <;>
        simp [step,pointer,observe,RawEvent.resets,advance,during,h,fail,hbad,hlate] at hit
      split at hit <;> simp_all
    subst r
    refine ⟨ha,rfl,fun x hx => ?_⟩
    exact Nat.le_trans (hall x hx) (Nat.le_trans (Nat.le_max_left ..) hv.2.2.2.1)

/-- The converse for a press that did not move much: the first sample starts the stroke, and a release in
time and near it is recognized. -/
theorem tap_click (c : Config) (h : c.kind = .tap) (t u : Nat) (p q : PointerEvent)
    (down : p.action = .down c.button) (up : q.action = .up c.button) (after : t ≤ u)
    (soon : u ≤ t + c.tapLimit) (near : distSq p.position q.position ≤ c.slop ^ 2) :
    (step c .waiting (.event t ⟨.pointer p,false⟩)).1 = .held (beginStroke ⟨t,p.position⟩) none ∧
    (step c (.held (beginStroke ⟨t,p.position⟩) none) (.event u ⟨.pointer q,false⟩)).2.isSome := by
  have x : ¬u < t := Nat.not_lt.mpr after
  have y : ¬t + c.tapLimit < u := Nat.not_lt.mpr soon
  have z : ¬c.slop ^ 2 < distSq p.position q.position := Nat.not_lt.mpr near
  constructor
  · simp [step,observe,RawEvent.resets,advance,down]
  · simp [step,observe,RawEvent.resets,advance,during,record,beginStroke,Valid,TapOK,up,h,x,y,z,after,
      soon,near]

private theorem during_tap (c : Config) (hk : c.kind = .tap) (s : Stroke)
    (f : Option Stroke) (a : Sample) (release : Bool) (r : Stroke)
    (h : (during c s f a release).2 = some (.tap r)) :
    release = true ∧ r = record s a := by
  cases release <;> simp [during,hk,fail] at h <;>
    split at h <;> simp_all <;> split at h <;> simp_all

/-- Tap output requires the matching physical button release while held. -/
theorem tap_release (c : Config) (s : State) (i : Input) (r : Stroke)
    (h : (step c s i).2 = some (.tap r)) :
    ∃ t f a, s = .held t f ∧ observe c i = .up a ∧ r = record t a := by
  have hk := (sound _ _ _ _ h).1.1
  have ha : (advance c s (observe c i)).2 = some (.tap r) := by
    unfold step at h
    split at h <;> simp_all [fail] <;> split at h <;> simp_all
  cases he : observe c i <;> rw [he] at ha <;> cases s <;> simp [advance,fail] at ha
  all_goals first
    | have hh := during_tap c hk _ _ _ _ _ ha; simp_all
    | split at ha <;> contradiction

end LeanGtk.Gesture.Press

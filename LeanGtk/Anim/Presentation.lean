import LeanGtk.Anim.Transaction

/-!
# Per-owner presentation tracks (Plan.md §4.8 A-2, A-3, A-5, A-6, A-7 and §4.9 X-7)

Match lifetimes before calling `Tracks.update`. Compare consecutive model
targets, but retarget from the current sample of the prior trajectory.
Only active channels override the new layout. Once a deadline is reached
the layout itself supplies the exact target, including absence of a fill.
-/

namespace LeanGtk.Anim

instance (k : Attribute) : Animatable k.Value := by
  cases k <;> simp only [Attribute.Value] <;> infer_instance

instance (k : Attribute) : SpringSpace k.Value := by
  cases k <;> simp only [Attribute.Value] <;> infer_instance

/-- The five independently replaceable timelines of one matched owner.
No field retains a previous timeline or a closure over its history. -/
structure Tracks where
  target : Attributes
  frame : Option (Timeline Rect) := none
  textOrigin : Option (Timeline Point) := none
  opacity : Option (Timeline UInt8) := none
  foreground : Option (Timeline Rgba) := none
  background : Option (Timeline Rgba) := none
  diagnostic : Option Error := none
  deriving DecidableEq, Repr

namespace Tracks

/-- A typed projection of the retained timeline. -/
def get (s : Tracks) : (k : Attribute) → Option (Timeline k.Value)
  | .frame => s.frame
  | .textOrigin => s.textOrigin
  | .opacity => s.opacity
  | .foreground => s.foreground
  | .background => s.background

private def make (target : Attributes) (diagnostic : Option Error)
    (f : (k : Attribute) → Option (Timeline k.Value)) : Tracks :=
  ⟨target,f .frame,f .textOrigin,f .opacity,f .foreground,f .background,diagnostic⟩

private theorem get_make (target : Attributes) (d : Option Error)
    (f : (k : Attribute) → Option (Timeline k.Value)) (k : Attribute) :
    (make target d f).get k = f k := by
  cases k <;> rfl

/-- Exclude completed and instantaneous tracks, even between publications. -/
def live (s : Tracks) (now : Nat) (k : Attribute) : Option (Timeline k.Value) :=
  (s.get k).filter fun t => t.active now

/-- Drop completed channels. Inspect the latest request diagnostic on update,
before pruning. A later clock sample must not reissue the same diagnostic. -/
def prune (s : Tracks) (now : Nat) : Tracks := make s.target none (s.live now)

/-- Continue or retarget only a live timeline whose destination was the old
model target. Stale input is ignored even if its application key is reused. -/
def prior (previous : Option Tracks) (now : Nat) (tx : Transaction) (k : Attribute) :
    Option (Timeline k.Value) :=
  (previous.bind fun s => s.live now k).filter fun t => decide (t.target = tx.before.get k)

/-- Reducing motion cancels existing tracks as well as new requests.
Unchanged targets continue at their original deadlines. A changed target
without a positive-duration request is applied directly by the layout. -/
def replace (lim : Limits) (now : Nat) (tx : Transaction) (previous : Option Tracks)
    (k : Attribute) : Option (Timeline k.Value) :=
  if tx.reduceMotion then none
  else if tx.changed k then
    match tx.animation k with
    | none => none
    | some a =>
      if a.duration lim = 0 then none
      else
        match prior previous now tx k with
        | none => some (Timeline.start lim a now (tx.before.get k) (tx.after.get k))
        | some t => some (t.retarget lim a now (tx.after.get k))
  else prior previous now tx k

/-- Update one matched owner at a model publication. Record a parameter or
limit diagnostic once for the request, even when every duration becomes zero. -/
def update (lim : Limits) (now : Nat) (tx : Transaction) (previous : Option Tracks := none) :
    Tracks :=
  let diagnostic := if tx.channels.isEmpty then none else
    tx.request.bind fun a => (ReduceMotion.resolve tx.reduceMotion a).diagnostic lim
  make tx.after diagnostic (replace lim now tx previous)

/-- Every field uses exactly the same typed lifetime policy. -/
theorem get_update (lim : Limits) (now : Nat) (tx : Transaction) (previous : Option Tracks)
    (k : Attribute) : (update lim now tx previous).get k = replace lim now tx previous k :=
  get_make _ _ _ _

/-- Read the true model target whenever there is no active override. -/
def value (s : Tracks) (now : Nat) (k : Attribute) : k.Value :=
  match s.live now k with
  | none => s.target.get k
  | some t => t.sample now

/-- Sparse sample for the tree layer. Apply a value only where the mask is
true, preserving native style defaults and clipping on all other channels. -/
def sample (s : Tracks) (now : Nat) : (Attribute → Bool) × Attributes :=
  (fun k => (s.live now k).isSome,
   ⟨s.value now .frame,s.value now .textOrigin,s.value now .opacity,
    s.value now .foreground,s.value now .background⟩)

/-- Sampled values agree with the projected channel without casts. -/
theorem sample_get (s : Tracks) (now : Nat) (k : Attribute) :
    (s.sample now).2.get k = s.value now k := by
  cases k <;> rfl

/-- All five channel slots, in the order used by `Transaction.channels`. -/
def keys : List Attribute := [.frame,.textOrigin,.opacity,.foreground,.background]

/-- Whether this owner needs a later presentation. -/
def active (s : Tracks) (now : Nat) : Bool :=
  keys.any fun k => (s.live now k).isSome

/-- Typed timelines erased to scheduler deadlines. An absent channel or
instantaneous request contributes no demand. -/
def deadlines (s : Tracks) : List (Option Nat) :=
  keys.map fun k => (s.get k).bind fun t =>
    if t.duration = 0 then none else some t.deadline

/-- A future sample cannot revive an already completed track. -/
theorem live_prune (s : Tracks) (now later : Nat) (h : now ≤ later) (k : Attribute) :
    (s.prune now).live later k = s.live later k := by
  simp only [prune,live,get_make]
  cases s.get k with
  | none => rfl
  | some t =>
    by_cases ht : t.active now
    · simp [Option.filter,ht]
    · have he : t.active later = false := by
        simp [Timeline.active] at ht ⊢
        omega
      simp [Option.filter,ht,he]

/-- Previous state is used only for an active channel with the exact old target. -/
theorem prior_iff (s : Tracks) (now : Nat) (tx : Transaction) (k : Attribute)
    (t : Timeline k.Value) :
    prior (some s) now tx k = some t ↔
      s.get k = some t ∧ t.active now ∧ t.target = tx.before.get k := by
  simp only [prior,live,Option.bind_some,Option.filter_eq_some_iff,decide_eq_true_eq,and_assoc]

/-- Every stored channel targets the new model, including continuations. -/
theorem target_update (lim : Limits) (now : Nat) (tx : Transaction) (previous : Option Tracks)
    (k : Attribute) (t : Timeline k.Value) (h : (update lim now tx previous).get k = some t) :
    t.target = tx.after.get k := by
  rw [get_update,replace] at h
  split at h
  · contradiction
  split at h
  · split at h
    · contradiction
    split at h
    · contradiction
    split at h <;> cases h <;> rfl
  · rename_i same
    simp [Transaction.changed] at same
    have hp := (Option.filter_eq_some_iff.mp h).2
    exact (of_decide_eq_true hp).trans same

/-- Updating a live channel with a positive duration preserves the current
frame, including all component velocities, before targeting the new value. -/
theorem continue_frame (lim : Limits) (now : Nat) (tx : Transaction) (s : Tracks)
    (k : Attribute) (t : Timeline k.Value) (a : Animation)
    (hp : s.get k = some t) (hl : t.active now) (ht : t.target = tx.before.get k)
    (ha : tx.animation k = some a) (hd : 0 < a.duration lim) :
    let next := update lim now tx (some s)
    let replacement := t.retarget lim a now (tx.after.get k)
    next.live now k = some replacement ∧ replacement.frame now = t.frame now ∧
      (next.sample now).2.get k = (s.sample now).2.get k := by
  have hprev := (prior_iff s now tx k t).mpr ⟨hp,hl,ht⟩
  have hr : tx.reduceMotion = false := by
    obtain ⟨_,b,_,rfl⟩ := (tx.animation_iff k a).mp ha
    cases e : tx.reduceMotion
    · rfl
    · rw [e] at hd
      simp at hd
  have hc : tx.changed k = true := decide_eq_true ((tx.animation_iff k a).mp ha).1
  let next := update lim now tx (some s)
  let replacement := t.retarget lim a now (tx.after.get k)
  have running : replacement.active now = true := by
    simp [replacement, Timeline.active,Timeline.deadline,Timeline.retarget,Timeline.schedule,hd,
      Nat.ne_of_gt hd]
  have new : next.live now k = some replacement := by
    rw [live,Option.filter_eq_some_iff]
    refine ⟨?_,running⟩
    simp [next,get_update,replace,hr,hc,ha,Nat.ne_of_gt hd,hprev,replacement]
  have old : s.live now k = some t := Option.filter_eq_some_iff.mpr ⟨hp,hl⟩
  have eq : replacement.frame now = t.frame now := by
    unfold replacement
    rw [Timeline.frame_retarget,ite_eq_right (Nat.ne_of_gt hd)]
  refine ⟨new,eq,?_⟩
  change (next.sample now).2.get k = _
  rw [sample_get,sample_get,value,value,new,old]
  exact congrArg Frame.value eq

end Tracks
end LeanGtk.Anim

import LeanGtk.Widgets.Layer
import LeanGtk.Tree.Lifecycle
import LeanGtk.Event.Input

/-! # Passive, owner-scoped tooltips (Plan.md §4.6 H-1, R-PDF-6)

Feed validated events to `State.handle` with a candidate from the current
enabled, visible hit. Supply no candidate during a drag. Anchors use the
coordinates of the enclosing `Layer.stack`, relative to the content viewport
in a full-screen window. Call `advance` on clock wakes and after replacing
the tree. Merge `wakeAt` into the host deadline. No periodic polling is needed.
-/

namespace LeanGtk.Tooltip
variable {μ : Type}

/-- Dwell and display intervals in monotone host nanoseconds. A zero
duration disables the tooltip. A zero delay displays it immediately. -/
structure Timing where
  delay : Nat := 500000000
  duration : Nat := 5000000000
  deriving DecidableEq, Repr

/-- A label for one presented target. Only text can be supplied as content. -/
structure Target where
  id : NodeId
  title : String
  anchor : Rect
  size : Size
  key : String := "tooltip"
  side : Placement.Side := .above
  gap : Len := 4
  deriving DecidableEq, Repr

/-- Capture the current lifetime and a half-open visibility interval.
After expiry keep the identity until departure to avoid repeated popups. -/
structure Visit where
  owner : Lifecycle.Owner
  target : Target
  opens : Nat
  expires : Nat
  deriving DecidableEq, Repr

/-- One pointer visit per window. The clock cannot run backwards. -/
structure State where
  now : Nat := 0
  visit : Option Visit := none
  deriving DecidableEq, Repr

namespace State

/-- Reject expired identities, including a reappearing node at the same path. -/
def advance (s : State) (session : Lifecycle.Session μ) (time : Nat) : State :=
  ⟨max s.now time, s.visit.filter fun v =>
    Lifecycle.owner? session v.target.id == some v.owner⟩

/-- Enter a new target or refresh the anchor of the current target. Movement
within the same lifetime never postpones opening or restarts an expired visit. -/
def hover (s : State) (session : Lifecycle.Session μ) (time : Nat)
    (target : Option Target) (timing : Timing := {}) : State := Id.run do
  let now := max s.now time
  let cleared : State := {now}
  let some t := target | return cleared
  if timing.duration == 0 || t.title.trimAscii.isEmpty then return cleared
  let some owner := Lifecycle.owner? session t.id | return cleared
  if let some v := s.visit then
    if v.owner == owner && v.target.key == t.key then return ⟨now,some {v with target := t}⟩
  let opens := now + timing.delay
  return ⟨now,some ⟨owner,t,opens,opens + timing.duration⟩⟩

/-- A press, leave, scroll, key, text edit, synthetic reset or window change
dismisses the tip. Exposures repaint without changing its lifetime. -/
def handle (s : State) (session : Lifecycle.Session μ) (time : Nat)
    (event : Event) (target : Option Target) (timing : Timing := {}) : State :=
  if event.synthetic then {now := max s.now time} else
  match event.raw with
  | .pointer {action := .enter, ..} | .pointer {action := .move, ..} =>
    s.hover session time target timing
  | .window .expose => s.advance session time
  | _ => {now := max s.now time}

/-- Next change in visibility. An expired visit does not keep the host awake. -/
def wakeAt (s : State) : Option Nat := do
  let v ← s.visit
  if s.now < v.expires then some (if s.now < v.opens then v.opens else v.expires) else none

/-- An actual wake always lies strictly in the future. -/
theorem wake_future (s : State) (time : Nat) (h : s.wakeAt = some time) :
    s.now < time := by
  cases hv : s.visit with
  | none => simp [wakeAt,hv] at h
  | some v =>
    by_cases expires : s.now < v.expires <;> by_cases opens : s.now < v.opens <;>
      simp [wakeAt,hv,expires,opens] at h <;> omega

/-- Recheck the owner even if a stale state is rendered before a clock wake. -/
def visible (s : State) (session : Lifecycle.Session μ) : Option Target := do
  let v ← s.visit
  if Lifecycle.owner? session v.target.id = some v.owner ∧
      v.opens ≤ s.now ∧ s.now < v.expires then some v.target else none

/-- Every displayed title belongs to the current owner and visibility interval. -/
theorem visible_live (s : State) (session : Lifecycle.Session μ) (t : Target)
    (h : s.visible session = some t) :
    ∃ v, s.visit = some v ∧ v.target = t ∧ Lifecycle.owner? session t.id = some v.owner ∧
      v.opens ≤ s.now ∧ s.now < v.expires := by
  cases hv : s.visit with
  | none => simp [visible,hv] at h
  | some v =>
    by_cases owner : Lifecycle.owner? session v.target.id = some v.owner
    · by_cases opened : v.opens ≤ s.now <;> by_cases active : s.now < v.expires <;>
        simp [visible,hv,owner,opened,active] at h
      subst t
      exact ⟨v,rfl,rfl,owner,opened,active⟩
    · simp [visible,hv,owner] at h

/-- Append this optional passive layer to the current stack of local popovers. -/
def layer (s : State) (session : Lifecycle.Session μ) : Option (Layer μ) := do
  let t ← s.visible session
  return .tooltip t.key t.anchor t.size t.title t.side t.gap

end State
end LeanGtk.Tooltip

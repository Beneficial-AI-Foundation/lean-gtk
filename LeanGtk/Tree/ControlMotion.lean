import LeanGtk.Anim.Timeline
import LeanGtk.Tree.ControlState
import LeanGtk.Tree.Lifecycle
import LeanGtk.Tree.ToLayout
import LeanGtk.Style.Contrast

/-!
# Finite control interactions (Plan.md §4.8 A-2, A-3, A-5, §4.9 X-4, X-5, X-7)

Read targets while visiting the model layout. Compare only matching owners.
Keep a motion only while it is active. Sample it at presentation time, using
the ordinary painter when the sparse sample is absent. A checked value or a
focus owner is always semantic state, never inferred from a moving indicator.
-/

namespace LeanGtk.ControlMotion
open Anim

/-- Durations in nanoseconds for the four transitions. -/
structure Timing where
  hover : Nat := 110000000
  press : Nat := 70000000
  focus : Nat := 120000000
  toggle : Nat := 160000000
  deriving DecidableEq, Repr

/-- The state of one live control. A switch is distinguished from a checkbox
even though both are implemented by button nodes. -/
structure Target where
  owner : Lifecycle.Owner
  state : ControlState
  role : Option A11y.Role := none
  checked : Option Bool := none
  reduced : Bool := false
  hidden : Bool := false
  deriving DecidableEq, Repr

/-- Read one eligible control with the same flags as the ordinary painter.
Exclude unrelated nodes before resolving the environment or session. -/
def read {μ : Type} {lim : Limits} (session : Lifecycle.Session μ) (input : ControlInput)
    (t : LaidOut μ lim) : Result (Option Target) := do
  let button := t.source.kind == .button
  if !(button || t.source.kind == .textField || t.source.kind == .scrollView ||
      t.source.handlers.onAdjust.isSome) then return none
  let some owner := Lifecycle.owner? session t.id | return none
  let role := t.source.props.accessibilityRole
  let checked := if button && role == some .switch then t.source.props.checked else none
  let flags := input.resolve t.id t.style.disabled
  let state := if button then flags else {flags with hovered := false, pressed := false}
  return some ⟨owner,state,role,checked,← t.env.read .reduceMotion,t.style.hidden⟩

/-- Byte weights with exact endpoints. Off is zero and on is 255. -/
structure Values where
  hover : UInt8
  press : UInt8
  focus : UInt8
  toggle : UInt8
  deriving DecidableEq, Repr

private def endpoint (flag : Bool) : UInt8 := if flag then 255 else 0

/-- Static endpoint for the current semantic state. -/
def Target.values (t : Target) : Values :=
  ⟨endpoint t.state.hovered,endpoint t.state.pressed,endpoint t.state.focused,
    endpoint (t.checked.getD false)⟩

/-- Per-channel trajectories of a single lifetime. Never retains layout or handlers. -/
structure Motion where
  target : Target
  hover : Option (Timeline UInt8) := none
  press : Option (Timeline UInt8) := none
  focus : Option (Timeline UInt8) := none
  toggle : Option (Timeline UInt8) := none
  deriving DecidableEq, Repr

private def channel (lim : Limits) (now duration : Nat) (a b : UInt8)
    (old : Option (Timeline UInt8)) : Option (Timeline UInt8) :=
  let live := old.filter fun t => t.active now && t.target == a
  if a == b then live
  else if duration == 0 then none
  else
    let easing := Animation.easeOut duration
    match live with
    | none => some (Timeline.start lim easing now a b)
    | some t => some (t.retarget lim easing now b)

/-- Start, continue or replace only the channels whose flags changed.
Use no prior target for insertion. Removal drops the record outright.
Visibility, disability and reduced motion take effect without a delay. -/
def update (lim : Limits) (now : Nat) (before : Option Target) (next : Target)
    (previous : Option Motion := none) (forceReduce : Bool := false) (timing : Timing := {}) :
    Motion := Id.run do
  let some old := before | return {target := next}
  if forceReduce || next.reduced || next.state.disabled || old.state.disabled ||
      next.hidden || old.hidden || old.owner != next.owner || old.role != next.role ||
      old.checked.isSome != next.checked.isSome then return {target := next}
  let live := previous.filter fun m => m.target == old
  let a := old.values
  let b := next.values
  return { target := next
           hover := channel lim now timing.hover a.hover b.hover (live.bind (·.hover))
           press := channel lim now timing.press a.press b.press (live.bind (·.press))
           focus := channel lim now timing.focus a.focus b.focus (live.bind (·.focus))
           toggle := channel lim now timing.toggle a.toggle b.toggle (live.bind (·.toggle)) }

namespace Motion

private def channels (m : Motion) : List (Timeline UInt8) :=
  [m.hover,m.press,m.focus,m.toggle].filterMap id

/-- Collect limit diagnostics only at creation or replacement. Read before
discarding inactive records, including a zero cap. -/
def diagnostics (m : Motion) (previous : Option Motion := none) : List Error :=
  m.channels.filterMap fun t =>
    if previous.any (fun old => old.target.owner == m.target.owner && old.channels.contains t)
    then none else t.diagnostic

/-- Deadline contributions for the scheduler's heterogeneous track list. -/
def deadlines (m : Motion) : List (Option Nat) :=
  m.channels.map fun t => if t.duration = 0 then none else some t.deadline

/-- One live trajectory suffices to schedule this control. -/
def active (m : Motion) (now : Nat) : Bool := m.channels.any (·.active now)

/-- Keep only owner records with remaining frame demand. -/
def retain (m : Motion) (now : Nat) : Option Motion := if m.active now then some m else none

private def atTime (timeline : Option (Timeline UInt8)) (now : Nat) (fallback : UInt8) : UInt8 :=
  match timeline with
  | none => fallback
  | some t => if t.active now then t.sample now else fallback

/-- Sample independently so a completed channel immediately returns its
static target even when a different channel is still running. -/
def sample (m : Motion) (now : Nat) : Values :=
  let a := m.target.values
  ⟨atTime m.hover now a.hover,atTime m.press now a.press,
    atTime m.focus now a.focus,atTime m.toggle now a.toggle⟩

/-- Sparse painter lookup. Suppress stale records and give the static
painter all rendering decisions once the last channel reaches its deadline. -/
def sample? (m : Motion) (owner : Lifecycle.Owner) (now : Nat) : Option Values :=
  if m.target.owner == owner && m.active now then some (m.sample now) else none

/-- No stale lifetime can supply paint values. -/
theorem sample_owner (m : Motion) (o : Lifecycle.Owner) (now : Nat) (v : Values)
    (h : m.sample? o now = some v) : m.target.owner = o ∧ m.active now := by
  simp [sample?] at h
  exact h.1

/-- After retirement, every byte is the exact static value. -/
theorem sample_end (m : Motion) (now : Nat) (h : m.active now = false) :
    m.sample now = m.target.values := by
  have ended (t : Option (Timeline UInt8)) (mem : t ∈ [m.hover,m.press,m.focus,m.toggle])
      (v : UInt8) : atTime t now v = v := by
    cases t with
    | none => rfl
    | some t =>
      have hm : t ∈ m.channels := List.mem_filterMap.mpr ⟨some t,mem,rfl⟩
      have ht : ¬t.active now := fun ha => Bool.false_ne_true (h.symm.trans
        (List.any_eq_true.mpr ⟨t,hm,ha⟩))
      simp [atTime,ht]
  simp only [sample,ended m.hover (by simp),ended m.press (by simp),
    ended m.focus (by simp),ended m.toggle (by simp)]

end Motion

/-- IDs whose pointer, keyboard or focus bits may have changed. This bounded
list lets an input-only update avoid visiting unrelated controls. A model
change also needs to consider updated toggle values and owner lifetimes. -/
def candidates (before after : ControlInput) : List NodeId :=
  let changed := fun (x y : Option NodeId) =>
    if x == y then [] else x.toList ++ y.toList
  (changed before.hovered after.hovered ++ changed before.pressed after.pressed ++
   changed before.focused after.focused ++ changed before.keyboard after.keyboard).eraseDups

/-- Resolve the current birth before consulting a sparse list of live records.
Return none for a stale owner, removed identity or completed transition. -/
def lookup {μ : Type} (live : List Motion) (session : Lifecycle.Session μ)
    (now : Nat) (id : NodeId) : Option Values := do
  guard (!live.isEmpty)
  let owner ← Lifecycle.owner? session id
  let m ← live.find? (fun m => m.target.owner == owner)
  m.sample? owner now

/-- A sparse paint sample comes from a currently active motion with the
exact generation installed for the requested identity. -/
theorem lookup_live {μ : Type} (live : List Motion) (session : Lifecycle.Session μ)
    (now : Nat) (id : NodeId) (v : Values) (h : lookup live session now id = some v) :
    ∃ m ∈ live, Lifecycle.owner? session id = some m.target.owner ∧
      m.active now ∧ m.sample now = v := by
  simp only [lookup,bind,Option.bind] at h
  split at h
  · contradiction
  split at h
  · contradiction
  next o owner =>
    dsimp only at h
    split at h
    · contradiction
    next m found =>
      dsimp only at h
      have valid := m.sample_owner o now v h
      refine ⟨m,List.mem_of_find?_eq_some found,valid.1.symm ▸ owner,valid.2,?_⟩
      simpa [Motion.sample?,valid.1,valid.2] using h

/-- Merge the next paced wake with a pre-existing host deadline. Only the
sparse set of running controls is visited. Anchor is in host nanoseconds.
For combined scheduling, append `Motion.deadlines` to the window's list. -/
def wakeAt (live : List Motion) (time hostNow : Nat) (anchor : Option Nat) (interval : Nat)
    (existing : Option Nat := none) : Option Nat :=
  if live.any (·.active time) then
    let due := max hostNow (anchor.getD hostNow + max 1 interval)
    some (min due (existing.getD due))
  else existing

namespace Values

private def blend (a b : Rgba) (w : UInt8) : Rgba :=
  if w == 0 then a else if w == 255 then b else
    Animatable.interpolate a b (.ratio w.toNat 255)

private def mix (a b : ButtonColors) (w : UInt8) : ButtonColors :=
  if w == 0 then a else if w == 255 then b else
    ⟨blend a.foreground b.foreground w,blend a.background b.background w,
     blend a.border b.border w⟩

private def palette (v : Values) (theme : Theme) (style : ButtonStyle)
    (tint : ColorToken) : ButtonColors :=
  let base := theme.button style false tint
  let hovered := ControlState.colors {hovered := true} theme style tint
  let pressed := ControlState.colors {pressed := true} theme style tint
  mix (mix base hovered v.hover) pressed v.press

-- Interpolating both sides through an inversion can make text disappear.
-- Keep intermediate opaque button labels legible at the current fill.
private def readable (p : ButtonColors) : ButtonColors :=
  if p.background.a != 255 || WCAG.passes p.foreground p.background .text then p
  else
    let black := Rgba.ofRgb 0 0 0
    let white := Rgba.ofRgb 255 255 255
    {p with foreground := if WCAG.passes black p.background .text then black else white}

/-- Sample built-in colors before applying the painter's explicit overrides.
For a switch, pass its checked bit to interpolate the standard and prominent
styles. Honor an explicit nonmatching style. Static values always use the
ordinary control palette. -/
def colors (v : Values) (state : ControlState) (theme : Theme) (style : ButtonStyle)
    (tint : ColorToken := .accent) (checked : Option Bool := none) : ButtonColors :=
  if state.disabled || (v.hover == endpoint state.hovered && v.press == endpoint state.pressed &&
      checked.all (fun on => v.toggle == endpoint on)) then
    state.colors theme style tint
  else
    let p := if checked.any (fun on => style == (if on then .prominent else .standard)) then
      mix (v.palette theme .standard tint) (v.palette theme .prominent tint) v.toggle
    else v.palette theme style tint
    readable p

/-- Fade an inset focus ring over transparency, or a field outline from
its normal boundary color. At full focus return the original ring exactly. -/
def ring (v : Values) (focused : Rgba) (base : Rgba := .transparent) : Rgba :=
  blend base focused v.focus

/-- Toggle position between the supplied centers in logical units. Swap the
centers in a mirrored layout. The indicator cannot overshoot either center. -/
def position (v : Values) (off on : Len) : Len :=
  Animatable.interpolate off on (.ratio v.toggle.toNat 255)

/-- A moving toggle remains within its travel, including right-to-left order. -/
theorem position_bounds (v : Values) (off on : Len) :
    min off.units on.units ≤ (v.position off on).units ∧
    (v.position off on).units ≤ max off.units on.units :=
  lerp_bounds off.units on.units (.ratio v.toggle.toNat 255)

end Values

/-- At semantic endpoints the painter receives exactly its normal palette. -/
theorem Target.colors_eq (t : Target) (theme : Theme) (style : ButtonStyle) (tint : ColorToken) :
    t.values.colors t.state theme style tint t.checked = t.state.colors theme style tint := by
  cases h : t.checked <;> simp [Values.colors,values,h]

/-- Turning reduction on cancels every old trajectory, including an
unchanged target. This also covers the per-node environment setting. -/
theorem reduced (lim : Limits) (now : Nat) (before : Option Target) (next : Target)
    (previous : Option Motion) (force : Bool) (timing : Timing)
    (h : force = true ∨ next.reduced = true) :
    update lim now before next previous force timing = {target := next} := by
  cases before with
  | none => rfl
  | some old =>
    rcases h with h|h <;> simp [update,h]

/-- What a control starts to do does not depend on a private text. -/
theorem read_cover {μ : Type} {lim : Limits} (g : String → String) {a b : Lifecycle.Session μ} (same : a.Same b)
    (input : ControlInput) (t : LaidOut μ lim) : read a input (t.cover g) = read b input t := by
  have adjust : (t.source.cover g).handlers.onAdjust = t.source.handlers.onAdjust := by
    rw [Retained.cover_handlers]; rfl
  simp only [read,LaidOut.cover_source,LaidOut.cover_id,LaidOut.cover_style,LaidOut.cover_env,
    Retained.cover_kind,Retained.cover_props,adjust,same.owner]

end LeanGtk.ControlMotion

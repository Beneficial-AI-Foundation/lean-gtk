import LeanGtk.Event.Grab
import LeanGtk.Event.Focus

/-! # Executable checks on delivered input (Plan.md §4.6 H-3, H-4, H-5)

Check the actual output and next state after each step. The checks do not
run the validator or router a second time. Histories are represented by the
held buttons and a single outstanding press obligation.
-/

namespace LeanGtk.Event.Check

variable {μ : Type} {lim : Limits}

private def bounded (limits : Limits) (p : Point) : Bool :=
  p.x.units.natAbs ≤ limits.side * 64 && p.y.units.natAbs ≤ limits.side * 64

private def coordinates (limits : Limits) : RawEvent → Bool
  | .pointer p => bounded limits p.position
  | .scroll s => bounded limits s.position && bounded limits s.delta
  | .magnify m => bounded limits m.position && decide m.InRange
  | .window (.resized size) =>
    size.w.units ≥ 0 && size.h.units ≥ 0 && bounded limits ⟨size.w,size.h⟩
  | _ => true

/-- H-3. Check a delivered batch for one raw input, including suppression,
coordinate bounds, alternation and a complete repair before a reset. -/
def validation (limits : Limits) (before : Validator.State) (raw : RawEvent)
    (events : List Event) (after : Validator.State) : Bool := Id.run do
  if !decide before.held.Nodup then return false
  let mut s := before
  -- A `began` is delivered in any case: it ends an open gesture first.
  let again := match raw with | .magnify m => m.phase == .began | _ => false
  let mut real := false
  for e in events do
    if real || !coordinates limits e.raw || !decide (s.Allows e.raw) then return false
    if e.synthetic then
      if !raw.resets && !again then return false
      match e.raw with
      -- A gesture that is still open ends at its last place, before a reset or the next one.
      | .magnify _ => if [e] != Validator.cancelPinch limits before then return false
      | .pointer p =>
        if again then return false
        match p.action with
        | .up _ | .leave =>
          if e != Validator.repair limits before.last p.action then return false
        | _ => return false
      | _ => return false
    else
      if e.raw != raw.clamp limits then return false
      real := true
    s := s.advance e
  -- Session shutdown clears the last sampled position along with all other state.
  match raw with
  | .window .closed | .window .disconnected =>
    if after.last == ⟨0,0⟩ then s := { s with last := after.last }
  | _ => pure ()
  return s == after && decide after.held.Nodup &&
    real == (raw.resets || again || decide (before.Allows (raw.clamp limits))) &&
    (!raw.resets || (after.held.isEmpty && !after.inside && after.pinch.isNone))

/-- H-4. Replay target deliveries, requiring exactly one terminal signal for
the same live generation and button. Open prefixes must match the stored grab. -/
def pairing (before : Option Grab.Token) (deliveries : List (Grab.Delivery μ lim))
    (after : Option Grab.Token) : Bool := Id.run do
  let mut held := before
  for d in deliveries do
    let owner := d.recipient.owner
    if held.any (·.owner != owner) then return false
    match d.signal with
    | .down b p =>
      if held.isSome || p.action != .down b then return false
      held := some ⟨owner,b⟩
    | .up b p _ =>
      if held != some ⟨owner,b⟩ || p.action != .up b then return false
      held := none
    | .cancel b =>
      if held != some ⟨owner,b⟩ then return false
      held := none
    | .input _ | .chord _ => pure ()
    | _ => return false
  return held == after

/-- H-4. A visible press cannot outlive its physical button or its owner. -/
def liveGrab (ctx : Grab.Context μ lim) (stream : Validator.State) (grab : Grab.State μ lim) :
    Bool :=
  match grab with
  | none => true
  | some h => stream.held.contains h.button &&
    (Grab.refresh ctx h.recipient).any (fun q => q.owner == h.recipient.owner)

/-- H-5. Check focus membership, the actual stops in document order and one
complete forward and reverse cycle in the given scope, including wraparound. -/
def focus (root : LaidOut μ lim) (scope : Focus.Scope) (owner : Focus.State)
    (focusable : Retained μ → Bool := Focus.defaultFocusable) : Bool := Id.run do
  let mut expected := #[]
  for t in Focus.nodes root do
    if !t.style.hidden && !t.style.disabled && !decide t.visibleFrame.IsEmpty &&
        focusable t.source && !expected.contains t.id then
      expected := expected.push t.id
  if expected.toList != scope.order || owner.any (fun id => !expected.contains id) then
    return false
  let mut forward := scope.tabNext none
  let mut backward := scope.tabPrev none
  for i in [0:expected.size] do
    if forward != expected[i]? || backward != expected[expected.size-1-i]? then return false
    forward := scope.tabNext forward
    backward := scope.tabPrev backward
  return forward == expected[0]? && backward == expected.back?

end LeanGtk.Event.Check

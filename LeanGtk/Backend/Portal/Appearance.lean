import LeanGtk.App.Appearance
import LeanGtk.Backend.DBus.PumpHistory

/-! # Live settings service (Plan.md §3.7, §4.9, §4.10)

Give a dedicated D-Bus pump the explicit address and stable fallbacks. Apply
`initial.current` before connecting. Deliver each message as one host or
Windows appearance input after draining earlier runtime continuations. Submit
the latest complete XSETTINGS preferences when the pump can accept them,
using an empty record on manager loss. On EOF the pump emits the fallback.
On a failed step or transport deadline apply `model.fallback` and discard the
connection. Keep applying XSETTINGS directly while offline.

Watch the bus before resolving the portal. Subscribe to the pinned owner
before reading. At most one call is outstanding. Owner changes coalesce
during match operations, which Session cannot cancel. An in-flight ReadAll
can be cancelled immediately. Replay bounded signals racing its return.
-/

namespace LeanGtk.Portal.Appearance
open DBus

private def name := "org.freedesktop.portal.Desktop"
private def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩

private inductive Wait where
  | watch | resolve | add (owner : String) | read (owner : String) | remove (owner : String)

/-- One connection and its independent fallback inputs. -/
structure State where
  private mk ::
  private defaults : LeanGtk.Appearance
  private xsettings : X11.XSettings.Preferences
  private wanted : Option String := none
  private active : Option String := none
  private observed : Bool := false
  private pending : Option Wait := none
  private serial : UInt32 := 0
  private snapshot : Option Settings.Snapshot := none
  private early : Array Session.Event := #[]
  private bytes : Nat := 0

/-- Effective settings without a portal, including the latest XSETTINGS update. -/
def State.fallback (s : State) : LeanGtk.Appearance :=
  LeanGtk.Appearance.resolve {} s.xsettings s.defaults

/-- Portal layer alone, including explicit preferences equal to the default.
Use this when the display session owns the fallback sources. -/
def State.preferences (s : State) : Settings.Preferences :=
  (s.snapshot.map Settings.Snapshot.preferences).getD {}

/-- Resolve each setting separately. No preference inherits the next source. -/
def State.current (s : State) : LeanGtk.Appearance :=
  LeanGtk.Appearance.resolve s.preferences s.xsettings s.defaults

private abbrev Decision := Pump.Decision State LeanGtk.Appearance

private def send (s : State) (wait : Wait) (r : Pump.Request) : Decision :=
  {model := {s with pending := some wait,serial := 0},commands := #[.send 1 r]}

private def clear (s : State) : State := {s with snapshot := none,early := #[],bytes := 0}

private def next (s : State) : Result Decision := do
  if s.pending.isSome then return {model := s}
  if let some owner := s.active then
    if s.wanted != some owner then
      return send s (.remove owner) (.unsubscribe (← Settings.rule owner))
    if s.snapshot.isNone then
      return send s (.read owner) (.call (← Settings.readAll owner))
  else if let some owner := s.wanted then
    return send s (.add owner) (.subscribe (← Settings.rule owner))
  return {model := s}

private def changed (s : State) (owner : Option String) : Result Decision := do
  let t := {clear s with wanted := owner,observed := true}
  if let some (.read _) := s.pending then
    let d ← next {t with pending := none,serial := 0}
    return {d with commands := #[.cancel s.serial] ++ d.commands}
  next t

private def signal (lim : Limits) (s : State) (sender : String) (m : Wire.Message) :
    Result Decision := do
  if watch.accepts sender m then
    let [.atom (.string service),.atom (.string old),.atom (.string owner)] := m.body
      | return {model := s}
    if service != name || (!old.isEmpty && !Wire.validUniqueName old) ||
        (!owner.isEmpty && !Wire.validUniqueName owner) then return {model := s}
    return ← changed s (if owner.isEmpty then none else some owner)
  let some owner := s.active | return {model := s}
  if s.wanted != some owner || !(← Settings.rule owner).accepts sender m then return {model := s}
  let event := Session.Event.signal sender m
  if let some snapshot := s.snapshot then
    let .ok value := snapshot.update event | return {model := s}
    return {model := {s with snapshot := some value}}
  if let some (.read _) := s.pending then
    lim.check .eventQueue (s.early.size + 1)
    let bytes := s.bytes + (← Wire.Message.encode lim m).size
    lim.check .displayReply bytes
    return {model := {s with early := s.early.push event,bytes}}
  return {model := s}

private def receive (lim : Limits) (s : State) (event : Session.Event) : Result Decision := do
  if let .signal sender m := event then return ← signal lim s sender m
  let some op := s.pending | return {model := s}
  let serial := match event with
    | .owner n .. | .changed n .. | .returned n .. | .failed n .. => n
    | _ => 0
  if serial == 0 || serial != s.serial then return {model := s}
  let t := {s with pending := none,serial := 0}
  match op,event with
  | .watch,.changed _ r true =>
    if r == watch then return send t .resolve (.resolve name)
  | .resolve,.owner _ service owner =>
    if service == name && Wire.validUniqueName owner then
      return ← next (if s.observed then t else {t with wanted := some owner})
  | .add owner,.changed _ r true =>
    if r == (← Settings.rule owner) then return ← next {t with active := some owner}
  | .remove owner,.changed _ r false =>
    if r == (← Settings.rule owner) then return ← next {t with active := none}
  | .read owner,.returned .. =>
    if let .ok initial := Settings.ofReply owner serial event then
      let mut snapshot := initial
      for update in s.early do
        if let .ok value := snapshot.update update then snapshot := value
      return {model := {clear t with snapshot := some snapshot}}
    return ← next {clear t with wanted := none}
  | .resolve,.failed .. => return ← next t
  | .add owner,.failed .. =>
    return ← next (if s.wanted == some owner then {t with wanted := none} else t)
  | .read _,.failed .. => return ← next {clear t with wanted := none}
  | .watch,.failed .. | .remove _,.failed .. =>
    throw (.protocol "Settings" "cannot maintain portal ownership watch")
  | _,_ => pure ()
  return {model := s}

private def notify (s : State) (d : Decision) : Decision :=
  let a := d.model.current
  if a == s.current then d else {d with messages := #[a]}

/-- Dedicated pump configuration. Reserve two match rules and room for a
cancellation plus unsubscribe. Restart with the latest fallbacks on failure. -/
def config (lim : Limits) (address : Address) (xsettings : X11.XSettings.Preferences := {})
    (defaults : LeanGtk.Appearance := {}) :
    Pump.Config State X11.XSettings.Preferences LeanGtk.Appearance where
  address := address
  initial := {defaults,xsettings}
  startup s _ := .ok (send s .watch (.subscribe watch))
  issued s tag serial := if tag == 1 then {s with serial} else s
  receive s event := do return notify s (← receive lim s event)
  application s x := .ok (notify s {model := {s with xsettings := x}})
  disconnected s := if s.current == s.fallback then #[] else #[s.fallback]

/-- S-6. The changes that came before the answer to the first question wait: at most `eventQueue` signals with
`displayReply` bytes on the wire together. All else has a type of fixed size, or is one of three unique names. -/
structure State.Small (lim : Limits) (s : State) : Prop where
  private mk ::
  private count : s.early.size ≤ lim.eventQueue
  private size : s.bytes ≤ lim.displayReply

/-- How many changes wait, and their bytes on the wire. -/
def State.waiting (s : State) : Nat × Nat := (s.early.size,s.bytes)

/-- The bounds in terms of the public measure. -/
theorem State.Small.bounds {lim : Limits} {s : State} (h : s.Small lim) :
    s.waiting.1 ≤ lim.eventQueue ∧ s.waiting.2 ≤ lim.displayReply := ⟨h.count,h.size⟩

private theorem none_small {lim : Limits} {s : State} (h : s.early = #[] ∧ s.bytes = 0) : s.Small lim :=
  ⟨by rw [h.1]; exact Nat.zero_le _,by rw [h.2]; exact Nat.zero_le _⟩

private theorem next_same {s : State} {d : Decision} (ok : next s = .ok d) :
    d.model.early = s.early ∧ d.model.bytes = s.bytes := by
  simp only [next,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals (cases ok; exact ⟨rfl,rfl⟩)

private theorem next_small {lim : Limits} {s : State} {d : Decision} (h : s.Small lim) (ok : next s = .ok d) :
    d.model.Small lim := by
  obtain ⟨a,b⟩ := next_same ok
  exact ⟨a ▸ h.count,b ▸ h.size⟩

private theorem signal_small {lim : Limits} {s : State} {sender : String} {m : Wire.Message} {d : Decision}
    (h : s.Small lim) (ok : signal lim s sender m = .ok d) : d.model.Small lim := by
  simp only [signal,changed,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | (cases ok; exact h)
    | (cases ok; exact {h with})
    | exact next_small (by exact none_small ⟨rfl,rfl⟩) ok
    | (cases ok; rename_i ran; exact none_small (next_same ran))
    | (cases ok
       rename lim.check .eventQueue _ = _ => count
       rename lim.check .displayReply _ = _ => size
       refine ⟨?_,(Limits.check_eq_ok_iff ..).mp size⟩
       rw [Array.size_push]
       exact (Limits.check_eq_ok_iff ..).mp count)

private theorem receive_small {lim : Limits} {s : State} {event : Session.Event} {d : Decision}
    (h : s.Small lim) (ok : receive lim s event = .ok d) : d.model.Small lim := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | exact signal_small h ok
    | (cases ok; exact {h with})
    | exact next_small (by exact none_small ⟨rfl,rfl⟩) ok
    | exact next_small (by exact {h with}) ok
    | (cases ok; exact none_small ⟨rfl,rfl⟩)

/-- Every state of every connection to the settings portal. -/
theorem reachable_small {lim : Limits} {address : Address} {xsettings : X11.XSettings.Preferences}
    {defaults : LeanGtk.Appearance} {uid : UInt32}
    {s : Pump.State State X11.XSettings.Preferences LeanGtk.Appearance lim}
    (run : Pump.History.Reachable (config lim address xsettings defaults) uid s) : s.model.Small lim := by
  have told {s : State} {d : Decision} (h : d.model.Small lim) : (notify s d).model.Small lim := by
    unfold notify; dsimp only; split <;> exact h
  refine run.model_induction (State.Small lim) (none_small ⟨rfl,rfl⟩) ?_ ?_ ?_ ?_
  · intro _ h _ _ ok; cases ok; exact {h with}
  · intro _ h tag _; dsimp only [config]; split; exact {h with}; exact h
  · intro _ h _ _ ok; cases ok; exact told {h with}
  · intro s h event d ok
    simp only [config,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> cases ok
    exact told (receive_small h (by assumption))

end LeanGtk.Portal.Appearance

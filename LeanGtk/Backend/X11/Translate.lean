import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.X11.Keymap
import LeanGtk.Core.Scale
import LeanGtk.Event.Validate
import LeanGtk.Event.Compose
import LeanGtk.Text.Unicode.Utf8

/-! # X11 events at the core boundary (Plan.md §4.10 B-6, §4.6 H-3)

Use the generation-checked Client.Message stream. Core SendEvent packets
never authorize input. WM ClientMessage has its own protocol handler.
The event loop supplies the monotonic clock. Server timestamps are hints for matching
core auto-repeat and measuring tap duration. Host time governs activation.
-/

namespace LeanGtk.X11.Translate
open Wire

/-- The two requests for the initial keymap or after MappingNotify.
Tag replies with the current revision and install the pair together. -/
def requests (info : Setup.Info) : List Sequence.Operation :=
  [.graphics (.getKeyboardMapping info.minKeycode (info.maxKeycode - info.minKeycode + 1)),
   .graphics .getModifierMapping]

/-- Window-local translation state. Key codes occupy the 256-bit held set. -/
structure State where
  window : Ids.Handle
  scale : Scale := .one
  keymap : Option Keymap := none
  revision : Nat := 0
  held : Nat := 0
  released : Option (UInt8 × UInt32) := none
  /-- Window-local prediction of keys which must not have a printable
  companion. The live editor independently owns the right to commit. -/
  compose : Compose.State := .idle

/-- Update the whole keyboard mapping atomically. Replies superseded by
another MappingNotify cannot overwrite the latest keyboard. -/
def State.install (s : State) (info : Setup.Info) (revision : Nat)
    (keys mods : ReplyData) : Result State := do
  if revision != s.revision then return s
  let some m := Keymap.ofReplies info.minKeycode info.maxKeycode keys mods
    | throw (.protocol "X11" "invalid keyboard mapping pair")
  return {s with keymap := some m, held := 0, released := none, compose := .idle}

/-- The next translation state and the ordered raw inputs for Runtime.
An empty list still requires observing the refresh flag. -/
structure Batch where
  state : State
  events : List RawEvent := []
  refresh : Bool := false
  /-- Server group/level selection for this physical transition only. -/
  symbol : Option UInt32 := none

/-- End a keymap interval without replacing the newly installed map.
Deferred replay calls this at the original notification boundary. -/
def State.endMapping (s : State) : Batch :=
  {state := {s with held := 0,released := none,compose := .idle},
   events := s.compose.reset.events}

private def logical (scale : Scale) (px : Int) : Len := Len.ofRat ((px : Rat) / scale.factor)

private def position (s : State) (p : EventLocation) : Point :=
  ⟨logical s.scale p.x.toInt,logical s.scale p.y.toInt⟩

private def mods (s : State) (p : EventLocation) : Modifiers :=
  (s.keymap.map fun m => m.modifiers p.state).getD
    {shift := p.state &&& 1 != 0, control := p.state &&& 4 != 0}

private def one (s : State) (event : RawEvent) : Batch :=
  let next := if event.resets then {s with held := 0} else s
  let b := s.compose.feed Keymap.text? event
  {state := {next with released := none, compose := b.state}, events := b.events}

private def pointer (s : State) (p : EventLocation) (action : PointerAction) : Batch :=
  one s (.pointer ⟨action,position s p,mods s p,some p.time⟩)

private def button (s : State) (p : EventLocation) (b : UInt8) (down : Bool) : Batch :=
  if 4 ≤ b ∧ b ≤ 7 then
    if down then
      let delta : Point := match b with
        | 4 => ⟨0,-48⟩
        | 5 => ⟨0,48⟩
        | 6 => ⟨-48,0⟩
        | _ => ⟨48,0⟩
      one s (.scroll ⟨position s p,delta,mods s p,false⟩)
    else {state := {s with released := none}}
  else pointer s p (if down then .down b else .up b)

/-- Ordinary presses keep the existing physical and text pair. Local
composition instead reserves the physical key for one atomic editor
transaction. Raw subscribers still see the key, without the composed
value. No trailing commit can be delivered to a different editor. -/
def composeKey (s : State) (k : KeyEvent) : Batch :=
  match s.compose.decideKey k with
  | .pass _ =>
    let text := (Keymap.text? k).toList.map fun value => RawEvent.text (.commit value)
    {state := {s with compose := .idle},events := .key k :: text}
  | .beginEdit next =>
    {state := {s with compose := next},events := [.key {k with composition := .start}]}
  | .hold next =>
    let marker := if k.down && next != .idle then CompositionKey.continuation else .plain
    {state := {s with compose := next},events := [.key {k with composition := marker}]}
  | .commit _ | .cancel =>
    {state := {s with compose := .idle},events := [.key {k with composition := .continuation}]}

/-- A completed sequence cannot leave a second printable event in the
backend queue, even if the runtime must suspend after dispatching the key. -/
theorem composeKey_commit (s : State) (k : KeyEvent) (value : String)
    (done : s.compose.decideKey k = .commit value) :
    (composeKey s k).events = [.key {k with composition := .continuation}] ∧
    (composeKey s k).state.compose = .idle := by
  simp [composeKey,done]

private def key (s : State) (p : EventLocation) (code : UInt8) (down : Bool) : Batch := Id.run do
  let bit := 1 <<< code.toNat
  let wasDown := s.held &&& bit != 0
  let repeated := wasDown || s.released == some (code,p.time)
  let held := if down then s.held ||| bit else s.held - (s.held &&& bit)
  let released := if !down && wasDown then some (code,p.time) else none
  let next := {s with held, released}
  let some (symbol,k) := s.keymap.bind (fun m => m.select code p.state down repeated)
    | return {state := next}
  return {composeKey next k with symbol := some symbol}

private def core (lim : Limits) (s : State) : EventData → Batch
  | .key down code p true => key s p code down
  | .motion _ p true => pointer s p .move
  | .button down b p true => button s p b down
  | .crossing enter detail _ p same _ =>
    if detail == 2 || (enter && !same) then {state := s}
    else pointer s p (if enter then .enter else .leave)
  | .focus incoming _ detail mode =>
    if detail == 2 || mode == 1 || mode == 2 then {state := s}
    else one s (.window (.focus incoming))
  | .map .. => one s (.window .mapped)
  | .unmap .. => one s (.window .unmapped)
  | .destroy .. => one s (.window .closed)
  | .expose _ _ count | .graphicsExposure _ _ _ count _ =>
    if count == 0 then one s (.window .expose) else {state := s}
  | .configure _ _ _ g _ =>
    let extent := fun n : UInt16 => logical s.scale (min lim.side n.toNat)
    one s (.window (.resized ⟨extent g.width,extent g.height⟩))
  | _ => {state := s}

private def observe (lim : Limits) (s : State) : Client.Message → Batch
  | .window h n e =>
    if e.sent || h != s.window || h.kind != .window || n < h.birth ||
        Client.windowId e.data != some h.id || e.code < 2 || e.code > 34 then
      {state := s}
    else core lim s e.data
  | .mapping _ e =>
    if e.sent || e.code != 34 then {state := s}
    else match e.data with
    | .mapping request .. =>
      if request ≤ 1 then
        let b := s.endMapping
        {b with state := {b.state with keymap := none, revision := s.revision + 1},refresh := true}
      else {state := s}
    | _ => {state := s}
  | _ => {state := s}

/-- Admit only bounded, valid UTF-8 text. Core X11 contributes one scalar
from the keyboard table, never raw property or ClientMessage bytes. -/
def textOK (lim : Limits) : RawEvent → Bool
  | .text (.commit s) | .text (.preedit s _) =>
    s.utf8ByteSize ≤ lim.paragraphBytes && Utf8.validate (Utf8.encode s)
  | _ => true

/-- Translate one matched message. Send the resulting events through the
runtime's normal native input path, which applies Validator.step. -/
def step (lim : Limits) (s : State) (msg : Client.Message) : Batch :=
  let b := observe lim s msg
  {b with events := (b.events.map (RawEvent.clamp lim)).filter (textOK lim)}

/-- The post-clamp filter never bypasses either coordinate or UTF-8 checks. -/
theorem step_safe (lim : Limits) (s : State) (msg : Client.Message) (e : RawEvent)
    (mem : e ∈ (step lim s msg).events) : e.InRange lim ∧ textOK lim e := by
  obtain ⟨mapped,valid⟩ := List.mem_filter.mp mem
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp mapped
  exact ⟨RawEvent.clamp_ok _ _,valid⟩

/-- Synthetic X11 input is consumed without changing translation state. -/
theorem sent_window (lim : Limits) (s : State) (h : Ids.Handle) (n : Nat) (e : ServerEvent)
    (sent : e.sent = true) : step lim s (.window h n e) = {state := s} := by
  simp [step,observe,sent]

/-- A synthetic mapping change cannot invalidate a real keyboard. -/
theorem sent_mapping (lim : Limits) (s : State) (n : Nat) (e : ServerEvent)
    (sent : e.sent = true) : step lim s (.mapping n e) = {state := s} := by
  simp [step,observe,sent]

/-- Unrecognized wire codes never become native input. -/
theorem unknown (lim : Limits) (s : State) (h : Ids.Handle) (n : Nat) (e : ServerEvent)
    (bad : e.code < 2 ∨ 34 < e.code) : step lim s (.window h n e) = {state := s} := by
  rcases bad with lo | hi
  · simp [step,observe,lo]
  · simp [step,observe,hi]

end LeanGtk.X11.Translate

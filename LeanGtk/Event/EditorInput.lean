import LeanGtk.Text.BidiLayout
import LeanGtk.Event.Compose
import LeanGtk.Event.TextSelection
import LeanGtk.Text.EditCommands

/-! # Multiline input controller (Plan.md §4.4 T-3, §4.6 H-10)

Keep one state per enabled editor lifetime. Route keyboard and text input
only while focused. Route primary down on a real hit and subsequent samples
under capture. Call reset on focus or capture loss. The host owns clipboard,
shortcut and focus traversal policy. Plain Tab inserts a tab. Shift+Tab and
Control+Tab remain available to leave the editor in either direction.

Ordinary printable physical keys never insert their labels. They reserve
only a coalescing hint for the companion commit. X11 Compose uses the
translator's reserved key tags, with no printable companion. A direct IME
commit or paste is a separate undo step. Failed operations have no successor.

With a bidi direction, arrows follow visual stops, Home and End go to the
leading and trailing edges of the row, and vertical motion keeps the physical
column. Shift extends the logical range. Document and word commands, deletion
and undo stay in source graphemes. Coincident pointer hits use BidiLayout's
leftmost tie break. Arrows can reach both sides of a directional seam.
-/

namespace LeanGtk.EditorInput
variable {lim : Limits}

/-- The only committed document is in edits. Transient interaction state
has no callbacks, message type, font or platform resources. -/
structure State (lim : Limits) where
  edits : EditCommands.State lim
  preedit : Option (Preedit lim) := none
  compose : Compose.State := .idle
  typing : Option Char := none
  drag : Option TextSelection.Drag := none
  previous : Option (Gesture.Press.Stroke × TextSelection.UnitKind) := none
  scroll : Point := ⟨0,0⟩

namespace State

/-- Mount with a fresh history and the supplied grapheme endpoints. -/
def start (buffer : TextBuffer lim) : State lim := {edits := .start buffer}

/-- Current committed text and selection. Preedit is always separate. -/
def buffer (s : State lim) : TextBuffer lim := s.edits.buffer

/-- The selected text, empty for a caret. What may happen to it is the host's decision. -/
def selected (s : State lim) : String := s.buffer.selected

/-- Preserve the same owner's live selection, history and transient state on
a text binding echo. Pass none after remount. A replacement starts fresh.
Use a select command for an explicit selection change in unchanged text. -/
def sync (prior : Option (State lim)) (model : TextBuffer lim) : State lim :=
  match prior with
  | some s => if s.buffer.text == model.text then s else start model
  | none => start model

/-- For a changed-text callback. Selection and overlay changes still need repaint. -/
def change? (s next : State lim) : Option String :=
  if s.buffer.text == next.buffer.text then none else some next.buffer.text

/-- Finish the current typing interval and forget capture and composition.
Selection, text, previous scroll, undo and redo survive focus loss. -/
def reset (s : State lim) : State lim :=
  {edits := {history := s.edits.history},scroll := s.scroll}

/-- Reflow after a text or font change. Supply the resulting committed
layout to handle. Paint preedit separately from the committed document. -/
def layout (s : State lim) (fonts : Fallback lim) (size : Size) (fontSize : Len := 16)
    (lineHeight : Len := 0) : Result (EditorLayout lim) :=
  EditorLayout.make fonts s.buffer size fontSize lineHeight s.scroll s.edits.position.affinity

/-- Reuse matching shaping data and reveal the current endpoint. Never hit
test a different document or a layout containing the composition overlay. -/
def present (s : State lim) (cached : EditorLayout lim) (size : Size) :
    Result (EditorLayout lim) := do
  if cached.buffer.text != s.buffer.text then throw (.invalidArgument "stale editor layout")
  return (Navigate.select cached s.edits.position).resize size

/-- Use this for explicit paste, cut, replace, selection or transaction
commands. Successful commands always dismiss transient composition. -/
def command (s : State lim) (cmd : EditCommands.Command lim) : Result (State lim) :=
  (s.edits.apply cmd).map fun edits => {edits,scroll := s.scroll}

/-- Replace the selected range once. Only matching printable companions
may continue the current typing group. -/
def commit (s : State lim) (now : Nat) (value : String) : Result (State lim) :=
  if s.preedit.isNone && s.typing.any (fun c => String.singleton c == value) then
    s.command (.coalesce now (.typeText value))
  else s.command (.edit (.insert value))

/-- External input replaces local Compose. A preedit cursor counts Unicode
scalars and is clamped to the overlay. Only commit and replace can change the
history. A replacement that does not fit changes nothing at all. If it fits, it
is an undo step of its own, and one undo brings the old letter back. -/
def text (s : State lim) (now : Nat) : TextEvent → Result (State lim)
  | .commit value => s.commit now value
  | .cancel => .ok s.reset
  | .preedit value cursor =>
    if h : value.utf8ByteSize ≤ lim.paragraphBytes then
      .ok {s.reset with preedit := some ⟨value,min cursor value.length,h,Nat.min_le_right _ _⟩}
    else .error (.limitExceeded .paragraphBytes value.utf8ByteSize lim.paragraphBytes)
  | .replace old new =>
    if s.preedit.isSome || s.compose != .idle then .ok s
    else match s.buffer.exchange old new with
      | none => .ok s
      | some (first,value) => s.command (.edit (.replace first s.buffer.caret value))

private def decision (s : State lim) : Compose.Decision → Result (State lim)
  | .beginEdit next =>
    .ok {s.reset with compose := next,preedit := some ⟨"",0,Nat.zero_le _,Nat.zero_le _⟩}
  | .hold next => .ok {s with compose := next}
  | .commit value => s.command (.edit (.insert value))
  | .pass _ | .cancel => .ok s.reset

/-- Process a reserved physical key without inserting a printable fallback.
A continuation cannot begin a new sequence on a replacement editor. -/
def reserved (s : State lim) (k : KeyEvent) : Result (State lim) :=
  match k.composition with
  | .plain => .ok s
  | .start =>
    if s.compose == .idle && s.preedit.isSome then .ok s
    else s.decision (Compose.State.idle.decideKey k)
  | .continuation =>
    if s.compose == .idle then .ok s else s.decision (s.compose.decideKey k)

private def editing (k : KeyEvent) (now : Nat) : Option (EditCommands.Command lim) := do
  let m := k.modifiers
  guard (!m.alt && !(m.control && m.meta))
  let primary := m.control || m.meta
  match k.logical with
  | .enter => if primary then none else some (.edit .newline)
  | .tab => if primary || m.shift then none else some (.edit .tab)
  | .backspace =>
    if primary then some (.edit (.deleteWord .backward)) else some (.coalesce now .backspace)
  | .delete =>
    if primary then some (.edit (.deleteWord .forward)) else some (.coalesce now .deleteForward)
  | .character c =>
    guard (primary && !k.repeat)
    if c.toLower == 'z' then some (if m.shift then .redo else .undo)
    else if c.toLower == 'y' && !m.shift then some .redo
    else none
  | _ => none

private def hint (k : KeyEvent) : Option Char := do
  guard (!k.modifiers.control && !k.modifiers.meta && !k.modifiers.alt)
  match k.logical with
  | .space => some ' '
  | .character c => some c
  | _ => none

private def visualRange (b : BidiLayout lim) : TextSelection.RangeAt lim := fun e unit p =>
  Id.run do
    let fallback := (e.buffer.caret,e.buffer.caret,e.affinity)
    if unit == .boundary then
      let some stop := b.hit p | return fallback
      return (stop.index,stop.index,stop.affinity)
    let point := p + b.scroll
    let index := (point.y.units / b.source.metrics.height.units).toNat
    let some row := b.rows[min index (b.rows.size-1)]? | return fallback
    let line := row.source
    if unit == .line || line.clusters.isEmpty then
      return (line.start,line.start+line.clusters.length,.upstream)
    -- Pick the visual cell under either half of the glyph. Never use the
    -- adjacent logical boundary as a proxy across a directional seam.
    let cells := row.cells.filter (fun c => c.right > c.left)
    let hit := cells.find? (fun c => point.x < c.right) <|> cells.back?
    let (a,z) := Navigate.wordRangeAt e.buffer ((hit.map (·.index)).getD line.start)
    return (a,z,.upstream)

private def vertical (b : BidiLayout lim) (dir : EditDirection) (rows : Nat)
    (preferred : Option Len) : Option (BidiLayout.Stop × Option Len) := do
  let here ← b.current
  let x := preferred.getD here.point.x
  let height := b.source.metrics.height
  let row := if dir == .backward then b.row - rows else min (b.row + rows) (b.rows.size-1)
  let y : Len := ⟨row * height.units + height.units / 2⟩
  return (← b.hit (⟨x,y⟩ - b.scroll),some x)

private def visualMotion (b : BidiLayout lim) (e : EditorLayout lim)
    (motion : Navigate.Motion) (extend : Bool) (preferred : Option Len) :
    Navigate.ResultPosition := Id.run do
  let dest : Option (BidiLayout.Stop × Option Len) := match motion with
    | .cluster dir => (b.move dir extend).current.map (·,none)
    | .vertical dir => vertical b dir 1 preferred
    | .page dir =>
      let rows := e.viewport.h.units.toNat / b.source.metrics.height.units.toNat
      vertical b dir (max 1 rows) preferred
    | .lineEdge dir => do
      let row ← b.rows[b.row]?
      let stops := row.stops
      let left := (dir == .backward) != row.rtl
      return (← if left then stops[0]? else stops.back?,none)
    | _ => none
  let some (stop,column) := dest | return Navigate.target e motion extend preferred
  return ⟨if extend then e.buffer.anchor else stop.index,stop.index,stop.affinity,column⟩

private def choose (s : State lim) (layout : EditorLayout lim) (size : Size)
    (input : TextSelection.Input) (bidi : Option Bidi.Direction) : Result (State lim) := do
  let start : TextSelection.State lim := {
    layout := ← s.present layout size, column := s.edits.position.column
    drag := s.drag, previous := s.previous}
  let visual ← bidi.mapM fun dir => BidiLayout.ofEditor {start.layout with scroll := s.scroll} dir
  let next : TextSelection.State lim := match visual,input with
    | some b,.navigate motion extend =>
      let pos := visualMotion b start.layout motion extend start.column
      {layout := Navigate.select start.layout pos,column := pos.column}
    | some b,_ => start.stepWith input (visualRange b)
    | none,_ => start.step input
  let b := next.layout.buffer
  let pos : Navigate.ResultPosition := ⟨b.anchor,b.caret,next.layout.affinity,next.column⟩
  let scroll := match visual with
    | none => next.layout.scroll
    | some v => (v.place pos.caret pos.affinity).scroll
  return {edits := s.edits.select pos,drag := next.drag,previous := next.previous,scroll}

/-- A true flag consumes the physical key. Keep the returned state even
when passing a key to shortcut routing. Releases preserve local Compose.
While an external IME owns the overlay, Escape cancels and navigation or
editing keys do not modify the underlying selection. -/
def key (s : State lim) (layout : EditorLayout lim) (now : Nat) (size : Size)
    (k : KeyEvent) (bidi : Option Bidi.Direction := none) : Result (State lim × Bool) := do
  if !k.down then return (s,false)
  if k.composition != .plain then return (← s.reserved k,true)
  let s := if s.compose != .idle then s.reset else {s with typing := none}
  if k.logical == .tab && (k.modifiers.shift || k.modifiers.control || k.modifiers.meta) then
    return (s.reset,false)
  if s.preedit.isSome then return (if k.logical == .escape then s.reset else s,true)
  if let some cmd := editing k now then return (← s.command cmd,true)
  if let some input := TextSelection.key k then return (← s.choose layout size input bidi,true)
  return ({s with typing := hint k},false)

/-- Accept a validated event. The caller supplies the committed layout and
the actual presented origin and extent. Ignore synthetic content. A repaired
release clears capture without applying a fabricated endpoint. -/
def handle (s : State lim) (layout : EditorLayout lim) (now : Nat)
    (origin : Point) (size : Size) (e : Event) (bidi : Option Bidi.Direction := none) :
    Result (State lim × Bool) := do
  if e.raw.resets then return (s.reset,false)
  if e.synthetic then
    if let .pointer {action := .up 1,..} := e.raw then
      if s.drag.isSome then return (s.reset,false)
    return (s,false)
  match e.raw with
  | .text event => return (← s.text now event,true)
  | .key k => s.key layout now size k bidi
  | .pointer p =>
    let some input := TextSelection.event now origin size e | return (s,false)
    match p.action,s.drag with
    | .down 1,none | .move,some _ | .up 1,some _ => pure ()
    | _,_ => return (s,false)
    return (← s.choose layout size input bidi,true)
  | _ => return (s,false)

/-- Process a text batch from one host sample, stopping at the first error. -/
def run (s : State lim) (now : Nat) (events : List TextEvent) : Result (State lim) :=
  events.foldlM (fun current event => current.text now event) s

/-- A successful command applies exactly once to the authoritative history. -/
theorem command_ok {s t : State lim} {cmd : EditCommands.Command lim}
    (h : s.command cmd = .ok t) :
    s.edits.apply cmd = .ok t.edits ∧ t.preedit = none ∧ t.compose = .idle := by
  unfold command at h
  cases he : s.edits.apply cmd with
  | error err => simp [he,Except.map] at h
  | ok next =>
    rw [he] at h
    cases h
    exact ⟨rfl,rfl,rfl⟩

/-- Coalescing affects history only. Every commit runs one exact insertion. -/
theorem commit_ok {s t : State lim} {now : Nat} {value : String}
    (h : s.text now (.commit value) = .ok t) :
    s.buffer.apply (.insert value) = .ok t.buffer ∧ t.preedit = none ∧ t.compose = .idle := by
  rw [text,commit] at h
  split at h
  · obtain ⟨applied,clear⟩ := command_ok h
    exact ⟨(s.edits.coalesce_ok _ _ _ applied).1,clear⟩
  · obtain ⟨applied,clear⟩ := command_ok h
    exact ⟨(s.edits.edit_ok _ _ applied).1,clear⟩

/-- Replacing the preedit preserves every committed snapshot and scroll. -/
theorem preedit_ok {s t : State lim} {now cursor : Nat} {value : String}
    (h : s.text now (.preedit value cursor) = .ok t) :
    t.reset = s.reset ∧ ∃ p, t.preedit = some p ∧ p.text = value ∧
      p.cursor = min cursor value.length := by
  rw [text] at h
  split at h
  · cases h; exact ⟨rfl,_,rfl,rfl,rfl⟩
  · contradiction

/-- Successful text batches without replacements apply only the committed
insertions, in order. -/
theorem run_buffer {s t : State lim} {now : Nat} {xs : List TextEvent}
    (plain : ∀ e ∈ xs, e.replaces = false)
    (h : s.run now xs = .ok t) :
    (TextInput.commands xs).foldlM TextBuffer.apply s.buffer = .ok t.buffer := by
  unfold run at h
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons e xs ih =>
    rw [List.foldlM_cons] at h
    cases he : s.text now e with
    | error err => simp [he,bind,Except.bind] at h
    | ok mid =>
      rw [he] at h
      have rest := ih (fun e m => plain e (by simp [m])) h
      cases e with
      | commit value =>
        change (Edit.insert value :: TextInput.commands xs).foldlM _ _ = _
        rw [List.foldlM_cons,(commit_ok he).1]
        exact rest
      | preedit value cursor =>
        have same : mid.buffer = s.buffer := by
          change mid.reset.buffer = s.reset.buffer
          rw [(preedit_ok he).1]
        rw [same] at rest
        exact rest
      | cancel => cases he; exact rest
      | replace old new => exact absurd (plain _ List.mem_cons_self) (by simp [TextEvent.replaces])

/-- A composition-only stream preserves the original committed history
and scroll, even after repeated replacements and cancellations. -/
theorem cancel_run {s t : State lim} {now : Nat} {xs : List TextEvent}
    (empty : TextInput.commands xs = []) (plain : ∀ e ∈ xs, e.replaces = false) (h : s.run now xs = .ok t) :
    t.text now .cancel = .ok s.reset := by
  unfold run at h
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons e xs ih =>
    rw [List.foldlM_cons] at h
    cases he : s.text now e with
    | error err => simp [he,bind,Except.bind] at h
    | ok mid =>
      rw [he] at h
      cases e with
      | commit value => contradiction
      | preedit value cursor =>
        rw [← (preedit_ok he).1]
        exact ih empty (fun e m => plain e (by simp [m])) h
      | cancel => cases he; exact ih (s := s.reset) empty (fun e m => plain e (by simp [m])) h
      | replace old new => exact absurd (plain _ List.mem_cons_self) (by simp [TextEvent.replaces])

/-- A live reserved completion takes the same success or error path as a
single standalone insertion. No companion text event is needed. -/
theorem composed (s : State lim) (k : KeyEvent) (value : String)
    (live : s.compose ≠ .idle) (tag : k.composition = .continuation)
    (done : s.compose.decideKey k = .commit value) :
    s.reserved k = s.command (.edit (.insert value)) := by
  simp [reserved,tag,live,done,decision]

end State
end LeanGtk.EditorInput

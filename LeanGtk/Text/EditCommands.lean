import LeanGtk.Text.Fast.Grapheme
import LeanGtk.Text.Fast.Insert
import LeanGtk.Text.Navigate

/-! # Multiline editing transactions (Plan.md §3.7, §4.4 T-3)

Snapshots include selection direction, wrap affinity and the preferred column.
A text change starts a step unless explicitly coalesced. A transaction applies
its edits in order and records only the final snapshot. A rejected command or
transaction returns an error without a successor. An unchanged buffer records
nothing, preserves redo and ends the typing group. Selection and movement
end a group but stay out of undo history.

The zipper follows EditHistory, extended to store presentation positions.
Undo and redo share one capacity. With zero capacity edits still take effect
and increment evictions, while both history directions stay empty.
-/

namespace LeanGtk.EditCommands

attribute [local csimp] LeanGtk.TextBuffer.apply_eq_applyFast LeanGtk.Unicode.lineBreak_eq_fast
variable {lim : Limits}

/-- Content operations. Use insert for a complete paste or IME commit, and
typeText for keyboard input eligible for coalescing. Cut is deletion only.
Clipboard effects and their authorization belong to the caller. -/
inductive Change where
  | insert (text : String)
  | typeText (text : String)
  | newline
  | tab
  | cut
  | backspace
  | deleteForward
  | deleteWord (direction : EditDirection)
  | replace (anchor caret : Nat) (text : String)
  deriving DecidableEq, Repr

/-- A nonempty atomic edit group. Later commands see the re-segmented
result of earlier commands, including a merged grapheme at the splice. -/
structure Transaction where
  first : Change
  rest : List Change := []
  deriving DecidableEq, Repr

/-- Apply exactly one content operation in grapheme coordinates. -/
def Change.run (op : Change) (b : TextBuffer lim) : Result (TextBuffer lim) :=
  match op with
  | .insert text | .typeText text => b.apply (.insert text)
  | .newline => b.apply (.insert "\n")
  | .tab => b.apply (.insert "\t")
  | .cut => b.apply (.insert "")
  | .backspace => b.apply .deleteBackward
  | .deleteForward => b.apply .deleteForward
  | .deleteWord d => do
    let selected ← if b.anchor == b.caret then b.apply (.move .word d true) else pure b
    selected.apply (.insert "")
  | .replace a c text => (b.select a c).apply (.insert text)

/-- All-or-nothing evaluation. No intermediate history is retained. -/
def Transaction.run (tx : Transaction) (b : TextBuffer lim) : Result (TextBuffer lim) := do
  tx.rest.foldlM (fun current op => op.run current) (← tx.first.run b)

/-- The entire recoverable position, including the active side of a soft wrap. -/
structure Snapshot (lim : Limits) where
  buffer : TextBuffer lim
  affinity : Affinity := .downstream
  column : Option Len := none

/-- One history entry per committed group. The nearest snapshots are first. -/
structure History (lim : Limits) where
  current : Snapshot lim
  past : List (Snapshot lim) := []
  future : List (Snapshot lim) := []
  evictions : Nat := 0
  bounded : past.length + future.length ≤ lim.undo

namespace History

/-- Open a new transaction, discarding any abandoned redo branch. -/
def push (h : History lim) (now : Snapshot lim) : History lim :=
  if room : 0 < lim.undo then
    ⟨now,h.current :: h.past.take (lim.undo - 1),[],
      if h.past.length == lim.undo then h.evictions + 1 else h.evictions,
      by simp only [List.length_cons,List.length_take,List.length_nil]; omega⟩
  else ⟨now,[],[],h.evictions+1,Nat.zero_le _⟩

/-- Navigate back one group without eviction. -/
def undo : History lim → History lim
  | ⟨now,prev :: rest,future,n,h⟩ =>
    ⟨prev,rest,now :: future,n,by simp only [List.length_cons] at *; omega⟩
  | h => h

/-- Reapply an undone group without re-executing application code. -/
def redo : History lim → History lim
  | ⟨now,past,next :: rest,n,h⟩ =>
    ⟨next,now :: past,rest,n,by simp only [List.length_cons] at *; omega⟩
  | h => h

/-- A fresh group restores the exact pre-edit position, including when full. -/
theorem undo_push (h : History lim) (b : Snapshot lim) (room : 0 < lim.undo) :
    (h.push b).undo.current = h.current := by simp [push,room,undo]

/-- Redo of an available undo restores the whole zipper. -/
theorem redo_undo (h : History lim) (available : h.past ≠ []) : h.undo.redo = h := by
  obtain ⟨now,past,future,n,le⟩ := h
  cases past <;> first | rfl | exact False.elim (available rfl)

/-- Undo of an available redo restores the whole zipper. -/
theorem undo_redo (h : History lim) (available : h.future ≠ []) : h.redo.undo = h := by
  obtain ⟨now,past,future,n,le⟩ := h
  cases future <;> first | rfl | exact False.elim (available rfl)

end History

/-- Only consecutive typing or deletion in the same direction may merge. -/
inductive Family where
  | typing | backward | forward
  deriving DecidableEq, Repr

/-- Open coalescing interval, with a monotone host time in nanoseconds. -/
structure Group where
  family : Family
  time : Nat
  deriving DecidableEq, Repr

/-- Selection, navigation and editing share one position and history. -/
structure State (lim : Limits) where
  history : History lim
  group : Option Group := none

/-- The complete editor vocabulary. Independent changes and batches are
exactly undoable. A coalesced continuation shares its group's undo point. -/
inductive Command (lim : Limits) where
  | edit (change : Change)
  | transaction (tx : Transaction)
  | coalesce (now : Nat) (change : Change)
  | select (position : Navigate.ResultPosition)
  | move (layout : EditorLayout lim) (motion : Navigate.Motion) (extend : Bool := false)
  | undo | redo | stop

namespace State

/-- Begin a fresh editing session, preserving the supplied selection. -/
def start (b : TextBuffer lim) : State lim :=
  {history := ⟨{buffer := b},[],[],0,Nat.zero_le _⟩}

/-- The selected text and the insertion point come from the current buffer. -/
def buffer (s : State lim) : TextBuffer lim := s.history.current.buffer

/-- Project current endpoints for EditorLayout or a selection adapter. -/
def position (s : State lim) : Navigate.ResultPosition :=
  ⟨s.buffer.anchor,s.buffer.caret,s.history.current.affinity,s.history.current.column⟩

private def newline (c : Char) : Bool :=
  let cls := Unicode.lineBreak c.toNat
  cls == "BK" || cls == "CR" || cls == "LF" || cls == "NL" || c == '\t'

private def candidate (s : State lim) (now : Nat) (op : Change) : Option Group := do
  guard (s.buffer.anchor == s.buffer.caret)
  match op with
  | .typeText text =>
    guard (!text.isEmpty && !text.any newline)
    return ⟨.typing,now⟩
  | .backspace => return ⟨.backward,now⟩
  | .deleteForward => return ⟨.forward,now⟩
  | _ => none

/-- Require a live step, no redo branch, the same family and at most 750 ms
since the previous operation. A backward clock starts a fresh group. -/
def joins (s : State lim) (candidate : Option Group) : Bool :=
  !s.history.past.isEmpty && s.history.future.isEmpty &&
    match s.group,candidate with
    | some a,some b =>
      a.family == b.family && a.time ≤ b.time && b.time ≤ a.time + 750000000
    | _,_ => false

/-- Replacing selected content by itself can still change the selection. -/
def changed (s : State lim) (b : TextBuffer lim) : Bool :=
  b.text != s.buffer.text || b.anchor != s.buffer.anchor || b.caret != s.buffer.caret

private def commit (s : State lim) (b : TextBuffer lim) (group : Option Group) : State lim :=
  if !s.changed b then {history := s.history}
  else if s.joins group then {history := {s.history with current := {buffer := b}},group}
  else {history := s.history.push {buffer := b},group}

/-- Set both endpoints without recording a text mutation. -/
def select (s : State lim) (p : Navigate.ResultPosition) : State lim :=
  let snapshot : Snapshot lim := ⟨s.buffer.select p.anchor p.caret,p.affinity,p.column⟩
  {history := {s.history with current := snapshot}}

/-- Execute a single editor command. Reuse shape data only for a matching
document and restore the model's current endpoints before any movement. -/
def apply (s : State lim) (command : Command lim) : Result (State lim) :=
  match command with
  | .edit op => (op.run s.buffer).map fun b => s.commit b none
  | .transaction tx => (tx.run s.buffer).map fun b => s.commit b none
  | .coalesce now op => (op.run s.buffer).map fun b => s.commit b (s.candidate now op)
  | .select p => .ok (s.select p)
  | .move layout motion extend =>
    if layout.buffer.text != s.buffer.text then .error (.invalidArgument "stale editor layout")
    else .ok (s.select (Navigate.target (Navigate.select layout s.position)
      motion extend s.history.current.column))
  | .undo => .ok {history := s.history.undo}
  | .redo => .ok {history := s.history.redo}
  | .stop => .ok {history := s.history}

/-- The coalescing decision for a successful, content-changing command. -/
def continues (s : State lim) (now : Nat) (op : Change) : Bool :=
  s.joins (s.candidate now op)

private theorem same (s : State lim) (b : TextBuffer lim) (h : s.changed b = false) :
    s.buffer = b := by
  simp [changed] at h
  generalize s.buffer = p at *
  obtain ⟨text,gs,a,c,_,seg,_,_⟩ := b
  obtain ⟨txt,cs,i,j,_,eq,_,_⟩ := p
  simp at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  subst gs cs
  rfl

private theorem joins_none (s : State lim) : s.joins none = false := by
  cases hg : s.group <;> simp [joins,hg]

private theorem fresh (s : State lim) (b : TextBuffer lim) :
    (s.commit b none).buffer = b ∧
    (if s.changed b then
      ∀ _ : 0 < lim.undo, (s.commit b none).history.undo.current = s.history.current
     else (s.commit b none).history = s.history) := by
  cases h : s.changed b
  · simp [commit,h,buffer]; exact same s b h
  · simp only [commit,h,joins_none,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    exact ⟨by unfold buffer; dsimp only; unfold History.push; split <;> rfl,
      fun room => s.history.undo_push _ room⟩

/-- Undo of a successful, independent edit restores the exact starting
position. A no-op instead preserves every history entry. -/
theorem edit_ok (s t : State lim) (op : Change) (h : s.apply (.edit op) = .ok t) :
    op.run s.buffer = .ok t.buffer ∧
    (if s.changed t.buffer then
      ∀ _ : 0 < lim.undo, t.history.undo.current = s.history.current
     else t.history = s.history) := by
  simp only [apply,Except.map] at h
  split at h <;> try contradiction
  rename_i b ok
  cases h
  rw [(s.fresh b).1]
  exact ⟨ok,(s.fresh b).2⟩

/-- An explicit group executes in full and has a single undo point. -/
theorem transaction_ok (s t : State lim) (tx : Transaction)
    (h : s.apply (.transaction tx) = .ok t) :
    tx.run s.buffer = .ok t.buffer ∧
    (if s.changed t.buffer then
      ∀ _ : 0 < lim.undo, t.history.undo.current = s.history.current
     else t.history = s.history) := by
  simp only [apply,Except.map] at h
  split at h <;> try contradiction
  rename_i b ok
  cases h
  rw [(s.fresh b).1]
  exact ⟨ok,(s.fresh b).2⟩

private theorem extend_group (h : History lim) (b : Snapshot lim) (past : h.past ≠ []) :
    ({h with current := b} : History lim).undo.current = h.undo.current := by
  obtain ⟨now,prev,redo,n,le⟩ := h
  cases prev <;> first | rfl | exact False.elim (past rfl)

/-- A coalesced continuation keeps the previous undo point and retained
history. A fresh operation starts its own exact step, including at capacity. -/
theorem coalesce_ok (s t : State lim) (now : Nat) (op : Change)
    (h : s.apply (.coalesce now op) = .ok t) :
    op.run s.buffer = .ok t.buffer ∧
    (if s.changed t.buffer then
      if s.continues now op then
        t.history.past = s.history.past ∧ t.history.future = [] ∧
        t.history.undo.current = s.history.undo.current
      else ∀ _ : 0 < lim.undo, t.history.undo.current = s.history.current
     else t.history = s.history) := by
  simp only [apply,Except.map] at h
  split at h <;> try contradiction
  rename_i b ok
  cases h
  cases change : s.changed b with
  | false =>
    have eq := same s b change
    subst b
    simp [commit,change,ok,buffer] at *
  | true =>
    simp only [commit,change,Bool.not_true,Bool.false_eq_true,↓reduceIte,continues]
    split
    · rename_i merge
      have hm := merge
      simp only [joins,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at hm
      change op.run s.buffer = .ok b ∧ (if s.changed b then _ else _)
      rw [ite_eq_left change]
      exact ⟨ok,rfl,hm.1.2,extend_group s.history _ (by simpa using hm.1.1)⟩
    ·
      have eq : (s.history.push {buffer := b}).current.buffer = b := by
        unfold History.push; split <;> rfl
      simp only [buffer,eq,change,↓reduceIte]
      exact ⟨ok,fun room => s.history.undo_push _ room⟩

end State
end LeanGtk.EditCommands

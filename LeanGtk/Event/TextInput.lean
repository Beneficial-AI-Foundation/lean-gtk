import LeanGtk.Event.Input
import LeanGtk.Text.History

/-!
# Text composition (Plan.md §4.6 H-10, §4.4 T-3)

The editor holds one committed history. Pre-edit replaces a separate overlay at
the current selection. Cancellation drops the overlay without making an undo
entry. Each commit executes a single insertion, even when multiple commits have
identical text. The IME reports scalar cursors, whereas the editor's selection
continues to count graphemes.
-/

namespace LeanGtk

/-- Uncommitted input from the platform, with a cursor in Unicode scalars. -/
structure Preedit (lim : Limits) where
  text : String
  cursor : Nat
  bounded : text.utf8ByteSize ≤ lim.paragraphBytes
  cursor_le : cursor ≤ text.length

/-- Committed undo history and optional transient composition. -/
structure TextInput (lim : Limits) where
  history : EditHistory lim
  composition : Option (Preedit lim) := none
  /-- Inhibit clipboard export for the entire lifetime of a secret editor. -/
  secret : Bool := false

namespace TextInput

variable {lim : Limits}

/-- Begin editing with the supplied committed buffer and no overlay. -/
def start (b : TextBuffer lim) : TextInput lim := { history := .start b }

/-- Current committed text and selection, excluding the pre-edit overlay. -/
def buffer (s : TextInput lim) : TextBuffer lim := s.history.current

/-- Dismiss any transient composition without changing the editor. -/
def cancel (s : TextInput lim) : TextInput lim := { s with composition := none }

/-- Apply a single editing command and clear the composition on success. -/
def edit (s : TextInput lim) (command : Edit) : Result (TextInput lim) :=
  (s.history.apply command).map fun h => { history := h, secret := s.secret }

/-- Consume one decoded text event. Reject oversized pre-edits before retaining
them. Saturate an out-of-range IME cursor to the end of the overlay. -/
def step (s : TextInput lim) : TextEvent → Result (TextInput lim)
  | .commit text => s.edit (.insert text)
  | .preedit text cursor =>
    if h : text.utf8ByteSize ≤ lim.paragraphBytes then
      .ok { s with composition := some ⟨text, min cursor text.length, h, Nat.min_le_right _ _⟩ }
    else .error (.limitExceeded .paragraphBytes text.utf8ByteSize lim.paragraphBytes)
  | .cancel => .ok s.cancel

/-- Route text events and cancel on focus loss or window teardown. Other
events, including ordinary key presses, cannot insert characters here. -/
def handle (s : TextInput lim) (event : Event) : Result (TextInput lim) :=
  match event.raw with
  | .text e => s.step e
  | raw => .ok (if raw.resets then s.cancel else s)

/-- Process the entire stream in order, returning the first editing error. -/
def run (s : TextInput lim) (xs : List TextEvent) : Result (TextInput lim) :=
  xs.foldlM step s

/-- Reference projection, one insertion per commit and no other commands. -/
def commands (xs : List TextEvent) : List Edit :=
  xs.filterMap fun e => match e with
    | .commit text => some (.insert text)
    | _ => none

/-- Each commit is one insertion, with the same limit error on failure. -/
theorem commit (s : TextInput lim) (text : String) :
    s.step (.commit text) =
      (s.history.apply (.insert text)).map (fun h => { history := h, secret := s.secret }) := rfl

/-- A successful commit has no pre-edit left. The new history is precisely
the previous history with the one successful edit recorded. -/
theorem commit_ok {s next : TextInput lim} {text : String}
    (h : s.step (.commit text) = .ok next) :
    next.composition = none ∧ s.buffer.apply (.insert text) = .ok next.buffer ∧
    next.history = s.history.record next.buffer := by
  rw [commit, EditHistory.apply] at h
  cases he : s.history.current.apply (.insert text) with
  | error e => simp [he, Except.map] at h
  | ok b =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst next
    have hr : (s.history.record b).current = b := by
      unfold EditHistory.record
      split <;> rfl
    simp only [buffer, hr, he, and_self]

/-- A commit splices exactly its payload into the selected grapheme range. -/
theorem commit_text {s next : TextInput lim} {text : String}
    (h : s.step (.commit text) = .ok next) :
    next.buffer.text = s.buffer.slice 0 s.buffer.start ++ text ++
      s.buffer.slice s.buffer.stop s.buffer.length :=
  TextBuffer.insert_text (commit_ok h).2.1

/-- Input-loss barriers always drop the overlay, without sending an edit. -/
theorem handle_reset (s : TextInput lim) (e : Event) (h : e.raw.resets = true) :
    s.handle e = .ok s.cancel := by
  unfold handle
  cases hr : e.raw <;> simp [hr, RawEvent.resets] at h ⊢
  simp [h]

/-- Replacing the composition preserves even selection direction and redo history. -/
theorem preedit {s next : TextInput lim} {text : String} {cursor : Nat}
    (h : s.step (.preedit text cursor) = .ok next) :
    next.history = s.history ∧
    ∃ p, next.composition = some p ∧ p.text = text ∧ p.cursor = min cursor text.length := by
  rw [step] at h
  split at h
  · cases h; exact ⟨rfl, _, rfl, rfl, rfl⟩
  · contradiction

/-- All successful streams have exactly the history obtained by applying only
their commits once each, in order, to the previous history. -/
theorem run_history (s next : TextInput lim) (xs : List TextEvent)
    (h : s.run xs = .ok next) :
    (commands xs).foldlM EditHistory.apply s.history = .ok next.history := by
  unfold run at h
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons e xs ih =>
    rw [List.foldlM_cons] at h
    cases he : s.step e with
    | error err => simp [he, bind, Except.bind] at h
    | ok mid =>
      rw [he] at h
      have rest := ih mid h
      cases e with
      | commit text =>
        have hc := commit_ok he
        have hedit : s.history.apply (.insert text) = .ok mid.history := by
          rw [EditHistory.apply, ← buffer, hc.2.1, hc.2.2]; rfl
        change (Edit.insert text :: commands xs).foldlM _ _ = _
        rw [List.foldlM_cons, hedit]
        exact rest
      | preedit text cursor =>
        rw [(preedit he).1] at rest
        exact rest
      | cancel =>
        cases he
        exact rest

/-- Editing and replacing a composition preserve the clipboard policy. -/
theorem step_secret (s next : TextInput lim) (e : TextEvent)
    (h : s.step e = .ok next) : next.secret = s.secret := by
  cases e <;> simp only [step,edit,Except.map] at h
  · split at h <;> cases h
    rfl
  · split at h <;> cases h
    rfl
  · cases h; rfl

/-- A sequence of edits cannot change the editor's clipboard policy. -/
theorem run_secret (s next : TextInput lim) (xs : List TextEvent)
    (h : s.run xs = .ok next) : next.secret = s.secret := by
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons e xs ih =>
    simp only [run,List.foldlM_cons,bind,Except.bind] at h
    split at h
    · contradiction
    · next mid he => exact (ih mid h).trans (step_secret _ _ _ he)

/-- With no commits, cancellation after any number of pre-edits restores
the initial committed state in full. -/
theorem cancel_sequence (s next : TextInput lim) (xs : List TextEvent)
    (noCommit : commands xs = []) (h : s.run xs = .ok next) :
    next.step .cancel = .ok s.cancel := by
  have he := run_history s next xs h
  rw [noCommit] at he
  have hh : s.history = next.history := Except.ok.inj he
  simp [step, cancel, hh,run_secret s next xs h]

end TextInput
end LeanGtk

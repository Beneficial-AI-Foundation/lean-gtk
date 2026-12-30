import LeanGtk.Event.TextInput

/-!
# What an editor of a secret tells about it (Plan.md §4.9 X-6, §4.6 H-10)

The program of a password field, and with it everybody who sees its windows, hears of every edit. The
editor of a secret (`TextInput.secret`) therefore differs from an ordinary one in two ways. Both depend
on the kind of the input and on public numbers, and not on the characters (`docs/login-observer.md`).

* **The message.** An edit is reported also if the text is the same as before (`TextInput.tells`).
  Otherwise a missing message shows that the character typed over another one is equal to it.
* **The refusal.** A text is refused by its number of characters (`Limits.secretLength`) and by the
  size of a single one (`Limits.secretCharacterBytes`), always with the error `Error.secretRefused`
  (`TextInput.guarded`). The limit on the bytes of the whole text would tell two passwords of the same
  length apart, and its error contains the number of bytes.

An editor that is not secret behaves as `TextInput` says.
-/

namespace LeanGtk

/-- What one input means for an editor of a secret. It is known before the text is looked at. -/
inductive TextInput.Act where
  /-- The caret moves, a composition ends or nothing happens. The committed text stays. -/
  | move
  /-- Unfinished text comes. -/
  | compose
  /-- Something is deleted, undone or redone. -/
  | rewrite
  /-- Finished text comes. -/
  | insert
  deriving DecidableEq, Repr

/-- The act of a text event. An editor of a secret ignores replacements. -/
def TextEvent.act : TextEvent → TextInput.Act
  | .commit _ => .insert
  | .preedit .. => .compose
  | .cancel | .replace .. => .move

namespace TextInput

variable {lim : Limits}

/-- The act of several events that come together: an insertion if there is one, else a composition if
there is one. -/
def batchAct (events : List RawEvent) : Act :=
  let acts := events.filterMap fun | .text e => some e.act | _ => none
  if acts.contains .insert then .insert else if acts.contains .compose then .compose else .move

/-- The two public limits on the text of a secret, applied to its characters. -/
def short (lim : Limits) (characters : Array String) : Bool :=
  characters.size ≤ lim.secretLength && characters.all (·.utf8ByteSize ≤ lim.secretCharacterBytes)

/-- The unfinished text, or else the finished one, is within the limits for a secret. -/
def fits (s : TextInput lim) : Bool :=
  match s.composition with
  | some p => short lim (Grapheme.clusters p.text)
  | none => short lim s.buffer.clusters

/-- Whether the program hears of this act also if the text is the same as before. -/
def tells (s : TextInput lim) (act : Act) : Bool :=
  s.secret && (act == .insert || act == .rewrite)

/-- The result of an act, as an editor of a secret gives it. New text has to be within the public limits,
and every error is the same one. A deletion, undo or redo is never refused by them. -/
def guarded (s : TextInput lim) (act : Act) (result : Result (TextInput lim)) : Result (TextInput lim) :=
  if s.secret then
    match result with
    | .error _ => .error .secretRefused
    | .ok next =>
      if (act == .insert || act == .compose) && !next.fits then .error .secretRefused else .ok next
  else result

/-- An ordinary editor is as it was. -/
theorem guarded_plain (s : TextInput lim) (act : Act) (result : Result (TextInput lim))
    (h : s.secret = false) : s.guarded act result = result := by
  simp [guarded,h]

/-- An editor of a secret has one error. -/
theorem guarded_error (s : TextInput lim) (act : Act) (result : Result (TextInput lim)) (e : Error)
    (h : s.secret = true) (bad : s.guarded act result = .error e) : e = .secretRefused := by
  simp only [guarded,h,↓reduceIte] at bad
  split at bad
  · exact (Except.error.inj bad).symm
  · split at bad
    · exact (Except.error.inj bad).symm
    · cases bad

/-- What is accepted is the result of the ordinary edit. -/
theorem guarded_ok (s next : TextInput lim) (act : Act) (result : Result (TextInput lim))
    (ok : s.guarded act result = .ok next) : result = .ok next := by
  unfold guarded at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · exact ok
  · exact ok

private theorem bytes_le (gs : List String) (m : Nat) (h : ∀ g ∈ gs, g.utf8ByteSize ≤ m) :
    (String.join gs).utf8ByteSize ≤ gs.length * m := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [String.join_cons,String.utf8ByteSize_append,List.length_cons,Nat.succ_mul]
    have := h g (by simp)
    have := ih fun x m => h x (by simp [m])
    omega

/-- A text within the two limits for a secret is within the limit on its bytes, if the limits fit
together. -/
theorem short_bytes (room : lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes)
    (text : String) (h : short lim (Grapheme.clusters text) = true) :
    text.utf8ByteSize ≤ lim.paragraphBytes := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true_iff_forall_mem] at h
  have le := bytes_le (Grapheme.clusters text).toList lim.secretCharacterBytes
    fun g m => h.2 g (by simpa using m)
  rw [(Grapheme.partition text).1,Array.length_toList] at le
  exact Nat.le_trans le (Nat.le_trans (Nat.mul_le_mul_right _ h.1) room)

end TextInput
end LeanGtk

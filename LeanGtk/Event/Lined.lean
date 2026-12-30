import LeanGtk.Event.Compose
import LeanGtk.Tree.Lined

/-! # Text events in a field of one line (Plan.md §4.6 H-10, §4.3 T-3, review/PLAN.md §4b.line)

If no event brings a line end, the text of the editor and each step of its undo history have none. The router takes
the line ends out of the text of the keyboard, of an input method and of the clipboard. A Compose sequence does not go
through that filter, and no result of the Compose table has a line end. No running code uses this module.
-/

namespace LeanGtk

open Unicode

variable {lim : Limits}

/-- The event inserts no character that ends a line. -/
def TextEvent.Lined : TextEvent → Prop
  | .commit text => LeanGtk.Lined text
  | .replace _ new => LeanGtk.Lined new
  | _ => True

/-- An exchange directly before the caret. -/
theorem EditHistory.Lined.replace {h next : EditHistory lim} (own : h.Lined) {old new : String} (text : LeanGtk.Lined new)
    (ok : h.replace old new = .ok next) : next.Lined := by
  unfold EditHistory.replace at ok
  split at ok
  · cases ok; exact own
  · rename_i first s found
    have here : LeanGtk.Lined s := by
      unfold TextBuffer.exchange at found
      split at found
      · obtain ⟨n,_,found⟩ := List.exists_of_findSome?_eq_some found
        dsimp only at found
        split at found
        · cases found
          refine .append (fun c mem => ?_) text
          rw [String.toList_ofList] at mem
          exact own.current.slice _ _ c (List.mem_of_mem_take mem)
        · cases found
      · cases found
    cases done : (h.current.select first h.current.caret).apply (.insert s) with
    | error _ => rw [done] at ok; cases ok
    | ok b =>
      rw [done] at ok
      cases ok
      exact own.record (LeanGtk.Lined.apply (b := h.current.select first h.current.caret) own.current
        (fun _ eq => by cases eq; exact here) done)

/-- An edit. -/
theorem TextInput.edit_lined {s next : TextInput lim} (own : s.history.Lined) {e : Edit}
    (new : ∀ t, e = .insert t → LeanGtk.Lined t) (ok : s.edit e = .ok next) : next.history.Lined := by
  unfold TextInput.edit at ok
  cases done : s.history.apply e with
  | error _ => rw [done] at ok; cases ok
  | ok h => rw [done] at ok; cases ok; exact own.apply new done

/-- A text event. -/
theorem TextInput.step_lined {s next : TextInput lim} (own : s.history.Lined) {e : TextEvent} (new : e.Lined)
    (ok : s.step e = .ok next) : next.history.Lined := by
  cases e with
  | commit text => exact s.edit_lined own (fun _ eq => by cases eq; exact new) ok
  | preedit =>
    simp only [TextInput.step] at ok
    split at ok <;> cases ok
    exact own
  | cancel => cases ok; exact own
  | replace old text =>
    simp only [TextInput.step] at ok
    split at ok
    · cases ok; exact own
    · cases done : s.history.replace old text with
      | error _ => rw [done] at ok; cases ok
      | ok h => rw [done] at ok; cases ok; exact own.replace new done

/-- What a key does in a Compose sequence. -/
theorem Compose.State.feed_lined [alone : LineEndsAlone] (s : Compose.State) (k : KeyEvent) {input next : TextInput lim}
    (own : input.history.Lined) (ok : (s.feed (fun _ => none) (.key k)).apply input = .ok next) :
    next.history.Lined := by
  have events : ∀ e ∈ (s.feed (fun _ => none) (.key k)).events, ∀ t, e = .text t → t.Lined := by
    intro e mem t eq
    subst eq
    unfold feed at mem
    dsimp only at mem
    cases d : s.decideKey k with
    | commit value =>
      rw [d] at mem
      obtain ⟨_,_,found⟩ := commit_from d
      have : t = .commit value := by simpa [Decision.emit] using mem
      subst this
      exact fun c mem ends => lookup_line found c mem (alone.only c ends)
    | pass i => rw [d] at mem; cases i <;> simp [Decision.emit] at mem; subst mem; trivial
    | hold => rw [d] at mem; simp [Decision.emit] at mem
    | beginEdit => rw [d] at mem; simp [Decision.emit] at mem; subst mem; trivial
    | cancel => rw [d] at mem; simp [Decision.emit] at mem; subst mem; trivial
  unfold Batch.apply at ok
  generalize (s.feed (fun _ => none) (.key k)).events = es at events ok
  induction es generalizing input with
  | nil => cases ok; exact own
  | cons e es ih =>
    rw [List.foldlM_cons] at ok
    cases done : input.handle ⟨e,false⟩ with
    | error _ => rw [done] at ok; cases ok
    | ok mid =>
      rw [done] at ok
      refine ih ?_ (fun e mem => events e (.tail _ mem)) ok
      unfold TextInput.handle at done
      dsimp only at done
      split at done
      · exact input.step_lined own (events _ (.head _) _ rfl) done
      · cases done
        split <;> exact own

end LeanGtk

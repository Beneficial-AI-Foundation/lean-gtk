import LeanGtk.Spec.Stability.WinEvent

/-! # Win32 records and their text (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs

/-- The checks of the frame, the shape of the steps and the clamp give the contract. -/
theorem win_event_progress : Spec.win_event_progress :=
  fun _ _ _ _ => Win.Event.decode_ok

/-- By the tags that may have a time. -/
theorem win_event_stamp : Spec.win_event_stamp :=
  fun _ _ _ _ ok => ⟨Win.Event.decode_unstamped ok,fun _ => Win.Event.decode_stamped ok⟩

/-- Reading in pieces is reading at once, and reading undoes the encoder. -/
theorem win_utf16_roundtrip : Spec.win_utf16_roundtrip := Utf16.decode_encode

/-- By induction over the units, with three bytes set aside for a half that waits. -/
theorem win_utf16_bounded : Spec.win_utf16_bounded := by
  intro us
  have h := Utf16.feed_size {} us
  have t : (({} : Utf16.State).text).utf8ByteSize = 0 := rfl
  have w : ({} : Utf16.State).waiting = 0 := rfl
  omega

/-- What units add to the text depends only on the half before them. -/
theorem win_keys_joined : Spec.win_keys_joined := Win.Keymap.joined

end LeanGtk.Proofs

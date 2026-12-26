import LeanGtk.Spec.Privacy.MacFiles

/-! # Files dropped on a macOS window or opened with the app (Plan.md §4.10 B-1, B-6, §4.11 C-4) -/

namespace LeanGtk.Proofs
open Mac

/-- The paths are compared with the lines at the end. -/
theorem mac_files_exact : Spec.mac_files_exact := by
  intro lim serial b p h
  obtain ⟨_, head, rest⟩ := Files.receive_ok lim serial b p h
  exact ⟨head, (Files.files_exact lim _ p rest).2.2⟩

/-- By induction over the names. -/
theorem mac_files_lines : Spec.mac_files_lines := Files.lines_joined

/-- The serial can be read back from the header. -/
theorem mac_files_serial : Spec.mac_files_serial :=
  fun lim a c b p h ne q k => ne (Files.receive_serial lim c a b q p k h)

/-- The target is looked up when the names are there. -/
theorem mac_files_target : Spec.mac_files_target :=
  fun _ _ _ _ _ s place p msg h => Files.message_some s place p msg h

/-- Both use the same lookup. -/
theorem mac_files_answer : Spec.mac_files_answer :=
  fun _ _ _ _ _ s => ⟨fun place p => by rw [Files.message_isSome]; rfl, rfl⟩

/-- The room in the queue is checked for all files at once. -/
theorem mac_files_opened : Spec.mac_files_opened :=
  fun _ => Files.opened_ok

/-- A record is compared with the one of the notice it is read as. -/
theorem mac_files_notice : Spec.mac_files_notice :=
  fun lim b n => ⟨Files.notice_iff lim b n, n.record_size⟩

/-- The sizes are checked before the text is read, and the rest is part of a payload. -/
theorem mac_files_bounded : Spec.mac_files_bounded := by
  intro lim serial b p h
  obtain ⟨size, _, rest⟩ := Files.receive_ok lim serial b p h
  obtain ⟨small, cap, _⟩ := Files.files_exact lim _ p rest
  have most := Files.budget_le lim
  rw [ByteArray.size_extract] at small cap
  exact ⟨by omega, by omega, p.nonempty, p.count, p.bounded, fun g _ => g.valid⟩

end LeanGtk.Proofs

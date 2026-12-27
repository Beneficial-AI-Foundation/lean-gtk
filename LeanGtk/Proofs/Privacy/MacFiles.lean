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

/-- The lemmas about the private state of the loop stand beside it. -/
theorem mac_drop_followed : Spec.mac_drop_followed := by
  intro σ μ ε ρ τ lim s t serial cap resume h
  obtain ⟨place,b,has,prog,owed,rfl,rfl⟩ := s.plan_files t serial cap resume h
  refine ⟨place,b,has,prog,owed,rfl,fun reply n => Loop.State.dropped_once _ n b serial place reply,
    fun reply bad => ?_,fun bytes p good => ⟨fun no => ?_,fun msg to n k =>
      Loop.State.dropped_message _ n b serial place bytes p msg good to k⟩⟩
  · obtain ⟨n,ok,same,more⟩ := Loop.State.dropped_refused _ b serial place reply bad
    exact ⟨n,ok,same.trans prog,more⟩
  · obtain ⟨n,ok,same,stats⟩ := Loop.State.dropped_nowhere _ b serial place bytes p good no
    exact ⟨n,ok,same.trans prog,stats⟩

/-- The answer is computed when the record is dealt with. -/
theorem mac_drag_answered : Spec.mac_drag_answered :=
  fun _ _ _ _ _ _ s t takes resume h => s.plan_answer t takes resume h

/-- By the three outcomes of the decoder. -/
theorem mac_files_noted : Spec.mac_files_noted := by
  intro σ μ ε ρ τ lim s record
  split
  next e => simp only [Loop.State.note,e]
  all_goals
    next e =>
      cases h : s.note record with
      | none => simp [Loop.State.note,e] at h
      | some next =>
        simp only [Loop.State.note,e] at h
        cases h
        exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- The names are taken over by a function that cannot fail. -/
theorem mac_opened_followed : Spec.mac_opened_followed := by
  intro σ μ ε ρ τ lim s t serial cap resume h
  obtain ⟨b,has,prog,owed,stays,rfl,rfl⟩ := s.plan_opened t serial cap resume h
  refine ⟨b,has,prog,owed,stays,rfl,fun reply => ⟨_,rfl,?_⟩⟩
  exact ⟨(Loop.State.opened_once _ b serial reply).1,
    (Loop.State.opened_once _ b serial reply).2.1.trans prog,(Loop.State.opened_once _ b serial reply).2.2⟩

/-- By the cases of the plan. -/
theorem mac_messages_kept : Spec.mac_messages_kept :=
  fun _ _ _ _ _ _ s t act h => s.plan_queued t act h

end LeanGtk.Proofs

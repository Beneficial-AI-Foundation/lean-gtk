import LeanGtk.Spec.Security.SecretEdits

/-! # What an edit of a password shows to others (Plan.md §4.9 X-6) -/

namespace LeanGtk.Proofs

/-- A text within the two limits for a secret is within the one on its bytes, so that one never decides. -/
theorem secret_edit_class : Spec.secret_edit_class := by
  refine ⟨?_,by decide,fun lim s act result e hidden bad => s.guarded_error act result e hidden bad,?_,
    fun lim s act result plain => ⟨s.guarded_plain act result plain,by simp [TextInput.tells,plain]⟩⟩
  · intro lim s text hidden room whole
    have short : (TextInput.short lim (Grapheme.clusters whole) = true) ↔
        (Grapheme.clusters whole).size ≤ lim.secretLength ∧
          ∀ c ∈ Grapheme.clusters whole, c.utf8ByteSize ≤ lim.secretCharacterBytes := by
      simp only [TextInput.short,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true_iff_forall_mem]
    rw [← short]
    -- An accepted commit is the ordinary one, and its buffer is cut into the characters of the new text.
    have after (next : TextInput lim) (ok : s.step (.commit text) = .ok next) :
        next.fits = TextInput.short lim (Grapheme.clusters whole) := by
      have done := TextInput.commit_ok ok
      unfold TextInput.fits
      rw [done.1]
      dsimp only
      rw [next.buffer.segmented,TextInput.commit_text ok]
    constructor
    · rintro ⟨next,ok⟩
      have plain := s.guarded_ok next _ _ ok
      rw [plain] at ok
      rw [← after next plain]
      cases fit : next.fits with
      | true => rfl
      | false => simp [TextInput.guarded,hidden,fit] at ok
    · intro fit
      obtain ⟨b,ok⟩ := (s.buffer.insert_ok_iff text).mpr (TextInput.short_bytes room whole fit)
      have step : s.step (.commit text) = .ok {history := s.history.record b, secret := s.secret} := by
        rw [TextInput.commit,EditHistory.apply,show s.history.current.apply (.insert text) = .ok b from ok]
        rfl
      refine ⟨{history := s.history.record b, secret := s.secret},?_⟩
      have good := (after _ step).trans fit
      rw [step]
      unfold TextInput.guarded
      rw [ite_eq_left hidden]
      dsimp only
      rw [good]
      rfl
  · intro lim s command deletes
    obtain ⟨b,ok⟩ := s.buffer.delete_ok command deletes
    have step : s.edit command = .ok {history := s.history.record b, secret := s.secret} := by
      rw [TextInput.edit,EditHistory.apply,show s.history.current.apply command = .ok b from ok]
      rfl
    rw [step]
    refine ⟨{history := s.history.record b, secret := s.secret},?_⟩
    unfold TextInput.guarded
    split <;> rfl

/-- The router hands the text to the editor, and to nobody else. -/
theorem secret_typed : Spec.secret_typed :=
  fun _ _ _ cfg s now value f ed live line hidden => Route.native_typed cfg s now value f ed live line hidden

/-- The host counts every such error as a refusal too. -/
theorem secret_refusal_harmless : Spec.secret_refusal_harmless := by
  intro σ μ ε ρ lim p s e native
  refine Host.input_secret _ _ _ _ (s.heed e) fun now => ?_
  unfold Runtime.State.heed
  repeat' split
  all_goals first | exact native now | (intro no; cases no)

end LeanGtk.Proofs

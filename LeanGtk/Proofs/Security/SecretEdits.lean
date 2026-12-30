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

/-- The field does not offer the action, so the runtime drops the request before it makes a message. -/
theorem secret_assist : Spec.secret_assist := by
  have unlisted (μ : Type) (lim : Limits) (t : LaidOut μ lim) (focus : Option NodeId) (p : A11y.Policy μ)
      (hidden : t.source.handlers.secretInput.isSome) : .setValue ∉ (A11y.describe focus p t).actions := by
    have shut : t.source.handlers.secretInput.isNone = false := by
      cases h : t.source.handlers.secretInput <;> simp_all
    rw [A11y.advertised]
    simp [A11y.supports,shut]
  refine ⟨unlisted,fun _ _ root t id value p one hidden => A11y.perform_secret root t id value p one hidden,?_⟩
  intro σ μ ε ρ lim m o birth expected value some_window secret
  have done : ∃ n, Windows.accept m (.assist o ⟨birth,expected,.setValue value⟩) = .ok (n,[]) := by
    simp only [Windows.accept]
    split
    · exact ⟨_,rfl⟩
    · rename_i none_first
      cases first : m.state.roster.owners with
      | nil => exact absurd first some_window
      | cons x xs => exact absurd (by rw [first]; rfl) (none_first x)
  obtain ⟨n,ok⟩ := done
  rcases (Windows.accept_assist ok).2 with same | ⟨_,_,w,root,node,reply,animation,there,_,_,view,_,found,_,acts,_⟩
  · rw [ok,same]
  · exfalso
    have isIt : node.id = expected.id := by simpa using List.find?_some found
    have hidden := secret w root node there view (List.mem_of_find?_eq_some found) isIt
    have replied : A11y.perform root expected.id (.setValue value) w.accessibilityPolicy = .ok reply := by
      rw [← A11y.transaction_reply]
      cases h : A11y.performTransaction root expected.id (.setValue value) w.accessibilityPolicy with
      | error => simp [h,Except.toOption] at acts
      | ok => simp only [h,Except.toOption,Option.some.injEq] at acts; rw [acts]; rfl
    obtain ⟨u,live,same,_,_,offered,_⟩ := A11y.perform_ok root expected.id _ _ reply replied
    exact unlisted _ _ u none w.accessibilityPolicy (secret w root u there view live same) (offered none).2

end LeanGtk.Proofs

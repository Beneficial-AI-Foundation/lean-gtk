import LeanGtk.Spec.Correctness.EmbedFieldPaste

/-! # Proofs of `LeanGtk.Spec.Correctness.EmbedFieldPaste` (Plan.md §4.6 H-10, §4.11 C-0, C-1) -/

namespace LeanGtk.Proofs

/-- The projection keeps the order, and only one case of a request gives this operation. -/
theorem embed_field_paste_asks : Spec.embed_field_paste_asks := by
  intro μ ε
  refine ⟨fun r ticket => by cases r <;> simp [Embed.operation],fun o => ⟨?_,?_⟩⟩
  · unfold Embed.batch
    dsimp only
    rw [List.filterMap_filterMap]
    congr 1
    funext r
    cases r.request <;> rfl
  · intro before r after ticket split asked
    simp [Embed.batch,split,asked,Embed.operation]

/-- One arm of `Session.select` makes a paste, and only an idle session gets there. -/
theorem embed_field_paste_reply : Spec.embed_field_paste_reply := by
  intro σ μ ε ρ lim s ticket text
  constructor
  · intro idle
    have none : s.pending = none := by simpa [Embed.Session.more] using idle
    refine ⟨fun input => by cases input <;> simp [Embed.Session.select,none],?_⟩
    have selected : s.select (.pasteReply ticket text) = .ok (.pasted ticket text) := by
      simp [Embed.Session.select,none]
    rw [Embed.Session.step_eq,selected]
    cases v : s.verdict (.pasted ticket text) with
    | error => simp [Except.bind,v]
    | ok => simp only [Except.bind,v]; exact ⟨_,rfl,rfl,rfl⟩
  · intro busy
    obtain ⟨next,some⟩ := Option.isSome_iff_exists.mp busy
    exact ⟨_,by unfold Embed.Session.step Embed.Session.select; rw [some]⟩

end LeanGtk.Proofs

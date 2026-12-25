import LeanGtk.Spec.Privacy.WinServices

/-! # Desktop services on Windows (Plan.md §4.10 B-7, §4.11 C-1, C-5) -/

namespace LeanGtk.Proofs
open Win.Loop

/-- The queue holds accepted commands only, and each copy passes the check once more. -/
theorem win_clipboard_asked : Spec.win_clipboard_asked := by
  intro σ μ ε ρ τ lim s
  refine ⟨fun b o out n one h => s.install_transfers n b o out one h, fun t => ⟨?_, ?_⟩⟩
  · intro units deadline resume h
    obtain ⟨b, r, rest, c, act, value, hb, hr, q, hc, p⟩ := (s.plan_transfer t).1 _ _ _ h
    have k := Win.Clipboard.prepare_ok c r act value _ p
    exact ⟨b, r, rest, act, value, c, hb, hr, q, k.1, hc, k.2⟩
  · exact (s.plan_transfer t).2.1

private theorem check_iff (lim : Limits) (kind : LimitKind) (n : Nat) :
    Mac.Transfer.check lim kind n = .ok () ↔ n ≤ lim.get kind ∧ n ≤ Limits.default.get kind := by
  rw [← Limits.check_eq_ok_iff, ← Limits.check_eq_ok_iff]
  unfold Mac.Transfer.check
  cases h : lim.check kind n <;> simp [bind, Except.bind]

/-- The limit leaves room for the added line ends. -/
theorem win_clipboard_roundtrip : Spec.win_clipboard_roundtrip := by
  intro lim s cr small
  have big := Win.Clipboard.size_bytes s
  have fits : ¬ (Win.Clipboard.bytes s).size > Win.Clipboard.most lim := by
    unfold Win.Clipboard.most; omega
  have ok := (check_iff lim .clipboard s.utf8ByteSize).mpr
    ⟨Nat.le_trans small (Nat.min_le_left ..), Nat.le_trans small (Nat.min_le_right ..)⟩
  simp only [Win.Clipboard.paste, fits, ↓reduceIte, Win.Clipboard.text_bytes s cr, ok, bind,
    Except.bind, pure, Except.pure]

/-- Both bounds are checked. -/
theorem win_clipboard_bounded : Spec.win_clipboard_bounded := by
  intro lim b s h
  simp only [Win.Clipboard.paste, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  next fits =>
    split at h <;> try contradiction
    next ok =>
      cases h
      have k := (check_iff lim .clipboard _).mp ok
      exact ⟨Nat.le_min.mpr k, Nat.le_of_not_gt fits⟩

/-- The names are compared at the end. -/
theorem win_drop_exact : Spec.win_drop_exact := Win.Drop.files_exact

/-- The target is looked up when the names are there. -/
theorem win_drop_target : Spec.win_drop_target :=
  fun _ _ _ _ _ s n p msg h => Win.Drop.message_some s n p msg h

/-- The permission is checked when the command's turn comes. -/
theorem win_dialog_asked : Spec.win_dialog_asked := by
  intro σ μ ε ρ τ lim s t serial d deadline next h
  obtain ⟨b, r, rest, c, act, hb, hr, q, hc, p, free⟩ := (s.plan_transfer t).2.2 _ _ _ _ h
  exact ⟨free, b, r, rest, act, c, hb, hr, q, hc, Win.Dialog.prepare_ok c r act d _ p⟩

/-- Every check comes before the grant is made. -/
theorem win_dialog_grant : Spec.win_dialog_grant := Win.Dialog.selection_ok

end LeanGtk.Proofs

import LeanGtk.Spec.Correctness.MacMenuDelivery

/-! # Choices in the macOS menu reach the program (Plan.md §4.10 S-7, §4.11 C-1; docs/menu-choice-plan.md §5.4) -/

namespace LeanGtk.Proofs
open Mac Mac.Backend

private theorem byte (w : Bytes.Writer) (x : UInt8) (h : w.bytes[0]? = some 17) :
    (w.u8 x).bytes[0]? = some 17 := by
  have lt : 0 < w.bytes.size := by
    exact Nat.pos_of_ne_zero fun z => by simp [getElem?_neg,z] at h
  rw [getElem?_pos w.bytes 0 lt] at h
  simp only [Bytes.Writer.u8]
  rw [getElem?_pos (w.bytes.push x) 0 (by simp),← h]
  simp only [ByteArray.getElem_eq_getElem_data]
  exact congrArg some (Array.getElem_push_lt lt)

private theorem word (w : Bytes.Writer) (x : UInt32) (h : w.bytes[0]? = some 17) :
    (w.u32le x).bytes[0]? = some 17 := byte _ _ (byte _ _ (byte _ _ (byte _ _ h)))

private theorem first (revision : UInt64) (tag : UInt32) (cause : Activation.Cause) :
    (Service.menuRecord revision tag cause)[0]? = some 17 := by
  have zeros : ∀ (n : Nat) (w : Bytes.Writer), w.bytes[0]? = some 17 → (w.zeros n).bytes[0]? = some 17 := by
    intro n w h
    simp only [Bytes.Writer.zeros,Fold.range_eq_list_foldl]
    generalize List.range' 0 _ = l
    induction l generalizing w with
    | nil => exact h
    | cons _ _ ih => exact ih _ (byte _ _ h)
  exact zeros _ _ (word _ _ (word _ _ (word _ _ (word _ _ rfl))))

-- A record that is read as a choice is not an action of the accessibility tree.
private theorem no_action {lim : Limits} {b : ByteArray} {revision : UInt64} {tag : UInt32}
    {cause : Activation.Cause} (read : Service.decode lim b = .ok (.menu revision tag (cause := cause))) :
    Service.isAction b = false := by
  have f := first revision tag cause
  rw [← (Service.decode_menu read).1] at f
  cases a : Service.isAction b with
  | false => rfl
  | true =>
    have e : b.extract 0 4 = "LAA1".toUTF8 := by simpa [Service.isAction] using a
    have g : (b.extract 0 4)[0]? = some 76 := by rw [e]; decide
    have lt : 0 < (b.extract 0 4).size := by rw [e]; decide
    have lb : 0 < b.size := by simp only [ByteArray.size_extract] at lt; omega
    rw [getElem?_pos (b.extract 0 4) 0 lt,ByteArray.getElem_extract] at g
    rw [getElem?_pos b 0 lb] at f
    exact absurd (g.symm.trans f) (by decide)

/-- A choice is sent with the ledger that `late` gives, or refused once (S-7, C-1). -/
theorem mac_menu_delivered : Spec.mac_menu_delivered := by
  intro σ μ ε ρ lim
  refine ⟨fun s b revision tag cause read has ready room => ?_,
    fun p cfg geometry mode now services r h => start_empty p cfg geometry mode now services r h,
    fun s r t ready => t.empty ready⟩
  have turn := step_menu s b revision tag cause ready has room read (no_action read)
  dsimp only at turn ⊢
  refine ⟨fun ledger msg found => ?_,fun found => ?_⟩
  · rw [found] at turn
    have clean : ∀ r, step s (.display b) = .ok r → r.1.refused = [] := fun r h =>
      step_pump_refused _ (by exact ready) r (turn ▸ h)
    exact ⟨by simp only [Host.enqueue,Host.offer,List.map_cons,List.map_nil,List.drop_eq_nil_iff,
      List.length_singleton]; omega,turn,clean⟩
  · rw [found] at turn
    refine ⟨turn,fun r h => ?_⟩
    rw [turn] at h
    cases e : step s .pump with
    | error _ => rw [e] at h; exact nomatch h
    | ok x => rw [e] at h; cases h; rfl

/-- A frame with the same rows asks for no menu, and its messages are the new ones (S-7). -/
theorem mac_menu_quiet : Spec.mac_menu_quiet := by
  intro σ μ ε ρ lim s r build out fresh packet turn one shown has first made same
  obtain ⟨sent,updated,quiet⟩ := turn.menu has one shown
  obtain ⟨next,eq,groups,revision,_,target⟩ := Menu.Snapshot.update_same made first same
  rw [eq] at updated
  cases updated
  refine ⟨quiet rfl,revision,fun ledger tag cause => ?_⟩
  rw [← revision,Menu.Snapshot.late_current]
  simp only [Menu.Snapshot.choose,target]

end LeanGtk.Proofs

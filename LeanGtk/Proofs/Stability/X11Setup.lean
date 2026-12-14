import LeanGtk.Spec.Stability.X11Setup

/-! # Setup frame accounting (Plan.md §4.10 B-1) -/

namespace LeanGtk.Proofs

open Bytes X11.Wire X11.Wire.Setup

/-- Combine the outer header and bounded slice with the aggregate size check. -/
theorem x11_setup_frame : Spec.x11_setup_frame := by
  intro lim r s reply h
  obtain ⟨step,bound,words,size⟩ := read_step h
  obtain ⟨fits,drop⟩ := step.remaining
  exact ⟨step,by omega,fits,bound,by omega,words,size⟩

/-- The final EOF check rules out bytes after the declared message. -/
theorem x11_setup_decode : Spec.x11_setup_decode := by
  intro lim bytes reply h
  unfold decode at h
  cases hr : read lim (Reader.ofBytes bytes "X11") with
  | error e => simp [hr] at h
  | ok pair =>
    obtain ⟨v,s⟩ := pair
    obtain ⟨step,lo,_,hi,_⟩ := x11_setup_frame _ _ _ _ hr
    simp [hr] at h
    split at h <;> simp at h
    rename_i endOfInput
    subst v
    have pos := step.pos
    have stop := step.stop
    simp [Reader.ofBytes] at pos stop
    simp [Reader.atEnd] at endOfInput
    have := s.pos_le_stop
    omega

private theorem put_size (w : Writer) (b : ByteArray) :
    (putPadded w b).size = w.size + paddedSize b.size := by
  rw [putPadded, (Writer.zeros_spec _ _).1, (Writer.append_spec _ _).1]
  exact Nat.add_assoc _ _ _

private theorem payload_size (w : Writer) (a b : ByteArray) :
    (putPadded (putPadded w a) b).bytes.size = w.size + paddedSize a.size + paddedSize b.size := by
  exact (put_size _ b).trans (congrArg (· + paddedSize b.size) (put_size w a))

/-- Use the actual writer operations to count header words and both tails. -/
theorem x11_setup_request : Spec.x11_setup_request := by
  intro lim name data bytes h
  unfold request at h
  dsimp only at h
  split at h
  · contradiction
  next small =>
    split at h
    · contradiction
    next bound =>
      cases h
      refine ⟨by omega,by omega,?_,?_,?_⟩
      all_goals
        rw [payload_size]
        simp only [Writer.size_u16le, Writer.size_u8]
        have empty : ∀ n, (Writer.empty n).size = 0 := fun _ => rfl
        rw [empty]
      all_goals
        have a : paddedSize name.size % 4 = 0 := (Reader.padTo_spec _ 4 (by decide)).2
        have b : paddedSize data.size % 4 = 0 := (Reader.padTo_spec _ 4 (by decide)).2
        omega

end LeanGtk.Proofs

import LeanGtk.Spec.Stability.X11Wire

/-! # Proofs of bounded X11 reads (Plan.md §4.10 B-1) -/

namespace LeanGtk.Proofs

open Bytes X11.Wire

private theorem fixed {α : Type} {lim : Limits} {read : Decoder α} {n : Nat}
    (hn : 0 < n) (step : ∀ {r s x}, read r = .ok (x,s) → r.Step n s) :
    Spec.WireStep lim (bounded lim read) n := by
  intro r s x h
  obtain ⟨bound,h⟩ := bounded_ok h
  exact ⟨step h,hn,(step h).remaining.1,bound⟩

/-- Each width follows from its bounded byte-cursor theorem. -/
theorem x11_cards : Spec.x11_cards := by
  intro lim
  exact ⟨fixed (by decide) Reader.u8_step, fixed (by decide) Reader.u16le_step,
    fixed (by decide) Reader.u32le_step⟩

/-- The count is read before extracting the exact available bytes. -/
theorem x11_str : Spec.x11_str := by
  intro lim r s x h
  unfold str at h
  obtain ⟨bound,h⟩ := bounded_ok h
  split at h
  · contradiction
  next n t hn =>
    have step := chain (Reader.u8_step hn) (Reader.bytesN_step h)
    rw [(Reader.bytesN_ok h).1]
    exact ⟨step,step.remaining.1,bound⟩

/-- The cursor includes the pad but the returned array excludes it. -/
theorem x11_padding : Spec.x11_padding := by
  intro lim n r s x h
  unfold paddedField at h
  obtain ⟨bound,h⟩ := bounded_ok h
  have step := Reader.take_step h
  obtain ⟨lt,aligned⟩ := Reader.padTo_spec n 4 (by decide)
  refine ⟨?_,lt,aligned,step,step.remaining.1,bound⟩
  unfold Reader.take at h
  split at h
  · cases h
    have := r.stop_le_size
    simp [ByteArray.size_extract]
    omega
  · contradiction

/-- The fixed header alone guarantees strict progress. -/
theorem x11_authority : Spec.x11_authority := by
  intro lim r s x h
  obtain ⟨step,bound⟩ := Xauth.read_step h
  obtain ⟨len,rem⟩ := step.remaining
  exact ⟨step,by omega,len,bound⟩

private theorem folded {lim : Limits} {α : Type} {f : α → Xauth.Record → α}
    {r : Reader} {a b : α} (h : Xauth.foldFrom lim f a r = .ok b) :
    ∃ n k, Spec.WireRecords lim f r a b n k ∧
      10 * n + k = r.remaining ∧ r.remaining ≤ lim.displayReply := by
  rw [Xauth.foldFrom] at h
  split at h
  next done =>
    cases h
    exact ⟨0,0,.done done,by omega,by omega⟩
  next =>
    split at h
    · contradiction
    next x s hx =>
      obtain ⟨step,bound⟩ := Xauth.read_step hx
      obtain ⟨len,rem⟩ := step.remaining
      obtain ⟨n,k,rest,count,_⟩ := folded h
      exact ⟨_,_,.step hx rest,by omega,bound⟩
termination_by r.remaining
decreasing_by omega

/-- Whole-stream accounting follows the exact cursor steps through EOF. -/
theorem x11_authority_stream : Spec.x11_authority_stream := by
  intro lim α bytes a f
  constructor
  · intro b h
    simpa [Reader.remaining, Reader.ofBytes] using folded h
  · intro over
    unfold Xauth.fold
    rw [Xauth.foldFrom]
    have nz : bytes.size ≠ 0 := by omega
    simp [Reader.remaining, Reader.ofBytes, nz]
    split <;> rename_i h <;>
      simp [Reader.remaining, Xauth.read, bounded, Nat.not_le.mpr over] at h
    exact congrArg Except.error h.symm

end LeanGtk.Proofs

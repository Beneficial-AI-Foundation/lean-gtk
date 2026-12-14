import LeanGtk.Spec.Stability.X11EventDecode

/-! # X11 event frame accounting (Plan.md §4.10 B-1) -/

namespace LeanGtk.Proofs

open X11.Wire

/-- The bounded slice establishes both progress and the byte budget.
Only the two event packet kinds have an event header. -/
theorem x11_event : Spec.x11_event := by
  intro lim r s x h
  unfold ServerEvent.read at h
  split at h
  · contradiction
  next p next hp =>
    have seen := Packet.read_ok hp
    obtain ⟨step,_,_,_,len,lo,hi,drop⟩ := Packet.inspect_ok seen
    split at h
    · contradiction
    next code sent header =>
      split at h
      · contradiction
      next data tail _ =>
        dsimp only at h
        split at h
        next check =>
          cases h
          have size := beq_iff_eq.mp check
          rw [size]
          exact ⟨step,lo,hi,drop,p,seen,header,rfl,len,rfl⟩
        · contradiction

/-- The ten bytes preceding the XGE fields count against the same limit. -/
theorem x11_event_generic : Spec.x11_event_generic := by
  intro lim r s x extension subtype fields h generic
  obtain ⟨_,_,bound,_,p,seen,_,_,_,size⟩ := x11_event _ _ _ _ h
  simp only [ServerEvent.size, generic] at bound size
  exact ⟨bound,p,seen,by omega⟩

/-- The complete buffer and the consumed frame end at the same offset. -/
theorem x11_event_exact : Spec.x11_event_exact := by
  intro lim bytes x h
  obtain ⟨s,read,done⟩ := Packet.exact_ok h
  obtain ⟨step,lo,hi,_⟩ := x11_event _ _ _ _ read
  rw [step.pos,step.stop] at done
  simp [Bytes.Reader.ofBytes] at done
  exact ⟨done,done ▸ lo,done ▸ hi⟩

end LeanGtk.Proofs

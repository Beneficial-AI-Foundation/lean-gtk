import LeanGtk.Spec.Stability.X11Decode

/-! # X11 response framing proofs (Plan.md §4.10 B-1) -/

namespace LeanGtk.Proofs

open X11.Wire

/-- The packet window cannot extend beyond the original readable suffix. -/
theorem x11_inspect : Spec.x11_inspect := by
  intro lim r out h
  have ok := Packet.inspect_ok h
  cases out with
  | need n => exact ok
  | ready p s =>
    obtain ⟨step,bytes,pos,stop,rest⟩ := ok
    exact ⟨step,bytes,pos,stop,by rw [stop,← step.stop]; exact s.pos_le_stop,rest⟩

/-- Recover the bounded frame and use the independently computed reply size. -/
theorem x11_reply : Spec.x11_reply := by
  intro lim kind r s x h
  unfold Reply.read at h
  split at h
  · contradiction
  next p next hp =>
    have seen := Packet.read_ok hp
    obtain ⟨step,_,_,_,len,lo,hi,drop⟩ := Packet.inspect_ok seen
    split at h
    · contradiction
    next hk =>
      split at h
      · contradiction
      next data tail _ =>
        dsimp only at h
        split at h
        next checks =>
          cases h
          have size := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp checks).2
          rw [size]
          exact ⟨step,lo,hi,drop,p,seen,by simpa using hk,rfl,len.symm⟩
        · contradiction

/-- Ignore the detail word for the purpose of framing server errors. -/
theorem x11_error : Spec.x11_error := by
  intro lim r s x h
  unfold ServerError.read at h
  split at h
  · contradiction
  next p next hp =>
    have seen := Packet.read_ok hp
    obtain ⟨step,_,_,_,len,_,hi,drop⟩ := Packet.inspect_ok seen
    split at h
    next checks =>
      simp only [Bool.and_eq_true, beq_iff_eq] at checks
      obtain ⟨⟨hk,_⟩,size⟩ := checks
      rw [size] at step hi len
      split at h
      · contradiction
      · cases h
        exact ⟨step,hi,drop,p,seen,hk,rfl,len⟩
    · contradiction

private theorem finalSize {bytes : ByteArray} {s : Bytes.Reader} {n : Nat}
    (step : (Bytes.Reader.ofBytes bytes "X11").Step n s) (done : s.pos = s.stop) :
    n = bytes.size := by
  rw [step.pos,step.stop] at done
  simpa [Bytes.Reader.ofBytes] using done

/-- Exact mode additionally requires the final cursor to be at EOF. -/
theorem x11_response_exact : Spec.x11_response_exact := by
  intro lim bytes
  constructor
  · intro kind x h
    obtain ⟨s,read,done⟩ := Packet.exact_ok h
    obtain ⟨step,lo,hi,_⟩ := x11_reply _ _ _ _ _ read
    rw [← finalSize step done]
    exact ⟨rfl,lo,hi⟩
  · intro x h
    obtain ⟨s,read,done⟩ := Packet.exact_ok h
    obtain ⟨step,hi,_⟩ := x11_error _ _ _ _ read
    rw [← finalSize step done]
    exact ⟨rfl,hi⟩

end LeanGtk.Proofs

import LeanGtk.Spec.Correctness.X11Sequence

/-! # Bounded X11 sequence window (Plan.md §4.10 B-3, §3.7 S-7) -/

namespace LeanGtk.Proofs

open X11.Sequence

/-- The full window cannot accept another operation. A successful append
respects both the configured bound and the wire bound. -/
theorem x11_sequence_issue : Spec.x11_sequence_issue := by
  intro s lim caps op tag
  constructor
  · rintro (lock | ⟨pos,full⟩)
    · simp [State.issue,lock]
    · simp [State.issue,Nat.ne_of_gt pos,Nat.not_lt.mpr full]
  · intro x h
    obtain ⟨a,b,c,d,e,f,g⟩ := State.issue_ok h
    exact ⟨a,b,c,d,x.state.bound,e,f,g⟩

/-- Distinct serials inside this window cannot have equal low words. -/
theorem x11_sequence_response : Spec.x11_sequence_response := by
  intro s lim r t d h
  obtain ⟨m,v⟩ := State.read_ok h
  have bound := s.bound
  have ⟨w,lo,n,_⟩ := m
  unfold State.next at n
  refine ⟨m,v,by omega,?_⟩
  intro i l u
  unfold State.next at u
  constructor
  · intro eq
    have same := congrArg UInt16.toNat (eq.trans w.symm)
    simp at same
    omega
  · intro eq
    exact eq.symm ▸ w

end LeanGtk.Proofs

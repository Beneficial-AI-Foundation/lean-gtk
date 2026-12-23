import LeanGtk.Spec.Correctness.X11PresentExt

/-! # Present extension proofs (Plan.md §4.10 B-1, B-2, B-6) -/

namespace LeanGtk.Proofs
open X11 X11.Wire X11.PresentExt

/-- Encoded requests are exact and decodable. -/
theorem x11_present_ext_requests : Spec.x11_present_ext_requests := by
  intro lim caps e op b h
  obtain ⟨_,_,law⟩ := Operation.wire h
  obtain ⟨_,_,major,minor,_,_,size,_⟩ := law
  exact ⟨major,minor,size,(Operation.wire h).2.2,Operation.decode_encode h⟩

/-- Version replies are bounded and recovered. -/
theorem x11_present_ext_replies : Spec.x11_present_ext_replies :=
  ⟨fun _ _ _ _ _ h => readVersion_progress h,replyBody_body⟩

/-- Completion events are exact and recovered. -/
theorem x11_present_ext_events : Spec.x11_present_ext_events := by
  refine ⟨?_,complete_body⟩
  intro e event c h
  obtain ⟨real,data,shape,size⟩ := complete_real h
  exact ⟨real,by simp only [ServerEvent.size,shape,size]; rfl,data,shape⟩

/-- The clock hears exactly its own answers. -/
theorem x11_present_ext_ticker : Spec.x11_present_ext_ticker := by
  intro t
  refine ⟨fun _ _ h => Ticker.notice_complete h,?_,fun s => ⟨rfl,t.request_valid s⟩⟩
  intro event mode n h
  simp [Ticker.notice?,h,guard]

end LeanGtk.Proofs

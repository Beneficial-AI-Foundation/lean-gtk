import LeanGtk.Spec.Security.Clipboard

/-! # Bounded selection transfer proofs (Plan.md §4.10 B-7, §4.11 C-1) -/

namespace LeanGtk.Proofs
open X11.Selection

/-- Bounds are checked when constructing the initial write and sender. -/
theorem selection_offer : Spec.selection_offer := by
  intro lim board a id cap w _
  exact ⟨w.bounded,w.fits,fun s _ => ⟨s.bounded,s.positive⟩⟩

/-- Deletion advances the cursor or consumes the final acknowledgement. -/
theorem selection_send : Spec.selection_send :=
  fun _ s window property w ok => ⟨w.bounded,s.progress window property w ok⟩

/-- Check identity before parsing, then use progress and byte preservation
from each transition and the UTF-8 round trip of the validated payload. -/
theorem selection_receive : Spec.selection_receive := by
  intro lim s id phase reply out ok
  unfold Receiver.step at ok
  split at ok
  · next same =>
      refine ⟨same,by unfold Receiver.remaining; split <;> omega,?_⟩
      cases out with
      | more next ident progress bytes => exact ⟨ident,progress,next.bounded,bytes⟩
      | done value bytes =>
        intro p text
        obtain ⟨eq,target⟩ := bytes p text
        exact ⟨target,p.valid,p.bounded,p.exact.trans eq⟩
  · contradiction

/-- The runtime authorization and byte checks both precede success. -/
theorem selection_write : Spec.selection_write := by
  intro lim ledger act text p ok
  obtain ⟨live,same⟩ := Clipboard.write_ok ledger act text p ok
  exact ⟨live,same,p.bounded⟩

end LeanGtk.Proofs

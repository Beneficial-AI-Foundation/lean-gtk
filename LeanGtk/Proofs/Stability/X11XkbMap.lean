import LeanGtk.Spec.Stability.X11XkbMap

/-! # Proofs of the bounds of the XKB key map reply (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs

open X11 X11.XkbMap

/-- The step covers the window, and each read looks only inside it. -/
theorem x11_xkbmap_bounds : Spec.x11_xkbmap_bounds :=
  fun _ _ _ _ => ⟨fun _ _ ok => let h := replyBody_ok ok; ⟨h.1,h.2.1,h.2.2.1⟩,
    fun _ same => replyBody_agree same⟩

/-- Restate the validity of the decoded map. -/
theorem x11_xkbmap_counts : Spec.x11_xkbmap_counts := by
  intro lim lo hi r m s ok
  obtain ⟨_,_,_,valid⟩ := replyBody_ok ok
  exact ⟨fun k hk => ⟨(valid.keys k hk).2,(valid.keys k hk).1⟩,valid.nonempty,valid.lower,
    valid.upper⟩

/-- The frame of the buffer and of the body agree. -/
theorem x11_xkbmap_exact : Spec.x11_xkbmap_exact :=
  fun _ _ _ _ _ ok => decode_ok ok

/-- Every rule for a missing layout ends inside the key's own layouts. -/
theorem x11_xkbmap_symbol : Spec.x11_xkbmap_symbol := by
  intro lim lo hi r m s ok code k hk
  obtain ⟨_,_,_,valid⟩ := replyBody_ok ok
  refine ⟨fun g l hg hl => valid.symbol hk hg hl,fun g l some => ?_,fun g l none => ?_⟩
  · have found := k.layout_isSome g
    cases eq : k.layout? g with
    | none => simp [eq] at found; omega
    | some h =>
      have lt := Key.layout_lt eq
      exact ⟨h,lt,by simp [SymMap.symbol,hk,Key.symbol,eq,Key.layout_self lt]⟩
  · simp [SymMap.symbol,hk,Key.symbol_none none]

/-- The frame law of the encoder. -/
theorem x11_xkbmap_request : Spec.x11_xkbmap_request :=
  fun _ _ _ _ ok => encode_wire ok

end LeanGtk.Proofs

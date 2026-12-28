import LeanGtk.Spec.Correctness.WaylandKeyboard
import LeanGtk.Proofs.Security.WaylandClipboard

/-! # Proofs that a held key repeats on Wayland (Plan.md §4.10 B-6, B-7, §4.7 V-9)

What a turn does is proved next to the private states: `Session.run_repeats`, `Session.again_exact`,
`Backend.repeated_ordinary`, `Backend.repeated_later` and `Loop.plan_paces`.
-/

namespace LeanGtk.Proofs
open Wayland

private theorem translate_repeats {map : XkbKeymap} {state : XkbKeymap.State} {code : UInt32} {key : KeyEvent}
    (h : map.translate state code true true = some key) :
    key.physical = code ∧ key.down = true ∧ key.«repeat» = true := by
  simp only [XkbKeymap.translate,bind,Option.bind_eq_some_iff,pure] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- The timer holds only a key that is down, and `again` asks the timer. -/
theorem wayland_repeat_held : Spec.wayland_repeat_held := by
  intro lim e w h s t u xs now ok run made
  have events := (Session.again_exact made).1
  cases has : t.seat with
  | none => rw [has] at events; exact .inl (by simpa using events)
  | some seat =>
    obtain ⟨sound,held⟩ := Session.run_repeats run (Session.start_desk ok).1 seat has
    rw [has] at events
    simp only at events
    split at events
    · rename_i code window map stepped focus keymap
      split at events
      · rename_i shown
        unfold KeyRepeat.step at stepped
        split at stepped
        · cases stepped
        rename_i key holds
        split at stepped <;> cases stepped
        rename_i due
        refine .inr ⟨seat,key.code,window,map,key.due,?_,due,held key holds,rfl,focus,shown,keymap,?_,events,?_⟩
        · simp [Session.repeatAt,has,KeyRepeat.due,holds]
        · have := (sound key holds).2.2.2
          rw [keymap] at this
          exact this
        · intro k mem
          unfold XkbKeymap.events at mem
          split at mem
          · cases mem
          · rename_i translated
            simp only [List.mem_cons,RawEvent.key.injEq,List.mem_map,reduceCtorEq,and_false,exists_false,
              or_false] at mem
            subst mem
            have r := translate_repeats translated
            exact ⟨r.1,r.2.1,r.2.2,fun synthetic => by simp [Activation.genuine,r.2.2]⟩
      · exact .inl (by simpa using events)
    · exact .inl (by simpa using events)

/-- The first part is `Session.again_exact`. The second goes the way of `wayland_copy_gate`. -/
theorem wayland_repeat_quiet : Spec.wayland_repeat_quiet := by
  refine ⟨fun s t now ok => (Session.again_exact ok).2,fun s t now out ok => ?_⟩
  exact copied_gate (Backend.repeated_ordinary ok).1

/-- `Loop.plan_paces` for the waiting, and the timer moves on with every repeat. -/
theorem wayland_repeat_waits : Spec.wayland_repeat_waits := by
  intro σ μ ε ρ τ δ lim s
  refine ⟨fun _ _ => Loop.plan_paces,fun t ok => ?_⟩
  obtain ⟨calm,out,turn⟩ := Loop.again_backend ok
  exact ⟨calm,fun due => Backend.repeated_later turn⟩

end LeanGtk.Proofs

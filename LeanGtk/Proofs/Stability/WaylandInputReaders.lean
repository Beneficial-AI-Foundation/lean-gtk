import LeanGtk.Spec.Stability.WaylandInputReaders

/-! # Checked Wayland keymaps and seat events (Plan.md §4.10 B-1, B-6, review/PLAN.md §8b) -/

namespace LeanGtk.Proofs
open Wayland

/-- The laws of the decoder, and the one step of the seat. -/
theorem wayland_keymap_checked : Spec.wayland_keymap_checked := by
  refine ⟨fun lim b map ok => ?_,fun _ _ _ _ _ _ _ ok sender code => Seat.State.receive_keymapped ok sender code⟩
  obtain ⟨a,b,c⟩ := XkbKeymap.decode_framed ok
  exact ⟨a,b,c,fun _ yes => XkbKeymap.decode_repeats ok yes,
    fun _ _ _ _ _ gives => XkbKeymap.decode_translate ok gives⟩

/-- Each check of the seat passes in turn. -/
theorem wayland_keymap_accepted : Spec.wayland_keymap_accepted :=
  fun _ _ lookup _ now _ _ _ header seat sender live code read length fits small good =>
    Seat.State.receive_keymap lookup now header seat sender live code read length fits small good

/-- The plan names the size and the callback, and a callback adds nothing to an error of the backend. -/
theorem wayland_keymap_framed : Spec.wayland_keymap_framed := by
  refine ⟨fun {m} _ {σ μ ε ρ τ δ lim} ops s => ?_,fun _ _ _ _ ok => Loop.keymap_accepted ok,
    fun _ _ _ _ _ _ ok => Session.receive_keymap ok⟩
  obtain ⟨k,eq,actions⟩ := Loop.perform_dispatch ops s
  refine ⟨k,eq,fun now e size resume n ok what => ?_⟩
  have action := actions now
  rw [ok] at action
  obtain ⟨small,size_,call⟩ := Loop.State.plan_keymap ok what
  refine ⟨small,size_,action,fun b => ⟨fun why bad => ?_,fun t done => ?_⟩⟩
  · rcases (call b).factor with ⟨err,a,c⟩ | ⟨_,_,a,_⟩
    · rw [show Backend.keymap s.program b = .error err from a] at bad
      cases bad
      exact c
    · rw [show Backend.keymap s.program b = .ok _ from a] at bad
      cases bad
  · have c := call b
    rw [done] at c
    exact c.success.1

/-- Read off the checks of an accepted step. -/
theorem seat_event_checked : Spec.seat_event_checked := fun _ _ _ _ _ _ _ ok => Seat.State.receive_checked ok

/-- Along a history the stream of the pointer stays closed without a window. -/
theorem seat_event_delivered : Spec.seat_event_delivered := by
  intro lim e width height first t xs s start run has c lookup f who args h raw now
    header seat sender live device read shown room means fits
  exact Seat.State.receive_delivers now (Session.run_devices run (Session.start_desk start).1 has).1
    header seat sender live device read shown room means fits

/-- The devices by induction over the history, the rest from one step. -/
theorem seat_state_checked : Spec.seat_state_checked := by
  refine ⟨fun _ _ _ _ _ _ _ start run has => (Session.run_devices run (Session.start_desk start).1 has).2,
    fun _ _ _ _ _ _ _ ok => ⟨fun sender code => (Seat.State.receive_devices ok).1 ⟨sender,code⟩,
      fun h => (Seat.State.receive_place ok h).1,fun h => (Seat.State.receive_place ok h).2,
      fun sender code => Seat.State.receive_info ok sender code⟩⟩

/-- An accepted frame passed the seat. Errors go up unchanged. -/
theorem seat_frame_passed : Spec.seat_frame_passed := by
  refine ⟨fun s title app f payload => ⟨fun _ ok => Session.receive_seat ok,?_⟩,?_,?_⟩
  · intro p seat why mine shown has bad
    cases got : s.receive title app f payload with
    | error err => exact ⟨err,rfl⟩
    | ok t =>
      have k := Session.receive_seat got
      rw [ite_eq_left mine] at k
      obtain ⟨_,q,own,_,_,_,_,shown',has',took,_⟩ := k
      rw [shown] at shown'; cases shown'
      rw [has] at has'; cases has'
      rw [bad] at took; cases took
  · intro σ μ ε ρ lim s t op out ok
    obtain ⟨xs,u,run,last⟩ := Loop.invoke_history ok
    exact ⟨xs,u,run,last,fun x m _ _ _ _ cause mine => run.passed m cause mine⟩
  · intro σ μ ε ρ τ δ lim s op outcome why actual bad
    rcases actual.factor with ⟨err,a,c⟩ | ⟨_,_,a,_⟩
    · rw [a] at bad; cases bad; exact c
    · rw [a] at bad; cases bad

end LeanGtk.Proofs

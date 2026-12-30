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

/-- Each step reads at the place that the last one left. -/
theorem seat_stream_read : Spec.seat_stream_read :=
  ⟨fun _ _ _ _ _ _ _ _ b ok fits => Backend.start_incoming ok b fits,
    fun _ b idle fits => Backend.settled_incoming idle b fits,
    fun _ _ _ busy inc ok => Backend.pump_waits busy inc ok,fun _ _ _ _ inc => Backend.step_reads inc⟩

private theorem callback_error {σ μ ε ρ τ δ : Type} {lim : Limits} {s : Loop.State σ μ ε ρ τ δ lim}
    {op : Backend.History.Call μ ρ} {why : Error} (bad : op.invoke s.program = .error why)
    {outcome : Result (Loop.State σ μ ε ρ τ δ lim)} (actual : Loop.Callback s op outcome) :
    outcome = .error why := by
  rcases actual.factor with ⟨err,a,c⟩ | ⟨_,_,a,_⟩
  · rw [a] at bad; cases bad; exact c
  · rw [a] at bad; cases bad

private theorem idle_group {lim : Limits} {g : Bool} {c : Session lim} {f : Wire.Frame}
    (free : g = false ∨ Backend.pointing c f = true) : ¬ (g = true ∧ Backend.pointing c f = false) := by
  rintro ⟨a,b⟩
  rcases free with h | h
  · rw [a] at h; cases h
  · rw [b] at h; cases h

private theorem asks_nothing {lim : Limits} {c : Session lim} {f : Wire.Frame} (mine : c.isInput f = true)
    (asked : c.ancillary f = .ok none) : c.keymapSize f = .ok none := Session.ancillary_none mine asked

/-- The error passes the session, the step and the callback unchanged. -/
theorem seat_stream_refused : Spec.seat_stream_refused := by
  intro σ μ ε ρ τ δ lim l
  refine ⟨?_,?_⟩
  · intro input b k stop f p seat why inc got free mine asked shown has refuses
    have r := Backend.step_reads inc
    dsimp only at r
    rw [got] at r
    dsimp only at r
    rw [ite_eq_right (idle_group free),asked] at r
    dsimp only at r
    rw [Session.receive_refused (keymap := none) mine (asks_nothing mine asked) (Nat.zero_le _) shown has refuses] at r
    exact ⟨r,fun _ actual => callback_error (op := .step input) r actual⟩
  · intro b n f waits what
    have r := Backend.keymap_reads b waits what
    refine ⟨fun ne => ?_,?_⟩
    · obtain ⟨why,bad⟩ := r.1 ne
      exact ⟨why,bad,fun _ actual => callback_error (op := .keymap b) bad actual⟩
    · intro p seat why eq mine asked shown has refuses
      have r := r.2 eq
      rw [Session.receive_refused mine (by rw [asked,← eq]; rfl) (Nat.zero_le _) shown has refuses] at r
      exact ⟨r,fun _ actual => callback_error (op := .keymap b) r actual⟩

/-- Nothing that the step does after the session can fail here. -/
theorem seat_stream_accepted : Spec.seat_stream_accepted := by
  intro σ μ ε ρ lim s c linked
  refine ⟨fun input b k stop f inc got free => ⟨?_,?_⟩,?_⟩
  · intro u alive mine asked took sent calm
    obtain ⟨going,none_⟩ := Backend.incoming_free inc
    obtain ⟨t,out,ok,samples,waits⟩ := Backend.step_accepts inc got free asked took
      ⟨linked,going,alive,Session.receive_still mine took,calm⟩ sent
    exact ⟨t,out,ok,samples,waits.trans none_⟩
  · intro what v asked sent
    exact Backend.step_halts inc got free asked linked sent
  · intro b f u going alive waits what free mine took sent
    have r := (Backend.keymap_reads b waits what).2 rfl
    rw [took] at r
    obtain ⟨_,x,_,_,at_,kind,_,_,_,_,_,quiet,_⟩ := Session.receive_keymap took
    refine r.2 ⟨linked,going,alive,Session.receive_still mine took,
      .inr ⟨.inl ?_,free,quiet⟩⟩ sent
    change ((c.client.registry.lookup f.objectId).any fun x => x.iface == "wl_pointer" && !x.retired) = false
    rw [at_]
    simp [kind]

/-- B-1, S-6. The count of the keymap decoder agrees with it and is linear in the input. -/
theorem wayland_keymap_work : Spec.wayland_keymap_work := fun lim b =>
  ⟨XkbKeymap.Work.decodeW_result lim b,XkbKeymap.Work.decodeW_bound lim b,XkbKeymap.Work.decodeW_large⟩

/-- B-1, S-6. The count of the reader of arguments agrees with it and is linear in the body. -/
theorem wayland_arguments_work : Spec.wayland_arguments_work := fun lim e s f =>
  ⟨Wire.Arguments.unpackW_result lim e s f,Wire.Arguments.unpackW_cost lim e s f⟩

/-- B-1, S-6. One operation on the tables of the client is a fixed number of paths and one pass over the windows. -/
theorem wayland_tables_work : Spec.wayland_tables_work := fun r c =>
  ⟨r.table_size,c.opened_le,fun h => ⟨⟨r.resolveW_result h,r.resolveW_cost h⟩,⟨r.retireW_result h,r.retireW_cost h⟩,
    fun name v => ⟨r.childW_result h name v,r.childW_cost h name v⟩⟩,
    fun id name v => ⟨r.serverW_result id name v,r.serverW_cost id name v⟩,
    fun id => ⟨r.deleteIdW_result id,r.deleteIdW_cost id⟩,
    fun h => ⟨c.presentableW_result h,by rw [← c.price_eq]; exact c.presentableW_cost h⟩⟩

private theorem price_out {a p e l k q : Nat} (price : p ≤ e + 3 * l + 100) :
    6 * a + 6 * p + 31000 + k + q + 2 * e ≤ 6 * a + 18 * l + 31600 + k + q + 8 * e := by omega

/-- B-1, S-6. The count of the seat agrees with it and is bounded, along a session by the limits alone. -/
theorem seat_event_work : Spec.seat_event_work := by
  refine ⟨fun s c lookup f payload now => ⟨Seat.Work.receiveW_result ..,by
    rw [← c.price_eq]; exact Seat.Work.receiveW_cost ..,
    Seat.Work.receiveW_early⟩,?_⟩
  intro lim _ _ _ _ _ _ _ start run has c lookup f payload now
  have cost := (Session.run_small run (Session.start_desk start).1 has).cost c lookup f payload now
  cases payload <;> exact Nat.le_trans cost (price_out c.price_le)

end LeanGtk.Proofs

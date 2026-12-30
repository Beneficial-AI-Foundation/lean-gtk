import LeanGtk.Spec.Stability.IBusText

/-! # Proofs for the IBus readers (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Proofs
open IBus

theorem ibus_text_bounded : Spec.ibus_text_bounded :=
  ⟨fun _ _ _ => Wire.Text.decode_iff,fun s _ h => Wire.boundary s h,Wire.Text.written⟩

theorem ibus_signal_checked : Spec.ibus_signal_checked := fun c _ =>
  ⟨fun _ _ => Wire.Context.signal_iff,fun _ => Wire.Context.signal_none,fun _ fits => c.signal_exists fits⟩

theorem ibus_reply_checked : Spec.ibus_reply_checked :=
  ⟨fun _ _ _ => ⟨fun _ => Wire.Context.handled_iff,fun _ => Wire.Context.acknowledged_iff⟩,
    fun _ _ _ _ _ => Wire.created_iff,fun _ _ sig body named some_ => Wire.Answers.exists named some_ sig body⟩

theorem ibus_signal_origin : Spec.ibus_signal_origin := fun run ok => Service.step_origin run ok

theorem ibus_signal_refused : Spec.ibus_signal_refused := by
  intro lim s sender m other
  refine ⟨fun t c hears => ⟨fun e good => Service.State.receive_accepted hears other good,fun e bad => ?_,
    fun none_ => Service.State.receive_other other (.inr ⟨t,c,hears,none_⟩)⟩,
    fun deaf => Service.State.receive_other other (.inl deaf)⟩
  obtain ⟨d,ok,msgs,over⟩ := Service.State.receive_malformed hears other bad
  exact ⟨d,ok,msgs,msgs ▸ Service.State.disconnected_mute s,over,over.receive⟩

theorem ibus_adapter_checked : Spec.ibus_adapter_checked := fun _ _ _ =>
  ⟨fun _ _ _ _ => Adapter.State.accept_text,fun _ _ _ _ => Adapter.State.accept_forward,
    fun _ => Adapter.State.live_iff,fun _ => Adapter.focused_public,fun _ => Adapter.State.accept_stale,
    fun _ => Adapter.State.accept_error⟩

theorem ibus_text_delivery : Spec.ibus_text_delivery := fun _ _ =>
  ⟨fun run ok => run.delivered ok,fun _ => X11.InputMethod.State.drain_stale,
    fun _ _ _ _ _ => X11.InputMethod.State.drain_delivers⟩

theorem ibus_ticket_retired : Spec.ibus_ticket_retired := fun first rest had left => first.retired rest had left

theorem ibus_reader_work : Spec.ibus_reader_work := by
  intro lim c
  refine ⟨fun v => ⟨Wire.Text.decodeW_result lim v,?_⟩,fun m => ⟨c.signalW_result lim m,?_⟩,
    fun owner serial m => ⟨Wire.createdW_result ..,c.handledW_result ..,c.acknowledgedW_result ..,
      Wire.answersW_cost lim c owner serial m⟩⟩
  · have := (Wire.Text.decodeW_pays lim v).1
    unfold Wire.Text.budget at this
    omega
  · have := c.signalW_cost lim m
    unfold Wire.Context.signalBudget Wire.Text.budget at this
    cases h : m.body.head? with
    | none => simpa only [h,Option.map_none,Option.getD_none] using this
    | some v =>
      simp only [h,Option.map_some,Option.getD_some] at this ⊢
      omega

theorem ibus_adapter_work : Spec.ibus_adapter_work := fun look trial s owner w out =>
  ⟨s.acceptW_result look trial owner w out,s.acceptW_cost look trial owner w out⟩

end LeanGtk.Proofs

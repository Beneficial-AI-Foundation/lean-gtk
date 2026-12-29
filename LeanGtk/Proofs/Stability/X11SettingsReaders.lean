import LeanGtk.Spec.Stability.X11SettingsReaders

/-! # Exact RandR reply and XSETTINGS property consumption (Plan.md §4.10 B-1, review/PLAN.md §8a) -/

namespace LeanGtk.Proofs
open X11.RandR

/-- Apply the packet window and body count laws to both entry points. -/
theorem randr_reply_consumed : Spec.randr_reply_consumed :=
  fun _ _ _ => ⟨fun _ _ _ h => read_consumed h, fun _ _ h => decode_consumed h⟩

/-- Use the production decoder's record induction and final cursor check. -/
theorem xsettings_property_consumed : Spec.xsettings_property_consumed :=
  fun _ _ _ h => X11.XSettings.decode_complete h

/-- The three count and timestamp words and twelve padding bytes precede the first monitor. -/
theorem randr_monitor_fields : Spec.randr_monitor_fields := by
  intro lim r snap s ok
  obtain ⟨fields,_⟩ := replyBody_fields ok
  simp only [BodyFields] at fields
  obtain ⟨_,_,_,d,_,_,time,n,total,pad,_,_,_,_,_,rows,distinct⟩ := fields
  open X11.Wire Bytes.Reader in
    exact ⟨d,chain (chain (chain (u32le_step time) (u32le_step n))
      (u32le_step total)) (skip_step pad),rows,distinct⟩

/-- Compare the sequence-selected production decoder with the stream reader. -/
theorem randr_wire_agreement : Spec.randr_wire_agreement :=
  fun _ _ _ _ frame tag => wire_iff frame tag

/-- Propagate framing outcomes through the actual client and session wrappers. -/
theorem randr_stream_framing : Spec.randr_stream_framing :=
  fun _ s _ => ⟨fun _ err => framing_error s err,fun _ live short => need s live short,
    fun room => ⟨X11.Wire.Packet.inspect_short room,
      fun _ full words => X11.Wire.Packet.inspect_reply room full words⟩⟩

/-- Use the absolute serial from the FIFO, including earlier void requests. -/
theorem randr_session_reply : Spec.randr_session_reply :=
  fun _ s _ _ _ _ _ frame tag waiting =>
    ⟨caller s frame tag waiting,malformed s frame tag waiting⟩

/-- Both pacing choices reach the same checked decoder. -/
theorem randr_backend_reply : Spec.randr_backend_reply :=
  fun _ _ _ _ _ m s _ =>
    ⟨pointed_rejected m,fun _ live short => pointed_need m s live short,
      fun _ _ _ _ frame tag waiting => pointed m s frame tag waiting⟩

/-- Combine the submission guard and the connection's actual reply decoders. -/
theorem randr_negotiation : Spec.randr_negotiation :=
  fun _ => ⟨X11.Client.State.issue_randr_query,
    fun _ _ _ _ _ _ _ _ _ _ ok data => X11.Client.State.randr_discovery ok data,
    X11.Client.State.issue_randr,fun s _ _ _ _ frame tag waiting => version_caller s frame tag waiting⟩

/-- The submitting client and the invalidation step refer to one serial. -/
theorem randr_monitor_ticket : Spec.randr_monitor_ticket :=
  fun _ _ => ⟨fun _ head sent => X11.MultiSession.State.poll_monitor head sent,
    fun _ _ _ active ok => X11.MultiSession.State.invalidate_ticket active ok⟩

/-- Follow both session paths and the pointed wrapper to the installed state. -/
theorem randr_monitor_installation : Spec.randr_monitor_installation :=
  fun _ _ _ _ _ m s _ _ _ _ frame tag waiting => installation m s frame tag waiting

/-- Invert the production wrappers and use the session invalidation and wire proofs. -/
theorem randr_monitor_invalidation : Spec.randr_monitor_invalidation :=
  fun _ _ _ _ _ m s _ _ _ _ _ _ _ ok => invalidation m s ok

namespace RandRStart
open X11 X11.Wire

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def cfg : Startup.Config := {title := "Discovery",size := ⟨200,100⟩,xsettings := true}

private def initial : Bool :=
  match Client.start Limits.default info cfg.screen with
  | .error _ => false
  | .ok c =>
    match MultiSession.start cfg c with
    | .error _ => false
    | .ok s =>
      match s.poll with
      | .ok (some w) => w.serial == 1 && !w.retry && w.bytes[0]? == some 16
      | _ => false

private theorem witness : initial = true := by rfl

end RandRStart

/-- Invert both startup paths and check that atom discovery can begin on
a packed TrueColor screen with the settings watch enabled. -/
theorem randr_monitor_initial : Spec.randr_monitor_initial := by
  constructor
  · intro lim cfg s
    refine ⟨fun _ _ fresh init => X11.MultiSession.start_initial fresh init,?_⟩
    intro r next ok
    obtain ⟨init,setup⟩ := X11.MultiSession.connect_initial ok
    exact ⟨init,setup,init.install⟩
  · open RandRStart in
      have h := witness
      unfold initial at h
      split at h <;> try contradiction
      rename_i c fresh
      split at h <;> try contradiction
      rename_i s init
      split at h <;> try contradiction
      rename_i w sent
      simp at h
      exact ⟨cfg,info,c,s,w,fresh,init,X11.MultiSession.start_initial fresh init,sent,h.1.1,h.1.2,h.2⟩

/-- Combine FIFO lookup with phase inversion at the ticket's absolute serial. -/
theorem randr_ticket_consistency : Spec.randr_ticket_consistency :=
  fun _ _ _ _ _ valid => ⟨pending_ticket valid,fun _ out kind => valid.pending out kind,
    fun _ ticket => ⟨valid.2.2.1,valid.ticket ticket⟩⟩

/-- Follow the real client submission and continuation, preserving the
ordered monitor projection through both ordinary polls and barriers. -/
theorem randr_poll_consistency : Spec.randr_poll_consistency := by
  intro lim s
  refine ⟨fun blocked => X11.MultiSession.State.poll_blocked blocked,?_⟩
  intro w ok
  obtain ⟨retry,barrier,sent⟩ := X11.MultiSession.State.poll_pressure ok
  refine ⟨retry,barrier,sent,?_⟩
  intro root log valid
  obtain ⟨after,serial,p,push,sync⟩ := X11.MultiSession.State.poll_consistent valid ok
  exact ⟨after,serial,p,push,fun h => (sync h).1⟩

/-- Compose the actual FIFO read with the paced and cursor wrappers
before tracking the session and unread suffix through admission. -/
theorem randr_read_consistency : Spec.randr_read_consistency := by
  intro σ μ ε ρ lim s
  constructor
  · intro old session
    refine ⟨Link.rejected_read session,?_⟩
    intro root log reachable valid
    exact ⟨fun _ _ _ _ _ => Link.pointed_history reachable valid,
      fun _ _ => Link.read_outcome reachable session valid⟩
  intro before t
  exact ⟨fun _ => Link.read_consistent before,fun _ => Link.deferred_consistent before,
    fun _ => Link.display_consistent before⟩

end LeanGtk.Proofs

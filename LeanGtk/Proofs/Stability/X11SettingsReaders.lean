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

namespace RandRDriver
open X11

-- A packed TrueColor setup followed by nine InternAtom replies, BIG
-- and DPI fallback, QueryExtension and QueryVersion. See Tests.X11.Multi
-- and Tests.X11.RandRSession for the corresponding transport fixtures.
private def setup : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (p : Array UInt8) : ByteArray := ⟨p ++ Array.replicate (32-p.size) 0⟩

private def discovery : ByteArray := Id.run do
  let mut b := setup
  for i in [1:10] do
    b := b ++ packet #[1,0,i.toUInt8,0,0,0,0,0,100+i.toUInt8]
  return b ++ packet #[1,0,10] ++ packet #[1,0,11] ++ packet #[1,0,12,0,0,0,0,0,1,140,90] ++
    packet #[1,0,13,0,0,0,0,0,1,0,0,0,5]

open Bytes MultiSession

private abbrev S := MultiSession.State Limits.default
private def config : Startup.Config := {title := "Test",size := ⟨32,32⟩}

private def follow (s : S) (r : Reader) : List Bool → Option S
  | [] => some s
  | true :: rest => match s.poll with
    | .ok (some w) => follow w.state r rest
    | _ => none
  | false :: rest => match s.receiveBatches r with
    | .ok (.ready t _ _ next) => follow t next rest
    | _ => none

private def script : List Bool :=
  List.replicate 9 true ++ List.replicate 9 false ++
    [true,true,false,false,true,false,true,false,true,true]

private def snapshot : ByteArray :=
  packet #[1,0,15,0,7,0,0,0,9,0,0,0,1,0,0,0,1] ++
    ⟨#[11,0,0,0,1,0,1,0, 0,0,0,0,192,3,224,1,254,0,0,0,127,0,0,0,21,0,0,0]⟩

private def reached : Bool :=
  match connect Limits.default config (Reader.ofBytes discovery) with
  | .ok (.ready s r) =>
    match follow s r script with
    | some w =>
      match w.receiveBatches (Reader.ofBytes snapshot) with
      | .ok (.ready u (.response d) _ next) =>
        !w.client.closed && w.monitorTicket? 15 == some false && !u.client.closed &&
          d.state.acknowledged == 15 && next.atEnd && u.monitorTicket? 15 == none &&
          u.monitors.any (fun snap => snap.timestamp == 9 && snap.monitors.size == 1)
      | _ => false
    | none => false
  | _ => false

-- Evaluate only a closed Boolean. The path itself follows the real
-- writer and reader equations, with no assumed consistency premise.
private theorem witness : reached = true := by decide +kernel

private theorem path {s t : S} {r : Reader} {xs : List Bool}
    (init : PacketReachable s) (ok : follow s r xs = some t) : PacketReachable t := by
  induction xs generalizing s r with
  | nil => cases ok; exact init
  | cons send _ ih =>
    cases send <;> simp only [follow] at ok <;> split at ok <;> try contradiction
    · rename_i call
      exact ih (.step init (.batch call)) ok
    rename_i call
    exact ih (.step init (.write call)) ok

end RandRDriver

/-- Derive FIFO agreement at every scheduler prefix, then exhibit
a checked connection that negotiates, requests and installs a monitor. -/
theorem randr_monitor_reachable : Spec.randr_monitor_reachable := by
  constructor
  · intro σ μ ε ρ lim p cfg name data mode now policy ime initial out ok requested available paced latched
    obtain ⟨start,all⟩ := Link.initialized ok requested available paced latched
    refine ⟨(Link.opened ok requested available paced latched).1,?_,?_⟩
    · intro seen t run
      have good := all run
      exact ⟨good.monitored,fun _ _ pre => (Link.before_consistent good pre).monitored,
        fun stop _ _ => Link.halted_forever stop⟩
    intro seen edges t run edge mem
    obtain ⟨call,before,after⟩ := Link.member_consistent start run mem
    exact ⟨call,before.monitored,after.monitored⟩
  · open RandRDriver in
      have h := witness
      unfold reached at h
      split at h <;> try contradiction
      rename_i s r setupOK
      split at h <;> try contradiction
      rename_i w followed
      split at h <;> try contradiction
      rename_i u d events next got
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨alive,issued⟩,live⟩,serial⟩,complete⟩,clear⟩,snap,stored,time,count⟩ := h
      exact ⟨w,u,_,d,events,next,path (.setup setupOK) followed,alive,issued,got,serial,complete,
        live,clear,snap,stored,time,count⟩

/-- B-1, S-6. Both framing policies use the same counted body. Retain
the extra size traversal in the pending-kind production reader. -/
theorem randr_reply_work : Spec.randr_reply_work := by
  intro lim kind
  have session := X11.Wire.Reply.randrReadW_spec lim kind
  exact ⟨Work.payload_spec lim kind,session,Work.exactW_spec session,
    fun seq => ⟨Work.readW_spec lim seq kind,Work.exactW_spec (Work.readW_spec lim seq kind)⟩⟩

/-- B-1, B-3. The invariant needs only a start without a session, whatever the callbacks are. -/
theorem scoped_randr_monitor_reachable : Spec.scoped_randr_monitor_reachable := by
  intro σ μ ε ρ lim k cfg name data now first out shared paced latched ok start
  obtain ⟨_,_,empty,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  have good : Link.Consistent start := by
    intro _ _ present
    rw [show start.session = none from empty] at present
    contradiction
  refine ⟨empty,fun seen t run => ?_,fun seen edges t run edge mem => ?_⟩
  · have good := Link.turns_consistent good run
    exact ⟨good.monitored,fun _ _ pre => (Link.before_consistent good pre).monitored,
      fun stop _ _ => Link.halted_forever stop⟩
  · obtain ⟨call,before,after⟩ := Link.member_consistent good run mem
    exact ⟨call,before.monitored,after.monitored⟩

namespace SettingsRun
open X11 X11.Wire Bytes MultiSession RandRDriver

private def watched : Startup.Config := {title := "Test",size := ⟨32,32⟩,xsettings := true}

private inductive Act where
  | write | watch | read (b : ByteArray)

private def go (s : S) : List Act → Option S
  | [] => some s
  | .write :: rest => match s.poll with
    | .ok (some w) => go w.state rest
    | _ => none
  | .watch :: rest => match s.pollSettings with
    | .ok (some (t,_)) => go t rest
    | _ => none
  | .read b :: rest => match s.receiveBatches (Reader.ofBytes b) with
    | .ok (.ready t _ _ _) => go t rest
    | _ => none

private def attributes (n mask : UInt8) : Act :=
  .read (packet #[1,0,n,0,3,0,0,0,53,0,0,0,1] ++ ⟨#[255,255,127,0,mask,0,0,0,0,0,0,0]⟩)

private def owner (n : UInt8) : Act := .read (packet #[1,0,n,0,0,0,0,0,90])

-- Twelve atoms, no BIG-REQUESTS, no DPI resource, no RandR, a keyboard with one key, and then the watch:
-- the root, the selection under a grab, the window, its events, the property (serial 5, no settings) and the owner again.
private def script : List Act :=
  List.replicate 12 .write ++
    (List.range 12).map (fun i => .read (packet #[1,0,(i+1).toUInt8,0,0,0,0,0,(101+i).toUInt8])) ++
  [.write,.write,.read (packet #[1,0,13]),.read (packet #[1,0,14]),.write,.read (packet #[1,0,15]),
    .write,.write,.read (packet #[1,2,16,0,4] ++ ⟨#[97,0,0,0,65,0,0,0,98,0,0,0,66,0,0,0]⟩),
    .read (packet #[1,0,17]),
    .watch,attributes 18 8,.watch,owner 21,.watch,attributes 22 16,.watch,owner 25,
    .watch,.read (packet #[1,8,26,0,3,0,0,0,112,0,0,0,0,0,0,0,12] ++ ⟨#[0,0,0,0,5,0,0,0,0,0,0,0]⟩),
    .watch,owner 27]

private def shown (script : List Act) : Bool :=
  match connect Limits.default watched (Reader.ofBytes setup) with
  | .ok (.ready s _) =>
    match go s script with
    | some t => !t.client.closed && t.client.settings.any (·.serial == some 5)
    | none => false
  | _ => false

private theorem witness : shown script = true := by decide +kernel

private theorem path {s t : S} {xs : List Act} (init : PacketReachable s) (ok : go s xs = some t) :
    PacketReachable t := by
  induction xs generalizing s with
  | nil => cases ok; exact init
  | cons act _ ih =>
    cases act <;> simp only [go] at ok <;> split at ok <;> try contradiction
    all_goals rename_i call
    · exact ih (.step init (.write call)) ok
    · exact ih (.step init (.settings call)) ok
    · exact ih (.step init (.batch call)) ok

end SettingsRun

/-- Use the one path of an answer through the client and session readers, and the steps of the watch. -/
theorem xsettings_session_answer : Spec.xsettings_session_answer := by
  intro lim
  refine ⟨?_,fun _ _ _ _ _ _ _ _ _ watch read hit other calm ok =>
      X11.MultiSession.State.settings_answer watch read hit other calm ok,
    fun _ _ _ reach reading hit => ⟨(reach.read_answer reading hit).1,(reach.read_answer reading hit).2,
      fun _ _ _ own good => reach.accepted reading hit own good⟩,
    fun _ _ reach hit direct fresh => ⟨fun refused => reach.refused refused hit direct fresh,
      fun _ _ _ _ own answer accepted => reach.confirmed accepted hit direct fresh own answer⟩,
    fun _ _ _ _ ok => X11.SettingsWatch.State.poll_keeps ok⟩
  intro s r p next e frame plain bad
  have raw : ∃ e, s.client.receive r = .error e := by
    simp only [X11.Client.State.receive,frame,plain,bind,Except.bind,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte]
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · rename_i ok; rw [bad] at ok; cases ok
  obtain ⟨e,raw⟩ := raw
  have failed : s.receiveBatches r = .error e := by
    simp only [X11.MultiSession.State.receiveBatches,X11.Client.State.receiveKeyed,X11.Client.State.receivePeers,
      X11.Client.State.receiveShared,X11.Client.State.receiveSettings,raw,bind,Except.bind]
  exact ⟨e,failed,by simp only [X11.MultiSession.State.receivePaced,failed,bind,Except.bind]⟩

/-- Every live session of a driver is one that packets can reach, and there the watch has only made its own steps. -/
theorem xsettings_published : Spec.xsettings_published := by
  refine ⟨fun _ _ path => path.preferences,?_,?_,?_⟩
  · intro σ μ ε ρ lim p cfg name data mode now policy ime initial out ok requested available paced latched
      shared start seen t run live wire session
    obtain ⟨_,path,_⟩ := ((Link.initialized ok requested available paced latched).2 run).monitored live wire session
    exact path.preferences
  · intro σ μ ε ρ lim k cfg name data now first out shared paced latched ok start seen t run live wire session
    obtain ⟨_,_,empty,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
    have good : Link.Consistent start := by
      intro _ _ present
      rw [show start.session = none from empty] at present
      contradiction
    obtain ⟨_,path,_⟩ := (Link.turns_consistent good run).monitored live wire session
    exact path.preferences
  · open SettingsRun in
      have h := witness
      -- The proof below is about any script.
      generalize script = steps at h
      unfold shown at h
      split at h
      · rename_i s r setupOK
        split at h
        · rename_i t run
          simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true,beq_iff_eq] at h
          obtain ⟨live,w,present,serial⟩ := h
          exact ⟨t,w,path (.setup setupOK) run,live,present,serial⟩
        · cases h
      · cases h

/-- The charges of the counted reader, and the depth of a balanced tree. -/
theorem xsettings_work : Spec.xsettings_work := by
  refine ⟨fun lim b => ⟨X11.XSettings.decodeW_result ..,X11.XSettings.decodeW_cost ..⟩,fun lim b snap ok => ?_,
    fun map name entry => ?_⟩
  · obtain ⟨few,short⟩ := X11.XSettings.decode_small ok
    refine ⟨snap.preferencesW_result,Nat.le_trans snap.preferencesW_cost ?_⟩
    have := TreeWork.levels_mono few
    unfold X11.XSettings.entryCap at this
    omega
  · obtain ⟨a,b,c,_⟩ := TreeWork.operations map name entry
    have small := TreeWork.price_le map
    exact ⟨⟨a.1,Nat.le_trans a.2 small⟩,⟨b.1,Nat.le_trans b.2 small⟩,⟨c.1,Nat.le_trans c.2 small⟩⟩

end LeanGtk.Proofs

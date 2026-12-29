import LeanGtk.Backend.Portal.PumpHistory
import LeanGtk.Backend.X11.SourceHistory
import LeanGtk.Backend.X11.FrameHistory
import LeanGtk.Backend.X11.Portal

/-! # X11 portal pump history (Plan.md §4.9–11, review/PLAN.md §3c)

The projection retains each application input (including empty-source
checks), and the callback history retains its pre-model and decision.
Entropy bytes are supplied externally. Only their use and length are checked.
-/
namespace LeanGtk.Driver.Loop
open DBus Portal.Dispatch
variable {σ μ ε : Type}

/-- The request shapes that need a fresh token, before dispatch validation. -/
def portalToken (r : Commands.Receipt μ ε) : Bool :=
  r.request matches .privileged _ (.openURI _) | .privileged _ (.openDialog _)

/-- Token from the actual byte sequence, with unambiguous decimal separators. -/
def handleToken (entropy : ByteArray) : String :=
  entropy.data.foldl (fun s b => s ++ "_" ++ toString b.toNat) "lgtk"

/-- Input presented to the portal, including the parent of a dialog. -/
def portalInput (u : Update σ μ ε) : Result (Input σ μ ε .default) := do
  let some item := u.source | return .check u.windows u.now
  if portalToken item.2 then
    if u.entropy.size != 16 then throw (.protocol "OpenURI" "missing handle entropy")
    let parent := if (asked item.1 item.2).isEmpty then "" else Portal.FileChooser.parentWindow u.window
    return .submit u.windows u.now item (handleToken u.entropy) parent
  return .submit u.windows u.now item

/-- Completions retain their own recipient when routed to the loop. -/
def portalRoute (complete : Completion → Option μ) (d : Decision μ ε .default) :
    Pump.Decision (Portal.Dispatch.State μ ε .default) (Notice μ) :=
  {d with messages := d.messages.filterMap (fun c => (complete c).map (.message c.owner))}

/-- The production grant realizes the adapter by definitional equality. -/
theorem portals_adapter (σ μ ε : Type) (address : Address) (complete : Completion → Option μ) :
    History.Adapter address (portals σ μ ε address complete).config
      (portalInput (σ := σ)) (portalRoute complete) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Empty-source updates are checks of the current windows and time. -/
theorem portalInput_none (u : Update σ μ ε) (h : u.source = none) :
    portalInput u = .ok (.check u.windows u.now) := by
  simp [portalInput,h]; rfl

/-- Exact submission and entropy rejection branches of the decoder. -/
theorem portalInput_some (u : Update σ μ ε) {item : WindowRoster.Owner × Commands.Receipt μ ε}
    (h : u.source = some item) :
    portalInput u =
      if portalToken item.2 then
        if u.entropy.size = 16 then
          .ok (.submit u.windows u.now item (handleToken u.entropy)
            (if (asked item.1 item.2).isEmpty then "" else Portal.FileChooser.parentWindow u.window))
        else .error (.protocol "OpenURI" "missing handle entropy")
      else .ok (.submit u.windows u.now item) := by
  cases tok : portalToken item.2 <;> by_cases size : u.entropy.size = 16 <;>
    simp [portalInput,h,tok,size,throw,throwThe,pure,Except.pure,bind,Except.bind] <;> rfl

end LeanGtk.Driver.Loop

namespace LeanGtk.Driver.XHost.Source
open DBus Portal.Dispatch.History
variable {σ μ ε ρ : Type} {address : Address} {complete : Portal.Dispatch.Completion → Option μ}
  {first last : Endpoint (Model μ ε) σ μ ε} {past : List (Call σ μ ε)} {uid : UInt32}

/-- Projection to callback positions. Keep decoding failures visible. -/
def translated : Call σ μ ε → List (Result (Portal.Dispatch.Input σ μ ε .default))
  | .application u => [Loop.portalInput u]
  | _ => []

/-- Positional correspondence. For every callback split, retain both pump
projections, the actual pre-model and scheduled transition, and the
serialized batch with its ordered issued callbacks. -/
def Positions (address : Address) (complete : Portal.Dispatch.Completion → Option μ)
    (ρ : Type) (first last : Endpoint (Model μ ε) σ μ ε)
    (past : List (Call σ μ ε)) (calls : List (Callback σ μ ε .default)) : Prop :=
  let policy := (Loop.portals σ μ ε address complete).hooks
  ∀ pre c post, calls = pre ++ c :: post →
    ∃ left u right, past = left ++ .application u :: right ∧
      left.flatMap translated = pre.map (fun k => .ok k.input) ∧
      right.flatMap translated = post.map (fun k => .ok k.input) ∧
      Loop.portalInput u = .ok c.input ∧ c.before.application c.input = .ok c.result ∧
      ∃ host : Loop.State (Model μ ε) σ μ ε ρ, ∃ old next x out r t o,
        Calls ρ policy first left old.pump ∧ host.service = some old ∧ old.hooks = policy ∧
        host.Scheduled x out r t (.application u) ∧
        (host.serviceStep (.application u) t).service = some next ∧
        Pump.step old.pump (.application u) = .ok o ∧ next.pump = o.state ∧
        c.before = old.pump.model ∧
        Pump.Committed (Loop.portals σ μ ε address complete).config old.pump
          (Loop.portalRoute complete c.result) .empty o ∧
        Calls ρ policy next.pump right last

/-- Project every live ordered pump prefix to one connection with exactly
the decoded application inputs. Repeated equal inputs keep their positions. -/
theorem Calls.project (trace : Calls ρ (Loop.portals σ μ ε address complete).hooks first past last)
    (launch : Pump.start .default (Loop.portals σ μ ε address complete).config uid = .ok first) :
    ∃ calls : List (Callback σ μ ε .default), Aligned address last calls ∧
      past.flatMap translated = calls.map (fun c => .ok c.input) ∧
      Positions address complete ρ first last past calls := by
  have a := Loop.portals_adapter σ μ ε address complete
  induction trace with
  | start => exact ⟨[],Aligned.start launch,rfl,by intro _ _ _ eq; simp at eq⟩
  | @more earlier old next x out r t i host prior link hooks work live ih =>
    obtain ⟨o,step,open_,kept,_⟩ := Loop.State.serviceStep_live link live
    obtain ⟨calls,aligned,eq,positions⟩ := ih
    have run := prior.reachable launch
    by_cases app : ∃ u, i = .application u
    · obtain ⟨u,rfl⟩ := app
      obtain ⟨input,d,decode,decide,commit,aligned'⟩ := a.application_step run aligned step
      refine ⟨_,kept.pump.symm ▸ aligned',by simp [eq,translated,decode],?_⟩
      intro pre c post split
      rcases List.eq_nil_or_concat post with rfl | ⟨rest,k,rfl⟩
      · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
        exact ⟨_,_,[],rfl,eq,rfl,decode,decide,host,old,next,x,out,r,t,o,prior,
          link,hooks,work,live,step,kept.pump,rfl,commit,.start⟩
      rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
      obtain ⟨prev,rfl⟩ := List.append_singleton_inj.mp split
      obtain ⟨l,v,r',h,hl,hr,hd,hc,z,b,e,y,w,q,s,p,before,link',hooks',work',live',
        step',installed,model,batch,after⟩ := positions pre c rest prev
      exact ⟨l,v,r' ++ [.application u],by simp [h],hl,by simp [hr,translated,decode],hd,hc,
        z,b,e,y,w,q,s,p,before,link',hooks',work',live',step',installed,model,batch,
        .more host after link hooks work live⟩
    · have empty : translated i = [] := by
        cases i <;> first | rfl | exact (app ⟨_,rfl⟩).elim
      have aligned' := a.other_step run aligned step (not_exists.mp app) open_
      refine ⟨calls,kept.pump.symm ▸ aligned',by simp [empty,eq],?_⟩
      intro pre c post split
      obtain ⟨l,v,r',h,hl,hr,hd,hc,z,b,e,y,w,q,s,p,before,link',hooks',work',live',
        step',installed,model,batch,after⟩ := positions pre c post split
      exact ⟨l,v,r' ++ [i],by simp [h],hl,by simp [hr,empty],hd,hc,
        z,b,e,y,w,q,s,p,before,link',hooks',work',live',step',installed,model,batch,
        .more host after link hooks work live⟩

/-- The same trace used for receipt origin also yields the connection,
with no extra model or authorization-history hypothesis. -/
theorem Evidence.connection
    {firstBus bus : Loop.Service (Model μ ε) σ μ ε} {profile : Option Windows.Restricted.Profile}
    {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
    {beginning current : Batch (Model μ ε) σ μ ε ρ}
    {settings : Option (Runtime.Config μ .default)}
    {entries : List (Windows.History.Entry σ μ ε ρ .default)}
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning current settings entries past)
    {caller : String} (named : bus.pump.uniqueName = some caller) :
    ∃ calls : List (Callback σ μ ε .default), Connection address caller bus.pump.model calls ∧
      past.flatMap translated = calls.map (fun c => .ok c.input) ∧
      Positions address complete ρ firstBus.pump bus.pump past calls := by
  obtain ⟨_,_,_,_,_,queue,_⟩ := proof.ordered
  have trace := queue.calls
  rw [proof.initialHooks] at trace
  obtain ⟨calls,aligned,eq,pos⟩ := trace.project proof.launch
  unfold Aligned at aligned
  rw [named] at aligned
  exact ⟨calls,aligned,eq,pos⟩

end LeanGtk.Driver.XHost.Source

namespace LeanGtk.Driver.Loop
open DBus Portal.Dispatch

variable {σ μ ε ρ : Type} {address : Address} {complete : Completion → Option μ}
  {u : Update σ μ ε}

/-- Recover the exact source, snapshots and token of an accepted submission. -/
theorem portalInput_submit {windows : Windows.State σ μ .default} {now : Instant}
    {item : WindowRoster.Owner × Commands.Receipt μ ε} {token parent : String}
    (ok : portalInput u = .ok (.submit windows now item token parent)) :
    u.source = some item ∧ u.windows = windows ∧ u.now = now ∧
      (if portalToken item.2 then
        u.entropy.size = 16 ∧ token = handleToken u.entropy ∧
          parent = (if (asked item.1 item.2).isEmpty then ""
            else Portal.FileChooser.parentWindow u.window)
       else token = "" ∧ parent = "") := by
  cases h : u.source with
  | none => rw [portalInput_none u h] at ok; cases ok
  | some pair =>
    rw [portalInput_some u h] at ok
    split at ok
    · split at ok <;> try contradiction
      cases ok
      simp [*]
    · cases ok
      simp [*]

/-- The loop only attaches bytes when requested by this portal. Accepted
requests that need a token have exactly sixteen bytes. -/
theorem State.Scheduled.portal_entropy
    {s : Loop.State (Portal.Dispatch.State μ ε .default) σ μ ε ρ}
    {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}
    {r : Posix.Ready} {t : Instant} {b : Service (Portal.Dispatch.State μ ε .default) σ μ ε}
    {input : Input σ μ ε .default}
    (scheduled : s.Scheduled x out r t (.application u)) (link : s.service = some b)
    (hooks : b.hooks = (portals σ μ ε address complete).hooks)
    (ok : portalInput u = .ok input) :
    u.needsToken = (u.source.any fun item => portalToken item.2) ∧
      (if u.needsToken then u.entropy.size = 16 else u.entropy = .empty) := by
  have aux {i : Pump.Input (Update σ μ ε)} (sched : s.Scheduled x out r t i)
      (eq : i = .application u) :
      u.needsToken = (u.source.any fun item => portalToken item.2) ∧
        (u.needsToken = false → u.entropy = .empty) := by
    cases sched with
    | direct _ other => exact (other _ eq).elim
    | written => contradiction
    | read => split at eq <;> contradiction
    | @application v entropy work =>
      cases eq
      obtain ⟨_,_,_,_,_,_,needs,_⟩ := State.work_source link work
      rw [hooks] at needs
      exact ⟨needs,by simp; grind⟩
  obtain ⟨needs,empty⟩ := aux scheduled rfl
  refine ⟨needs,?_⟩
  split
  · rename_i yes
    rw [needs] at yes
    cases h : u.source with
    | none => simp [h] at yes
    | some pair =>
      simp [h] at yes
      rw [portalInput_some u h,ite_eq_left yes] at ok
      split at ok <;> first | assumption | contradiction
  · exact empty (by simp_all)

end LeanGtk.Driver.Loop

/-! ## Portal command classification at the producing event -/

namespace LeanGtk.Driver.XHost.Source

open DBus Portal.Dispatch

variable {σ μ ε ρ : Type} {address : Address} {complete : Completion → Option μ}
  {prior created current : Endpoint (Model μ ε) σ μ ε} {i : Call σ μ ε}
  {o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default}
  {bytes : ByteArray} {reply : ByteArray} {d : Decision μ ε .default}

/-- Control frames preserve the protocol prefix, command order, actual
session serials and issued callback order. No frame in this list can
call a privileged portal method. -/
structure Housekeeping (address : Address) (complete : Completion → Option μ)
    (base : Endpoint (Model μ ε) σ μ ε) (d : Decision μ ε .default)
    (reply : ByteArray) (o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default)
    (bytes : ByteArray) : Prop where
  allowed : Controls d.commands
  commit : Pump.Committed (Loop.portals σ μ ε address complete).config base
    (Loop.portalRoute complete d) reply o
  pending : o.state.model.callPending = false
  frames : ∃ wire frames final, base.SessionIs wire ∧
    Pump.Serialized wire reply d.commands.toList frames final ∧
    bytes = Pump.frameBytes reply frames ∧
    o.state.model = frames.foldl (fun m f => m.issued f.tag f.write.serial) d.model ∧
    ∀ f ∈ frames, Control (.send f.tag f.request) ∧
      ∀ call, f.request = .call call → ¬ PrivilegedMethod call

private theorem issued_clear (frames : List (Pump.Frame .default)) (m : Model μ ε)
    (clear : m.callPending = false) :
    (frames.foldl (fun s f => s.issued f.tag f.write.serial) m).callPending = false := by
  induction frames generalizing m with
  | nil => exact clear
  | cons f rest ih =>
    apply ih
    rw [← State.pending_eq,(m.issued_pending (σ := Unit) _ _).2.2.1,State.pending_eq,clear]

theorem housekeeping (allowed : Controls d.commands) (clear : d.model.callPending = false)
    (commit : Pump.Committed (Loop.portals σ μ ε address complete).config prior
      (Loop.portalRoute complete d) reply o)
    (pending : o.state.write? = some (bytes,0)) :
    Housekeeping address complete prior d reply o bytes := by
  obtain ⟨wire,frames,final,session,serialized,_,issued,_,storage⟩ :=
    (Loop.portals_adapter σ μ ε address complete).frames commit
  refine ⟨allowed,commit,by rw [issued]; exact issued_clear _ _ clear,
    wire,frames,final,session,serialized,?_,issued,?_⟩
  · rw [storage.write] at pending
    split at pending <;> cases pending
    rfl
  intro f mem
  obtain ⟨left,right,pos⟩ := List.mem_iff_append.mp mem
  obtain ⟨pre,post,eq,_⟩ := serialized.position pos
  have safe := allowed (.send f.tag f.request) (Array.mem_toList_iff.mp (by rw [eq]; simp))
  exact ⟨safe,fun call h => (h ▸ safe : Control (.send f.tag (.call call))).not_privileged⟩

/-- A protected application decision becomes one complete wire message.
The pending model and the encoded message use the same request, assigned
serial and issued callback. Tracking-table storage is a separate result. -/
structure MethodBatch (prior : Endpoint (Model μ ε) σ μ ε) (u : Loop.Update σ μ ε)
    (d : Decision μ ε .default) (job : Portal.Dispatch.Job μ ε) (req : Portal.Commands.Prepared)
    (tag : UInt32) (w : Session.Write .default)
    (o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default)
    (bytes : ByteArray) : Prop where
  empty : u.source = none
  checked : prior.model.application (.check u.windows u.now) = .ok d
  previous : prior.model.job = some job
  prepared : ∃ window, live u.windows job.owner = some window ∧
    Portal.Commands.prepare .default (ledger u.windows u.now window) job.peer job.receipt = .ok req
  privileged : PrivilegedMethod (method req.payload)
  singleton : d.commands = #[.send tag (.call (method req.payload))]
  session : ∃ wire, prior.SessionIs wire ∧ wire.call (method req.payload) = .ok w
  installed : o.state.SessionIs w.state
  issued : o.state.model = d.model.issued tag w.serial
  retained : o.state.model.job = some job
  payload : o.state.model.pending? = some req.payload
  pending : o.state.model.callPending = true
  first : o.state.model.firstByte u.windows u.now = true
  recheck : ∀ (windows : Windows.State σ μ .default) now,
    o.state.model.firstByte windows now = d.model.firstByte windows now
  data : bytes = w.bytes
  length : 16 ≤ bytes.size
  message : ∃ msg, Wire.Message.encode .default msg = .ok bytes ∧
    Wire.Message.decode .default bytes = .ok msg ∧ Pump.CallHeaders msg (method req.payload) ∧
    msg.serial = w.serial ∧ msg.body = (method req.payload).body

private theorem decoded_check {u : Loop.Update σ μ ε} {windows : Windows.State σ μ .default}
    {now : Instant} (ok : Loop.portalInput u = .ok (.check windows now)) :
    u.source = none ∧ windows = u.windows ∧ now = u.now := by
  cases h : u.source with
  | none => rw [Loop.portalInput_none u h] at ok; cases ok; exact ⟨rfl,rfl,rfl⟩
  | some item =>
    rw [Loop.portalInput_some u h] at ok
    repeat' split at ok
    all_goals cases ok

theorem method_batch {u : Loop.Update σ μ ε} {input : Input σ μ ε .default}
    (decode : Loop.portalInput u = .ok input) (callback : prior.model.application input = .ok d)
    (protectedCall : d.model.callPending = true)
    (commit : Pump.Committed (Loop.portals σ μ ε address complete).config prior
      (Loop.portalRoute complete d) .empty o)
    (pending : o.state.write? = some (bytes,0)) :
    ∃ job req tag w, MethodBatch prior u d job req tag w o bytes := by
  obtain ⟨windows,now,rfl,job,window,req,tag,previous,found,prepared,singleton,retained,
    _,_,payload,first⟩ := prior.model.application_pending input d callback protectedCall
  obtain ⟨empty,rfl,rfl⟩ := decoded_check decode
  obtain ⟨wire,w,session,called,installed,issued,output,length,message⟩ :=
    commit.batch.call commit.configured (tag := tag) (call := method req.payload) singleton
  have adapter := Loop.portals_adapter σ μ ε address complete
  rw [adapter.model,adapter.issued] at issued
  obtain ⟨kept,_,data,recheck⟩ := d.model.issued_pending (σ := σ) tag w.serial
  have bytesEq := (Prod.mk.inj (Option.some.inj (pending.symm.trans output))).1
  subst bytes
  refine ⟨job,req,tag,w,empty,callback,previous,⟨window,found,prepared⟩,
    matched_method (Portal.Commands.prepare_ok _ _ _ _ _ prepared).2.2,singleton,
    ⟨wire,session,called⟩,installed,issued,?_,?_,?_,?_,?_,rfl,length,message⟩
  · rw [issued,kept,retained]
  · rw [issued,data,payload]
  · rw [issued,← State.pending_eq,data,State.pending_eq,protectedCall]
  · rw [issued,recheck,first]
  · rw [issued]; exact recheck

/-- Classification of an actual producing input, keeping the session
event distinct from callback-generated commands. A protocol-only feed
can leave a preexisting model flag unchanged. -/
inductive PortalOutput (address : Address) (complete : Completion → Option μ)
    (s : Endpoint (Model μ ε) σ μ ε) (i : Call σ μ ε)
    (o : Pump.Output (Model μ ε) (Loop.Update σ μ ε) (Notice μ) .default) (bytes : ByteArray) : Prop where
  | protocol {chunk wire reply : _}
      (selected : Pump.History.Feeding s i chunk) (session : s.SessionIs wire)
      (fed : wire.feed chunk = .ok reply)
      (event : reply.event = .ignored ∨ ∃ guid, reply.event = .authenticated guid)
      (data : bytes = reply.send) (same : o.state.model = s.model)
  | service {chunk wire reply base d : _}
      (selected : Pump.History.Feeding s i chunk) (session : s.SessionIs wire)
      (fed : wire.feed chunk = .ok reply) (prepared : Pump.Prepared s chunk reply base)
      (callback :
        (∃ name, reply.event = .registered name ∧ reply.send = .empty ∧
          s.model = (config σ μ ε .default address).initial ∧
          (config σ μ ε .default address).startup s.model name = .ok d) ∨
        (Pump.ServiceEvent reply.event ∧ s.model.receive reply.event = .ok d))
      (controls : Housekeeping address complete base d reply.send o bytes)
  | control {u input d : _} (app : i = .application u) (decode : Loop.portalInput u = .ok input)
      (callback : s.model.application input = .ok d)
      (controls : Housekeeping address complete s d .empty o bytes)
  | method {u d job req tag w : _} (app : i = .application u)
      (pending : d.model.callPending = true)
      (commit : Pump.Committed (Loop.portals σ μ ε address complete).config s
        (Loop.portalRoute complete d) .empty o)
      (protectedCall : MethodBatch s u d job req tag w o bytes)

private theorem route_result {decision : Result (Decision μ ε .default)}
    {proposal : Pump.Decision (Model μ ε) (Notice μ)}
    (ok : Loop.portalRoute complete <$> decision = .ok proposal) :
    ∃ d, decision = .ok d ∧ proposal = Loop.portalRoute complete d := by
  cases decision <;> simp [Functor.map,Except.map] at *
  exact ok.symm

theorem Generated.portal
    (producer : Generated (Loop.portals σ μ ε address complete).config prior i o bytes)
    (pending : o.state.write? = some (bytes,0)) :
    PortalOutput address complete prior i o bytes := by
  have adapter := Loop.portals_adapter σ μ ε address complete
  cases producer with
  | application app call _ commit _ _ _ _ _ =>
    obtain ⟨input,d,decode,callback,rfl⟩ := adapter.application_ok call
    cases flag : d.model.callPending with
    | false =>
      exact .control app decode callback
        (housekeeping ((prior.model.application_controls input d callback).mpr flag) flag commit pending)
    | true =>
      obtain ⟨job,req,tag,w,method⟩ := method_batch decode callback flag commit pending
      exact .method app flag commit method
  | @feed chunk wire reply base selected session fed prepared source =>
    rcases source with ⟨event,data,same,_⟩ | ⟨proposal,_,_,commit,_,_,_,callback⟩
    · exact .protocol selected session fed event data same
    rcases callback with ⟨name,event,noReply,initial,start⟩ | ⟨event,receive⟩
    · rw [adapter.initial] at initial
      have start := (adapter.startup _ name).symm.trans start
      rw [adapter.initial] at start
      obtain ⟨d,called,rfl⟩ := route_result start
      obtain ⟨_,_,off⟩ := startup_jobs address name d (σ := σ) called
      have clear : d.model.callPending = false := by rw [← State.pending_eq,off]; rfl
      have allowed := (startup_controls address _ name d (σ := σ) called).2
      exact .service selected session fed prepared
        (.inl ⟨name,event,noReply,initial,by rw [initial]; exact called⟩)
        (housekeeping allowed clear commit pending)
    · rw [adapter.receive] at receive
      obtain ⟨d,called,rfl⟩ := route_result receive
      exact .service selected session fed prepared (.inr ⟨event,called⟩)
        (housekeeping (prior.model.receive_controls _ _ called)
          (prior.model.receive_pending _ _ called) commit pending)

/-- Whenever the pending method passes a later first-byte recheck,
the live owner's ledger still prepares the very same request. -/
theorem MethodBatch.retry {u : Loop.Update σ μ ε} {job : Portal.Dispatch.Job μ ε}
    {req : Portal.Commands.Prepared} {tag : UInt32} {w : Session.Write .default}
    (batch : MethodBatch prior u d job req tag w o bytes) (same : current.model = o.state.model)
    {windows : Windows.State σ μ .default} {now : Instant}
    (ok : current.model.firstByte windows now = true) :
    ∃ window, live windows job.owner = some window ∧
      Portal.Commands.prepare .default (ledger windows now window) job.peer job.receipt = .ok req ∧
      current.model.active = ruleFor req.payload := by
  obtain ⟨j,window,r,found,alive,prepared,active⟩ := current.model.rechecked windows now ok
  rw [same,batch.retained] at found
  cases Option.some.inj found
  obtain ⟨_,_,original⟩ := batch.prepared
  cases prepare_unique original prepared
  exact ⟨window,alive,prepared,active⟩

variable {policy : Loop.Hooks (Model μ ε) σ μ ε}
  {uid : UInt32} {first : Endpoint (Model μ ε) σ μ ε}
  {past pre post : List (Call σ μ ε)} {offset : Nat}

/-- A portal write at its generating position. The model used on
every retry includes the original issued callbacks. -/
inductive PortalWrite (ρ : Type) (policy : Loop.Hooks (Model μ ε) σ μ ε)
    (address : Address) (complete : Completion → Option μ) (uid : UInt32)
    (first current created : Endpoint (Model μ ε) σ μ ε) (bytes : ByteArray) :
    List (Call σ μ ε) → Prop where
  | start {wire : _} (initial : created = first)
      (session : Session.start .default address uid = .ok (wire,bytes))
      (same : current.model = (Loop.portals σ μ ε address complete).config.initial) :
      PortalWrite ρ policy address complete uid first current created bytes []
  | installed {left old next x out r t i o : _} (host : Loop.State (Model μ ε) σ μ ε ρ)
      (before : Calls ρ policy first left old.pump) (link : host.service = some old)
      (hooks : old.hooks = policy) (work : host.Scheduled x out r t i)
      (live : (host.serviceStep i t).service = some next)
      (free : old.pump.write? = none) (ok : Pump.step old.pump i = .ok o)
      (state : o.state = next.pump) (stored : created = o.state) (same : current.model = o.state.model)
      (source : PortalOutput address complete old.pump i o bytes) :
      PortalWrite ρ policy address complete uid first current created bytes (left ++ [i])

theorem FrameAt.portal (frame : FrameAt ρ policy (Loop.portals σ μ ε address complete).config
    uid first past current bytes offset pre post created) :
    PortalWrite ρ policy address complete uid first current created bytes pre := by
  obtain ⟨_,formation,held⟩ := frame
  cases formation with
  | start launch session storage =>
    exact .start rfl session (held.preserves.1.trans (Pump.start_ok launch).2.1)
  | installed host before link hooks work live free ok state event source launch =>
    exact .installed host before link hooks work live free ok state state.symm
      (held.preserves.1.trans (congrArg (·.model) state.symm))
      (source.portal (by rw [state]; exact held.initial_write))

variable {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {beginning currentBus : Batch (Model μ ε) σ μ ε ρ}
  {settings : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}

/-- Classify the actual selected bytes, including partially written
batches and retries with no progress. Native acceptance is separate. -/
theorem Evidence.portal_write
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    {host : Loop.State (Model μ ε) σ μ ε ρ} {r : Posix.Ready} {t : Instant}
    (link : host.service = some bus)
    (work : host.work currentBus.display currentBus.out r t = .ok (.write bytes offset)) :
    bus.Writes currentBus.display currentBus.out r t bytes offset ∧
    ∃ pre post created, FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config
      uid firstBus.pump past bus.pump bytes offset pre post created ∧
      PortalWrite ρ firstBus.hooks address complete uid firstBus.pump bus.pump created bytes pre := by
  obtain ⟨writes,pre,post,created,frame⟩ := proof.write_frame link work
  exact ⟨writes,pre,post,created,frame,frame.portal⟩

end LeanGtk.Driver.XHost.Source

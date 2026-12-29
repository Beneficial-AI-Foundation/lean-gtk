import LeanGtk.Backend.Portal.PumpHistory
import LeanGtk.Backend.X11.SourceHistory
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

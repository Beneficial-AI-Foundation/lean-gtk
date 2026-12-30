import LeanGtk.Proofs.Security.FieldClipboard
import LeanGtk.Proofs.Security.FieldPaste
import LeanGtk.Proofs.Stability.X11Setup
import LeanGtk.App.EmbedHistory
import LeanGtk.Spec.Security.ClipboardPermissions

/-! # Serialized field replies (Plan.md §4.11 C-1, C-5, review/PLAN.md §2b) -/

namespace LeanGtk.Proofs
open Windows Windows.Restricted

variable {σ μ ε ρ : Type} {lim : Limits} {profile : Option Profile}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ}
  {m t : Machine σ μ ε ρ lim}

private theorem proceeding (profile : Option Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    (History.proceed profile p m mode).1.serializeClipboard = m.serializeClipboard := by
  cases profile with
  | none => exact (History.resume_serialization p m mode).1
  | some policy => exact (History.resume_serialization p m mode).2 policy

private theorem outside {change : History.Change μ lim} (done : History.Between m change t) :
    t.serializeClipboard = m.serializeClipboard := by
  cases done with
  | clipboard h => exact History.clipboard_serialization h
  | paste h => exact History.paste_serialization h
  | @drop o d _ h =>
    cases has : m.fileTargets o with
    | none => simp [Machine.fileDrop,has] at h
    | some targets =>
      cases sent : targets.deliver d <;> simp [Machine.fileDrop,has,sent] at h
      subst t
      rfl
  | drive | interrupt | discard => rfl

private theorem channel {entries} {serialized : Bool}
    (run : History.Run profile p cfg mode serialized m entries) :
    m.serializeClipboard = serialized := by
  induction run with
  | start ok =>
    rw [History.launch_seed] at ok
    cases seed : History.seed p cfg serialized with
    | error => rw [seed] at ok; contradiction
    | ok u =>
      rw [seed] at ok
      have kept := proceeding profile p u mode
      simp only [Except.map] at ok
      rw [Except.ok.inj ok] at kept
      exact kept.trans (History.seed_commands seed).2.1
  | step prior ok ih =>
    obtain ⟨_,u,_,_,accepted,continued,_⟩ := History.advance_accepted ok
    have keep := proceeding profile p u mode
    rw [continued] at keep
    exact keep.trans ((accept_admitted accepted).serialization.trans ih)
  | @resume before _ _ _ prior ok ih =>
    have keep := proceeding profile p before mode
    rw [ok] at keep
    exact keep.trans ih
  | host prior ok ih => exact (outside ok).trans ih
  | rejected _ _ ih => exact ih

private theorem advance_error (profile : Option Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) (o : WindowRoster.Owner)
    (ticket : Nat) (text : String) (fixed : m.serializeClipboard = true) :
    ∃ error, History.advance profile p m (.pasted o ticket text) mode = .error error := by
  cases ok : History.advance profile p m (.pasted o ticket text) mode with
  | error why => exact ⟨why,rfl⟩
  | ok pair =>
    obtain ⟨next,out⟩ := pair
    obtain ⟨_,_,_,_,accepted,_⟩ := History.advance_accepted ok
    obtain ⟨_,rejected⟩ := History.serialized_reject m o ticket text fixed
    rw [rejected] at accepted
    contradiction

/-- No accepted window transition changes the channel selected at launch. -/
theorem serialized_paste_input : Spec.serialized_paste_input := by
  intro σ μ ε ρ lim profile p cfg mode m entries run
  have fixed := channel run
  refine ⟨fixed,fun o ticket text => ⟨History.serialized_reject m o ticket text fixed,
    advance_error profile p m mode o ticket text fixed,?_⟩⟩
  intro policy s same
  subst m
  obtain ⟨err,reject⟩ := History.serialized_reject s.machine o ticket text fixed
  simp only [Restricted.step,reject,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals exact ⟨_,rfl⟩

/-- Nonserialized live answers retain the ordinary admission path. -/
theorem direct_paste_admission : Spec.direct_paste_admission := by
  intro σ μ ε ρ lim
  exact History.direct_accept

/-- Exact release, suppression of callbacks and cleanup on the authorized path. -/
theorem serialized_paste_slot : Spec.serialized_paste_slot := by
  intro σ μ ε ρ lim cfg s owner r ticket msg text fixed idle slot field free
  obtain ⟨cmd,request⟩ := r
  change request = _ at field
  subst request
  have cancel : s.machine.completePaste owner none = .ok free := by
    simp [Machine.completePaste,Machine.completeClipboard,slot,Commands.Request.ticket?,idle,
      bind,Except.bind,pure,Except.pure,free]
  have mapped (answer : Option String) :
      (s.completePaste owner answer).map Session.machine = s.machine.completePaste owner
        (if Capability.fieldPaste ∈ cfg.policy.grants then answer else none) := by
    simp only [Session.completePaste,bind,Except.bind,pure,Except.pure]
    cases s.machine.completePaste owner (if Capability.fieldPaste ∈ cfg.policy.grants then answer else none) <;> rfl
  refine ⟨?_,?_,fun p mode late => advance_error (some cfg) p free mode owner ticket late fixed,
    fun o answer => ?_,?_⟩
  · simp [Session.completeClipboard,Machine.completeClipboard,slot,idle,bind,Except.bind,
      pure,Except.pure,free,Except.map]
  · simp [mapped,cancel]
  · exact ⟨.invalidArgument "unexpected paste completion",rfl⟩
  · rw [mapped]
    by_cases grant : Capability.fieldPaste ∈ cfg.policy.grants
    · simp only [grant,↓reduceIte,true_and]
      exact History.field_slot _ _ _ _ text idle slot rfl
    · simp [grant,cancel]

/-! ## Scoped transfers -/

theorem scoped_reply : Spec.scoped_reply := by
  intro σ μ ε ρ lim policy p rc config mode s next reads writes now id terminal reply run done
  have traces := run.traces
  refine ⟨?_,fun busy => ?_,fun idle stale => ?_,fun idle c held same => ?_,?_,?_⟩
  · have := run.complete now id terminal
    rwa [done] at this
  · rw [Scoped.Session.complete_busy busy] at done
    cases done
    exact ⟨rfl,rfl⟩
  · rw [Scoped.Session.complete_stale idle stale] at done
    cases done
    exact ⟨rfl,rfl⟩
  · subst id
    obtain ⟨slot,free,waiting,todo,_,reserved⟩ := Scoped.Session.complete_clears idle held done
    refine ⟨slot,free,waiting,reserved,todo,fun gone => ?_⟩
    rw [Scoped.Session.complete_revoked idle held gone] at done
    cases done
    exact ⟨rfl,rfl⟩
  · rintro rfl
    obtain ⟨c,payload,a,b,d,e,f,g,answer⟩ := traces.delivered done
    refine ⟨c,payload,a,b,d,e,f,g,answer.imp (fun x => x) fun ⟨r,known,rest⟩ => ⟨r,?_,rest⟩⟩
    exact (run.registered r).mp known
  · rintro rfl
    exact traces.acknowledged done

theorem scoped_reply_ready : Spec.scoped_reply_ready := by
  intro σ μ ε ρ lim policy s now c index live sent
  exact Scoped.Session.complete_ready live.holds sent live

theorem scoped_transport : Spec.scoped_transport := by
  intro σ μ ε ρ lim k b live
  obtain ⟨⟨log,tied⟩,slot⟩ := live.tied
  refine ⟨log,tied,fun waiting rt runtime => ?_⟩
  obtain ⟨c,same,entry,sub⟩ := tied.current waiting runtime
  refine ⟨c,entry,same,sub,fun wire x session occupied => ?_⟩
  obtain ⟨d,mem,owner,tag,_,op⟩ := X11.Multi.ScopedSlot.wired tied slot waiting session occupied
  have eq : d = c := congrArg Prod.snd ((tied.exact mem entry).1 tag)
  subst eq
  exact ⟨owner,tag,op⟩

theorem scoped_crossing : Spec.scoped_crossing := by
  intro σ μ ε ρ lim k b r log _ tied ok
  obtain ⟨log',next,moved⟩ := X11.Multi.ScopedSlot.iterated tied ok
  refine ⟨log',next,?_,moved⟩
  rcases moved with ⟨_,rfl,_⟩ | moved
  · exact List.prefix_rfl
  · cases moved <;> first | exact List.prefix_append .. | exact List.prefix_rfl

theorem scoped_transport_ready : Spec.scoped_transport_ready := by
  intro σ μ ε ρ lim k s log wire rt held bound c tied fresh session runtime opened prepared allowed first
  exact ⟨(Windows.Restricted.Scoped.Session.handoff_ready allowed first).1,fun free accepts =>
    X11.Multi.ScopedSlot.sends tied session runtime fresh opened prepared allowed first free accepts⟩

-- Only a text result is received text, and only a confirmed claim is a written one.
private theorem terminal_kind (x : Result (X11.SelectionWire.Value lim)) :
    (∀ bytes, X11.Multi.terminal x = .received bytes → ∃ got : Clipboard.Payload lim,
      x = .ok (.text got) ∧ bytes = got.bytes) ∧
    (X11.Multi.terminal x = .written → x = .ok .owned) := by
  unfold X11.Multi.terminal
  split
  · exact ⟨fun _ eq => ⟨_,rfl,by cases eq; rfl⟩,fun eq => nomatch eq⟩
  · exact ⟨(fun _ eq => nomatch eq),fun _ => rfl⟩
  all_goals exact ⟨(fun _ eq => nomatch eq),fun eq => nomatch eq⟩

theorem scoped_enforced : Spec.scoped_enforced := by
  intro σ μ ε ρ lim k b r live ok s t now
  obtain ⟨⟨log,tied⟩,_⟩ := live.tied
  obtain ⟨log',after,moved⟩ := X11.Multi.ScopedSlot.iterated tied ok
  refine ⟨log,tied,fun idle waiting => ?_,fun idle wire session full => ?_,fun waiting kind => ?_⟩
  · rcases moved with ⟨_,_,still⟩ | moved
    · rw [show b.1.awaiting = true from still waiting] at idle; contradiction
    cases moved with
    | @handed wire rt receipt c held bound fresh session runtime slot fits opened prepared allowed free sent =>
      rcases sent with ⟨_,tag,id,m,w,now_,wired,sub,call⟩ | ⟨no,_⟩
      · obtain ⟨⟨cap,found,grant⟩,begun⟩ := X11.Multi.submit_checked tied.bindings.profile call
        exact ⟨wire,w,m,c,receipt,cap,held,bound,session,free,by simp [s,runtime,slot],fits,
          by simp [s,runtime,opened],prepared,allowed,found,grant,begun,wired,now_,sub,tag,id,after⟩
      · rw [show r.value.1.awaiting = true from waiting] at no; contradiction
    | stalled _ _ _ _ _ _ _ kept => rw [show r.value.1.awaiting = true from waiting] at kept; exact nomatch kept.1
    | refused _ _ _ ended => rw [show r.value.1.awaiting = true from waiting] at ended; exact nomatch ended.1
    | answered _ _ _ _ _ _ _ _ _ _ _ _ ended =>
      rw [show r.value.1.awaiting = true from waiting] at ended; exact nomatch ended.1
  · rcases moved with ⟨not,rfl,still⟩ | moved
    · refine ⟨?_,after,fun kind => absurd kind not⟩
      cases there : t.awaiting with
      | false => rfl
      | true => rw [show b.1.awaiting = true from still there] at idle; contradiction
    cases moved with
    | handed _ same _ _ _ _ _ _ free =>
      cases Option.some.inj (session.symm.trans same)
      rw [full] at free; contradiction
    | @stalled wire rt c held bound fresh same runtime opened prepared allowed _ kept waits =>
      obtain ⟨again,found,current⟩ := waits
      refine ⟨kept.1,after,fun _ => .inr ⟨kept.2.1,kept.2.2.1,?_,c,bound,again,allowed,
        kept.2.2.2.1,found,current⟩⟩
      simp only [t,s,kept.2.2.2.1,runtime,Option.bind_some]
      exact kept.2.2.2.2
    | refused _ _ _ ended => exact ⟨ended.1,after,fun _ => .inl ended.2⟩
    | answered waiting => rw [show b.1.awaiting = false from idle] at waiting; contradiction
  · rcases moved with ⟨not,_⟩ | moved
    · exact absurd kind not
    cases moved with
    | handed fresh => rw [show b.1.awaiting = true from waiting] at fresh; contradiction
    | stalled fresh => rw [show b.1.awaiting = true from waiting] at fresh; contradiction
    | refused fresh => rw [show b.1.awaiting = true from waiting] at fresh; contradiction
    | @answered wire rt answer w c reply held next _ session runtime took tag owner entry opened
        inSlot ended known onward done =>
      obtain ⟨c',same,entry',_⟩ := tied.current waiting runtime
      have eq : c' = c := congrArg Prod.snd ((tied.exact entry' entry).1 tag.symm)
      subst eq
      obtain ⟨rc,held',found,run⟩ := (tied.tracks rt runtime).run
      cases Option.some.inj (opened.symm.trans found)
      obtain ⟨_,busy,_,mine,delivered,written⟩ := scoped_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run ended
      have quiet : held.machine.busy = false := by
        cases there : held.machine.busy with
        | false => rfl
        | true => rcases known with h | h | h <;> rw [(busy there).1] at h <;> contradiction
      obtain ⟨_,_,_,_,empty,lapsed⟩ := mine quiet c' inSlot.1 rfl
      refine ⟨wire,w,answer,c',reply,held,next,session,took,tag,owner,entry,?_,same,
        by simp [s,runtime,opened],ended,onward,done.1,done.2,after,lapsed,?_,?_,?_,known⟩
      · intro x mem other
        exact ⟨fun eq => other ((tied.exact mem entry).1 eq),fun eq => other ((tied.exact mem entry).2 eq)⟩
      · intro no
        exact empty.resolve_left (by rw [no]; exact fun h => nomatch h)
      · intro yes
        obtain ⟨d,_,_,_,now_,_,allowed,_,kind,_,todo⟩ := written yes
        cases Option.some.inj (inSlot.1.symm.trans now_)
        exact ⟨todo,allowed,(terminal_kind _).2 kind⟩
      · intro yes
        obtain ⟨d,payload,_,now_,_,allowed,_,kind,target⟩ := delivered yes
        cases Option.some.inj (inSlot.1.symm.trans now_)
        obtain ⟨got,result,bytes⟩ := (terminal_kind _).1 _ kind
        exact ⟨allowed,got,payload,result,bytes,target⟩

theorem scoped_launch : Spec.scoped_launch := by
  intro σ μ ε ρ lim k cfg name data now
  refine ⟨rfl,fun s out ok => ⟨X11.Multi.startScoped_reports ok,?_⟩⟩
  intro shared paced latched reports t run
  obtain ⟨start,_,_,_,none⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨fixed,slot,all⟩ := X11.Multi.ScopedSlot.turns_allowed start.bindings
    (fun m eq => by rw [none] at eq; contradiction) run
  refine ⟨congrArg (fun b => b.2.1) fixed,slot,all,fun i b at_ => ?_⟩
  have live : X11.Multi.ScopedSlot.Live k b :=
    ⟨cfg,name,data,now,s,t,out,shared,paced,latched,reports,i,ok,run,at_⟩
  refine ⟨live.allowed.2,live.class_,fun without => ⟨?_,?_⟩⟩
  · cases waiting : b.1.awaiting with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,cap,_,_,_,grant,clip⟩ := live.class_ waiting
      exact absurd grant (without cap clip)
  · intro wire rt o r w sent
    obtain ⟨⟨cap,found,grant⟩,begun⟩ :=
      X11.Multi.submit_checked (congrArg (fun b => b.2.1) live.allowed.1) sent
    have clip := X11.Multi.beginSelection_class begun
    rw [found] at clip
    obtain ⟨_,same,clip⟩ := clip
    cases same
    exact without cap clip grant

theorem scoped_commands : Spec.scoped_commands := by
  intro σ μ ε ρ lim policy p s mode
  exact Scoped.resume_order p s mode

theorem scoped_hello_startup : Spec.scoped_hello_startup := by
  intro fonts paced latched cfg
  refine ⟨rfl,?_⟩
  let init := (X11.Multi.startProfile Hello.profile (.scoped (.standard Hello.profile)) Hello.program
    cfg {} {} .ordinary 0).toOption.get (by rfl)
  let s := ((init.1.share false).pace paced).latch latched
  let b : X11.Multi.Batch Bool (Update Bool) Empty Unit .default := (s,ByteArray.empty,#[],#[],[],#[])
  have ok : X11.Multi.step s .pump = X11.Multi.completeBatch b := by
    change (forIn [:64] b (fun _ => X11.Multi.iteration) >>= X11.Multi.completeBatch) = _
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    change (forIn (0 :: List.range' 1 63) b (fun _ => X11.Multi.iteration) >>= X11.Multi.completeBatch) = _
    rw [List.forIn_cons]
    rfl
  let turn := (X11.Multi.completeBatch b).toOption.get (by rfl)
  refine ⟨init.1,init.2,turn.1,turn.2,rfl,?_,rfl,ok.trans rfl,?_,?_,?_⟩
  · exact (x11_setup_request .default {} {} init.2.display rfl).2.2.1
  · cases paced <;> rfl
  · cases paced <;> rfl
  · cases paced <;> change 0 < Limits.default.displayReply <;> decide

open Driver.XHost in
theorem scoped_history : Spec.scoped_history := by
  intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop earlier current ok first rest
  obtain ⟨start,quiet,wire,_,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨before,old,_⟩ := first.tied start
  obtain ⟨log,tied,more⟩ := rest.tied old
  have slot := ((first.trans rest).scoped_tracked start quiet wire).slot
  refine ⟨before,log,old,tied,more,fun x hx y hy => tied.exact hx hy,
    fun rt runtime => (tied.tracks rt runtime).run,fun waiting => ?_,fun idle => ?_⟩
  · obtain ⟨rt,runtime⟩ : ∃ rt, current.display.runtime = some rt := by
      cases found : current.display.runtime with
      | some rt => exact ⟨rt,rfl⟩
      | none => rw [(tied.before found).2.1] at waiting; contradiction
    obtain ⟨c,same,entry,sub⟩ := tied.current waiting runtime
    refine ⟨rt,c,runtime,entry,same,sub,fun wire x session occupied => ?_⟩
    obtain ⟨d,mem,owner,tag,_,op⟩ := X11.Multi.ScopedSlot.wired tied slot waiting session occupied
    have eq : d = c := congrArg Prod.snd ((tied.exact mem entry).1 tag)
    subst eq
    exact ⟨owner,tag,op⟩
  · cases found : current.display.runtime with
    | none =>
      refine ⟨(tied.before found).2.2,fun x mem => ?_⟩
      rw [(tied.before found).1] at mem
      contradiction
    | some rt =>
      have track := tied.tracks rt found
      exact ⟨track.idle idle,fun x mem => (track.bound x mem).2 idle⟩

open Driver.XHost in
theorem scoped_first_byte : Spec.scoped_first_byte := by
  intro β σ μ ε ρ k cfg name data now s out shared paced latched loop stop current ok initial path
  obtain ⟨start,quiet,wire,_,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨log,tied,_⟩ := path.tied start
  have all := path.scoped_tracked start quiet wire
  refine ⟨log,tied,fun f mark => ?_,fun serial replaced => ?_⟩
  · have claimed := all.claim f mark
    refine ⟨claimed.inside,claimed.request,?_,?_,?_⟩
    · intro n inside wrote
      exact (wrote.guarded mark inside).imp_left And.symm
    · intro first r
      obtain ⟨t,seen,permitted⟩ := Batch.report_start first r
      exact ⟨t,seen,Batch.granted tied permitted⟩
    · intro began
      obtain ⟨first,same,t,n,some,permitted,le⟩ := all.started f mark began
      exact ⟨first,same,t,n,some,le,Batch.granted (by rw [same.display]; exact tied) permitted⟩
  · obtain ⟨first,f,t,reached,mark,rfl,cursor,claimed,denied,display,sent⟩ := all.withdrawn serial replaced
    obtain ⟨size,front,_,clear,_⟩ :=
      X11.Multi.ClaimSlot.withdrawn_batch first.out f (Nat.le_of_lt claimed.inside)
    refine ⟨first,f,t,reached,mark,rfl,cursor,denied,display,sent,?_,?_,?_⟩
    · rw [sent]; exact clear
    · rw [sent]; exact size
    · rw [sent]; exact front

/-- By definition of the two entry points. -/
theorem embed_restricted_refused : Spec.embed_restricted_refused := by
  intro σ μ ε ρ lim
  refine ⟨fun _ _ _ _ _ => ⟨_,rfl⟩,fun s m idle => ?_⟩
  have selected : s.select (.clipboardReply m) = .ok (.retry [{message := m}]) := by
    cases pending : s.pending with
    | none => simp [Embed.Session.select,pending]
    | some => simp [Embed.Session.more,pending] at idle
  refine ⟨selected,?_⟩
  exact Prod.exists.symm.trans (Embed.step_selected selected)

/-! ## The three targets -/

theorem read_has_grant : Spec.read_has_grant := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim k cfg name data now first out shared paced latched reports s i b r x ok run at_ call
      fresh began observed ask
    obtain ⟨⟨log,tied⟩,entries,kept,events⟩ := X11.Multi.ScopedTrail.reached ok run at_
    obtain ⟨c,deadline,turn,read⟩ := X11.Multi.ScopedTrail.read tied kept call fresh began observed ask
    obtain ⟨_,_,_,_,_,_,_,_,_,asked,_⟩ := id read
    exact ⟨log,entries,c,deadline,turn,tied,events,read,fun _ other => other.unique asked⟩
  · intro σ μ ε ρ lim p mode cfg name data now profile ime first out requested available paced latched
      seen edges s i b r owner receipt opened initial execution pre call fresh began observed ask
    obtain ⟨before,done,path⟩ := X11.Multi.Iteration.multi_execution_history
      (opened.host requested available paced latched) execution
    obtain ⟨_,_,_,_,_,acc,_⟩ := path.admitted pre
    exact ⟨before,done,_,path,List.prefix_append ..,
      X11.Multi.SlotTransfer.read acc.callbacks acc.history call fresh began observed ask⟩

theorem read_at_most_once : Spec.read_at_most_once := by
  intro σ μ ε ρ lim k cfg name data now first out shared paced latched seen before more s a i n b ok run got
    steps edges
  obtain ⟨start,_,_,idle,_⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨once,sub,log,tied,known⟩ := X11.Multi.ScopedCount.counts start idle run got steps
  refine ⟨once,sub,fun r call wait still => ⟨by simp [X11.Multi.ScopedCount.handed,wait],
    X11.Multi.ScopedCount.goes_on tied call wait still⟩,log,tied,known,?_⟩
  intro x mem held next at_ terminal reply opened other done
  obtain ⟨rt,runtime,opened⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨rc,held',found,reached⟩ := (tied.tracks rt runtime).run
  cases Option.some.inj (opened.symm.trans found)
  obtain ⟨_,busy,stale,_,delivered,written⟩ := scoped_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reached done
  -- The answered grant is an entry of the log with the ID of `x`, so it is that of `x`.
  have same {c : Clipboard.Permissions.Candidate} (held_ : held.current = some c) (logged : c ∈ log.map (·.2))
      (eq : Scoped.identity x.2 = Scoped.identity c) : False := by
    obtain ⟨y,entry,eq'⟩ := List.mem_map.mp logged
    rw [← eq'] at eq
    exact other (by rw [held_,(tied.exact mem entry).2 eq,eq'])
  refine ⟨fun yes => ?_,fun yes => ?_,fun absent => ?_⟩
  · obtain ⟨c,_,id,now_,listed,_⟩ := delivered yes
    obtain ⟨logged,kind⟩ := List.mem_filter.mp listed
    refine same now_ logged (id.trans ?_)
    unfold X11.Multi.ScopedSlot.reading Scoped.identity at kind
    unfold Scoped.identity
    split <;> simp_all
  · obtain ⟨c,_,_,id,now_,listed,_⟩ := written yes
    obtain ⟨logged,kind⟩ := List.mem_filter.mp listed
    refine same now_ logged (id.trans ?_)
    unfold X11.Multi.ScopedSlot.reading Scoped.identity at kind
    unfold Scoped.identity
    split <;> simp_all
  · cases going : held.machine.busy with
    | true => exact (busy going).2
    | false => exact (stale going absent).2

theorem granted_read_delivered : Spec.granted_read_delivered := by
  intro σ μ ε ρ lim k b r wire answer w text held c serial live kind waiting _ session took result opened
    allowed read
  obtain ⟨⟨log,tied⟩,_⟩ := live.tied
  obtain ⟨rt,runtime,found⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨d,same,_,held',opened',⟨current,_⟩,sent⟩ := tied.current waiting runtime
  cases Option.some.inj (found.symm.trans opened')
  cases Option.some.inj (allowed.2.1.symm.trans current)
  have done := Scoped.Session.read_ready (index := 0) allowed.holds sent allowed read text
  rw [read] at done same
  simp only [X11.Multi.ScopedCount.delivered,same,opened,session,Option.bind_some,took,result,kind,waiting,
    X11.Multi.terminal,done,and_self,↓reduceIte]

theorem read_denied_silent : Spec.read_denied_silent := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim profile p m mode none no
    rw [Option.eq_none_iff_forall_ne_some]
    intro ⟨c,deadline⟩ got
    rcases (Scoped.resumeMachine_reads profile p m mode).2.2 c deadline got with old |
      ⟨_,_,raw,w,reads,recipient,settings,turn,_,_,asks⟩
    · rw [none] at old; contradiction
    · exact no raw w c reads recipient settings turn asks
  · intro σ μ ε ρ lim k cfg name data now first out shared paced latched seen before more s a i n last b r
      earlier later ok run got steps split time
    obtain ⟨start,_,_,_,empty⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
    refine ⟨fun over serial gave => ?_,fun held c serial kind found holds read no => ?_⟩
    · obtain ⟨log,tied,call⟩ := X11.Multi.ScopedCount.step_tied start run got steps split
      obtain ⟨rt,c,deadline,runtime,pending,_,time_⟩ := X11.Multi.ScopedCount.handed_pending tied call gave
      exact absurd (over c deadline (by rw [runtime]; exact pending)) (Nat.not_lt.mpr time_)
    · have all := X11.Multi.ScopedCount.denied start empty
        (X11.Multi.ScopedSlot.started_deaf ok shared paced latched) run got steps split kind found holds read no
      rwa [read] at all

theorem write_payload_exact : Spec.write_payload_exact := by
  intro σ μ ε ρ lim k b r live ok
  obtain ⟨⟨log,tied⟩,slot⟩ := live.tied
  refine ⟨fun rt c token bytes idle waiting runtime sub op => ?_,
    fun rt wire x payload waiting runtime session occupied claim => ?_⟩
  · obtain ⟨log',after,moved⟩ := X11.Multi.ScopedSlot.iterated tied ok
    rcases moved with ⟨_,_,still⟩ | moved
    · rw [still waiting] at idle; contradiction
    cases moved with
    | stalled _ _ _ _ _ _ _ kept => rw [waiting] at kept; exact nomatch kept.1
    | refused _ _ _ ended => rw [waiting] at ended; exact nomatch ended.1
    | answered _ _ _ _ _ _ _ _ _ _ _ _ ended => rw [waiting] at ended; exact nomatch ended.1
    | @handed wire _ receipt d _ _ _ session _ _ given _ _ _ _ sent =>
      rcases sent with ⟨_,_,_,m,w,now_,wired,sub',call⟩ | ⟨no,_⟩
      · cases Option.some.inj (runtime.symm.trans now_)
        -- Only one grant can be the submitted one of this machine.
        have same : c = d := by
          obtain ⟨h,opened,⟨current,_⟩,_⟩ := id sub
          obtain ⟨h',opened',⟨current',_⟩,_⟩ := id sub'
          cases Option.some.inj (opened.symm.trans opened')
          exact Option.some.inj (current.symm.trans current')
        subst same
        obtain ⟨h,opened,⟨_,r',full,fits⟩,_⟩ := id sub
        rw [(Scoped.pack_unpack opened).1] at full
        obtain ⟨text,rfl,eq⟩ := Scoped.matches_write op fits
        obtain ⟨other,rfl,eq'⟩ := Scoped.matches_write op given
        have one : other = text := by
          rw [← Utf8.decode_encode other,← Utf8.decode_encode text,← eq,← eq']
        subst one
        obtain ⟨_,_,command,⟨_,_,operation⟩,submitted⟩ := X11.Multi.SlotTransfer.submit_iff.mp call
        cases operation with
        | @write _ _ payload check =>
          have exact_ := (Clipboard.write_ok _ _ _ _ check).2
          exact ⟨wire,w,other,payload,session,full,exact_,by rw [← payload.exact,exact_,eq],eq,submitted,wired⟩
      · rw [waiting] at no; exact nomatch no
  · obtain ⟨c,same,entry,sub⟩ := tied.current waiting runtime
    obtain ⟨d,mem,_,tag,_,op⟩ := X11.Multi.ScopedSlot.wired tied slot waiting session occupied
    have eq : d = c := congrArg Prod.snd ((tied.exact mem entry).1 tag)
    subst eq
    obtain ⟨token,op⟩ := op payload claim
    exact ⟨d,token,sub,same,op⟩

theorem scoped_field_private : Spec.scoped_field_private := by
  intro σ μ ε ρ lim p rt raw s next ctx c q made op
  obtain ⟨asked,f,live,settled,owner⟩ := Clipboard.Permissions.State.receiveNative_field made op
  refine ⟨asked,?_⟩
  obtain ⟨k,g,eq,chord,_⟩ := field_paste_private.2.1 σ μ ε ρ lim p rt (.native raw) (by
    exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨_,asked,rfl⟩))
  cases eq
  exact ⟨k,f,rfl,chord,live,settled,owner⟩

theorem scoped_field_once : Spec.scoped_field_once := by
  intro σ μ ε ρ lim profile p rc config start s next reads writes now c q payload reached live op done
  obtain ⟨w,f,found,opened,field,settled,kept⟩ := live.field op
  obtain ⟨state,window⟩ := kept next _ done
  have todo : next.machine.todo = [(c.target.window,.pasted q.ticket payload.text)] := by
    obtain ⟨_,_,_,_,delivered,_⟩ := scoped_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reached done
    obtain ⟨d,got,_,current,_,_,_,bytes,answer⟩ := delivered rfl
    cases Option.some.inj (live.2.1.symm.trans current)
    have same : payload = got := by
      obtain ⟨_,_,_⟩ := payload
      obtain ⟨_,_,_⟩ := got
      cases bytes
      rfl
    subst same
    rcases answer with ⟨q',op',queued⟩ | ⟨_,_,_,op',_⟩
    · cases op.symm.trans op'; exact queued
    · cases op.symm.trans op'
  have size : payload.text.utf8ByteSize ≤ lim.clipboard := by
    have := payload.bounded
    rw [← payload.exact] at this
    exact this
  refine ⟨todo,size,w,f,by rw [state]; exact found,?_⟩
  dsimp only
  rw [window]
  refine ⟨opened,field,settled,fun mode => ?_,?_,rfl⟩
  · unfold Scoped.stageInput
    rw [todo]
  · simp [cutInput,deniedCut?]

theorem scoped_copy_secret : Spec.scoped_copy_secret := by
  intro σ μ ε ρ lim p rt raw s ctx profile t at_ secret
  have none : ∀ x ∈ (Runtime.receiveInput p rt (.native raw)).clips, ∃ ticket, x = .read ticket :=
    (field_copy_secret μ _ lim (Host.routing rt.cfg.host rt.subscriptions) rt.dispatchHost.route
      rt.dispatchHost.clock.now).1 t raw at_ secret
  exact ⟨none,by rw [(cutInput_spec profile p rt (.native raw)).2.2]; exact none⟩

/-! ### The paste key on Wayland, Windows and macOS -/

theorem native_paste_key : Spec.native_paste_key := by
  intro σ μ ε ρ lim mode p cfg s saved entries run
  refine ⟨fun pre post e r mem ticket split is => run.pressed split (Runtime.Native.Entry.paste_mem mem is),?_⟩
  intro a b c x y first second i j split gives _ early later
  refine ⟨?_,run.apart split gives later⟩
  obtain ⟨pre,_,post,_,_,eq,rfl,_⟩ := early
  have := congrArg List.length eq
  simp at this
  omega

theorem native_paste_answers : Spec.native_paste_answers :=
  fun _ _ _ _ _ _ _ _ _ _ actual fed chord live free ready => actual.answers fed chord live free ready

theorem wayland_paste_key : Spec.wayland_paste_key := by
  constructor
  · intro σ μ ε ρ lim p cfg mode startTime calls s out run ticket waits
    obtain ⟨ahead,tail,split⟩ := List.append_of_mem waits
    exact (run.reader_position (reader := .field ticket) split).paste_key
  · intro σ μ ε ρ τ δ lim p cfg mode s d sample e pipe cap resume run plan
    obtain ⟨calls,reader,_,follow,_,_,active,_,_,tracked⟩ := run.read_owner plan
    refine ⟨calls,reader,follow,active,?_⟩
    cases reader with
    | paste k => exact .inl ⟨k,rfl⟩
    | field ticket => exact .inr ⟨ticket,rfl,tracked.paste_key⟩

theorem win_paste_key : Spec.win_paste_key := by
  intro σ μ ε ρ τ ω lim p settings mode driver initial w past s sample most resume run plan
  obtain ⟨b,r,tail,turn,queue,kind⟩ := Win.Loop.State.plan_paste plan
  refine ⟨b,r,tail,turn,queue,kind.imp_right fun ⟨ticket,is,text⟩ => 
    ⟨ticket,is,run.paste_key turn is,fun bytes value ok => ⟨_,text bytes value ok,rfl⟩⟩⟩

theorem mac_paste_key : Spec.mac_paste_key := by
  intro σ μ ε ρ τ ω lim p settings mode services driver initial w past s sample packet cap resume run plan kind
  obtain ⟨_,_,b,r,tail,_,_,turn,_,_,_,_,submitted,_⟩ := Mac.Loop.Dispatch.plan_submit plan
  refine ⟨b,r,tail,turn,turn.head.2.1,?_⟩
  rcases Mac.Loop.Dispatch.packet_cases submitted with ⟨reads,_⟩ | ⟨_,_,_,payload,_⟩
  · exact reads.imp_right fun ⟨ticket,is⟩ => ⟨ticket,is,run.current.paste_key turn is⟩
  · cases payload with
    | write _ op => rw [kind] at op; cases op
    | panel _ op => rw [kind] at op; cases op

end LeanGtk.Proofs

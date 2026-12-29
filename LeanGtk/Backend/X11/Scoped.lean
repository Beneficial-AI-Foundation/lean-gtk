import LeanGtk.Backend.X11.ClaimHistory

/-! # Scoped clipboard transfers on a connection (Plan.md §4.11 C-1, C-5; review/PLAN.md §2)

A scoped launch gives every transfer its own grant. This file follows the grants from the connection
setup through every returning turn of the host, however often the clipboard slot is used again. The
log of a run has the wire tag and the grant of each transfer that was handed to the wire.

The class-only launch of `startRestricted` has the histories of `Windows.History`. A scoped launch
has other callbacks, so that its history is the one here. -/

namespace LeanGtk.X11.Multi

/-- A scoped launch reports nothing before the display answers. -/
theorem startScoped_reports {σ μ ε ρ : Type} {lim : Limits} {profile : Windows.Restricted.Profile}
    {config : Windows.Restricted.Scoped.Config μ} {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant} {s : State σ μ ε ρ lim}
    {out : Output μ ε} (ok : startScoped profile config p cfg name data mode now = .ok (s,out)) :
    out.outputs = #[] := by
  simp only [startScoped,start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  rename_i got
  repeat' split at got
  all_goals first | contradiction | skip
  cases got
  cases ok
  rfl

/-- The wire takes only the three clipboard classes. -/
theorem beginSelection_class {σ μ ε ρ : Type} {lim : Limits} {wire w : MultiSession.State lim}
    {rt : Windows.Machine σ μ ε ρ lim} {o : WindowRoster.Owner} {r : Commands.Receipt μ ε} {tag : Nat}
    {now : Instant} (ok : beginSelection wire rt o r tag now = .ok w) :
    ∃ cap, Capability.receipt r = some cap ∧
      cap ∈ [Capability.clipboardRead,.clipboardWrite,.fieldPaste] := by
  change ∃ cap, Capability.request r.request = some cap ∧ _
  have other (none : ∀ ledger, Clipboard.request lim ledger r.request = .ok none) : False := by
    simp only [beginSelection,bind,Except.bind,none] at ok
    split at ok <;> contradiction
  cases eq : r.request with
  | clipboardRead _ => exact ⟨_,rfl,by simp⟩
  | fieldPaste _ => exact ⟨_,rfl,by simp⟩
  | privileged token op =>
    cases op with
    | clipboardWrite _ => exact ⟨_,rfl,by simp [Capability.privileged]⟩
    | _ => exact (other fun _ => by rw [eq]; rfl).elim
  | _ => exact (other fun _ => by rw [eq]; rfl).elim

end LeanGtk.X11.Multi

namespace LeanGtk.X11.Multi.ScopedSlot

open Windows.Restricted.Scoped (TransferId Session unpack? identity matchesSlot)
open Clipboard.Permissions (Candidate)

variable {σ μ ε ρ : Type} {lim : Limits} {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim} {log : Log}

/-- Every point of a turn has an exact log, also in a turn that later fails. -/
theorem before {i : Input μ ρ} {b : Batch σ μ ε ρ lim} (h : Tied k s log) (run : Before s i b) :
    ∃ log', Tied k b.1 log' ∧ log <+: log' := by
  induction run with
  | start got => exact ⟨log,admitted h got,List.prefix_rfl⟩
  | more _ call ih =>
    obtain ⟨_,tied,more⟩ := ih
    obtain ⟨log',tied,again⟩ := grows tied call
    exact ⟨log',tied,more.trans again⟩

/-- So does every sequence of turns. -/
theorem turns {reports : List (Windows.Output μ ε)} (h : Tied k s log) (run : Turns s reports t) :
    ∃ log', Tied k t log' ∧ log <+: log' := by
  induction run with
  | refl => exact ⟨log,h,List.prefix_rfl⟩
  | step _ ok ih =>
    obtain ⟨_,tied,more⟩ := ih
    obtain ⟨log',tied,again⟩ := stepped tied ok
    exact ⟨log',tied,more.trans again⟩

/-- The command on the wire is that of the current grant: its window, its tag, and for a write its
text and token. -/
theorem wired (h : Tied k s log) (slot : ClaimSlot.Slotted s) (waiting : s.awaiting = true)
    {wire : MultiSession.State lim} {x} (session : s.session = some wire)
    (occupied : wire.selections.occupant? = some x) :
    ∃ c, (x.2.1,c) ∈ log ∧ x.1 = c.target.window ∧ x.2.1 = s.selectionTag ∧
      s.transfer? = some (identity c) ∧
      ∀ payload, x.2.2.2 = some payload → ∃ token,
        c.operation = .write token payload.bytes := by
  obtain ⟨o,r,full,names⟩ := slot.names waiting session occupied
  obtain ⟨rt,runtime,full⟩ := Option.bind_eq_some_iff.mp full
  obtain ⟨c,same,entry,held,opened,⟨_,r',has,fits⟩,_⟩ := h.current waiting runtime
  rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at has
  cases Option.some.inj (full.symm.trans has)
  refine ⟨c,by rw [names.tag]; exact entry,names.owner,names.tag,same,fun payload claim => ?_⟩
  obtain ⟨token,text,request,_,bytes⟩ := names.claim payload claim
  cases op : c.operation with
  | write act sent =>
    obtain ⟨_,rfl,eq⟩ := Windows.Restricted.Scoped.matches_write op fits
    cases request
    exact ⟨token,by rw [eq,bytes]⟩
  | field | application =>
    simp only [matchesSlot,op] at fits
    split at fits <;> simp_all

/-- Also within a turn, the command on the wire is that of the slot. -/
theorem before_slotted {i : Input μ ρ} {b : Batch σ μ ε ρ lim} (h : Bound k s)
    (slot : ClaimSlot.Slotted s) (run : Before s i b) :
    b.1.bindings = s.bindings ∧ ClaimSlot.Slotted b.1 := by
  induction run with
  | start got => exact ⟨admitted_bindings got,ClaimSlot.admitted slot got⟩
  | more _ call ih =>
    obtain ⟨same,good⟩ := ih
    have bound : Bound k _ := same.trans h
    obtain ⟨next,mark⟩ := ClaimSlot.iterated bound.retaining good call
    refine ⟨(iteration_bindings call).trans same,?_⟩
    rcases mark with clear | ⟨_,stop⟩
    · exact next.unmarked clear
    · cases stop

/-- A point of a turn on a connection that started scoped: after any turns and any iterations. -/
def Live (k : Launch σ μ ε ρ) (b : Batch σ μ ε ρ lim) : Prop :=
  ∃ (cfg : Backend.Config μ lim) (name data : ByteArray) (now : Instant) (first s : State σ μ ε ρ lim)
    (out : Output μ ε) (shared paced latched : Bool) (reports : List (Windows.Output μ ε))
    (i : Input μ ρ),
    startScoped k.profile k.config k.program cfg name data k.mode now = .ok (first,out) ∧
    Turns (((first.share shared).pace paced).latch latched) reports s ∧ Before s i b

private theorem turns_slotted {reports : List (Windows.Output μ ε)} (keep : ClaimSlot.Retaining s)
    (slot : ClaimSlot.Slotted s) (run : Turns s reports t) :
    ClaimSlot.Retaining t ∧ ClaimSlot.Slotted t := by
  induction run with
  | refl => exact ⟨keep,slot⟩
  | step _ ok ih =>
    obtain ⟨keep,slot,_⟩ := ClaimSlot.stepped ih.1 ih.2 ok
    exact ⟨keep,slot⟩

/-- Every such point has an exact log, and the slot names the command on the wire. -/
theorem Live.tied {b : Batch σ μ ε ρ lim} (h : Live k b) :
    (∃ log, Tied k b.1 log) ∧ ClaimSlot.Slotted b.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok,run,at_⟩ := h
  obtain ⟨start,quiet,wire,idle,_⟩ := started ok _ _ _
  obtain ⟨log,tied,_⟩ := turns start run
  obtain ⟨log',here,_⟩ := before tied at_
  have slot := (turns_slotted start.bindings.retaining (ClaimSlot.slotted_start wire idle quiet) run).2
  exact ⟨⟨log',here⟩,(before_slotted tied.bindings slot at_).2⟩

/-! ## What the profile allows -/

private theorem issue_class (a : Activation.State) (session : Lifecycle.Session μ)
    (u v : Commands.State μ lim) (cmd : Cmd μ ε) (r : Commands.Request μ ε)
    (h : Commands.issue a session none u cmd = some (v,r)) :
    Capability.request r = none ∨ Capability.request r = some (Capability.command cmd) := by
  cases cmd with
  | task job =>
    change (if h : u.jobs.length < lim.eventQueue then
      some ({u with
        nextTask := u.nextTask + 1,jobs := ⟨u.nextTask,none⟩ :: u.jobs,
        jobsBound := Nat.succ_le_of_lt h},Commands.Request.task u.nextTask job) else none) =
      some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | after d msg =>
    change (match u.timers.after a.now d msg with
      | (timers,none) => some ({u with timers},Commands.Request.scheduled (a.now+d))
      | (_,some _) => none) = some (v,r) at h
    split at h <;> cases h
    exact .inr rfl
  | openDialog token request =>
    cases allowed : a.accepts lim token <;> cases valid : request.validTypes <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,DialogRequest.checkTypes,valid,allowed,
        Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | clipboardWrite token _ | openURI token _ | notify token _ | removeNotification token _
  | startDrag token _ =>
    cases allowed : a.accepts lim token <;>
      simp only [Commands.issue,Cmd.check,Cmd.execute,allowed,Bool.false_eq_true,↓reduceIte] at h <;>
      cases h <;> first | exact .inl rfl | exact .inr rfl
  | _ =>
    simp only [Commands.issue,Cmd.check,Cmd.execute] at h
    try split at h
    all_goals cases h <;> exact .inr rfl

private theorem permitted_rules (cfg : Windows.Restricted.Profile) (lim : Limits) :
    Windows.Restricted.Rules cfg lim (Authority.Permitted (μ := μ) (ε := ε) cfg) := by
  constructor
  · intro e c h
    contradiction
  · intro grant ticket c h
    cases h
    exact grant
  · intro judge x auth grant c h
    change Capability.request x.2.request = some c at h
    rcases auth with ⟨r,_,u,v,ok⟩ | ⟨id,e,cmd,op⟩ | ⟨cmd,op⟩ | ⟨e,op⟩
    · rcases issue_class _ _ _ _ _ _ ok with eq | eq
      · rw [eq] at h; contradiction
      · rw [eq] at h
        cases h
        exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [cmd] at grant
      rw [op] at h
      cases h
      exact grant
    · rw [op] at h
      contradiction

/-- The three callbacks of a scoped connection keep to the classes of the profile. -/
theorem Bound.entries (h : Bound k s) : Authority.Entries k.profile s := by
  obtain ⟨start,resume,step⟩ := Windows.Restricted.Scoped.machine_carries (cfg := k.profile)
    (permitted_rules (μ := μ) (ε := ε) k.profile lim)
    (fun grant receive c eq => by cases eq; exact grant) k.program k.mode
  have ready {m : Windows.Machine σ μ ε ρ lim} {out}
      (good : Windows.Restricted.Carries (Authority.Permitted k.profile) m out ∧
        (out.cancelTasks.isEmpty = false → Capability.task ∈ k.profile.policy.grants)) :
      Authority.Ready k.profile m out := ⟨good.1.1,good.1.2,good.2⟩
  unfold Bound at h
  unfold Authority.Entries
  rw [h]
  exact ⟨fun rc m out ok => ready (start rc k.config m out ok),fun m slot => ready (resume m slot),
    fun m i t out slot ok => ready (step m i t out slot ok)⟩

/-- Every completed turn reports only decisions of the profile. -/
theorem turns_allowed {reports : List (Windows.Output μ ε)} (h : Bound k s)
    (slot : Authority.Slot k.profile s) (run : Turns s reports t) :
    Bound k t ∧ Authority.Slot k.profile t ∧ ∀ a ∈ reports, Authority.Report k.profile a := by
  induction run with
  | refl => exact ⟨h,slot,fun _ mem => nomatch mem⟩
  | step _ ok ih =>
    obtain ⟨fixed,slot,old⟩ := ih
    obtain ⟨next,new⟩ := Authority.step_allowed fixed.entries slot ok
    refine ⟨(step_bindings ok).trans fixed,next,fun a mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact old a mem
    · exact new a (by simpa using mem)

/-- So does every point within a turn, also in one that later fails. -/
theorem Live.allowed {b : Batch σ μ ε ρ lim} (h : Live k b) :
    Bound k b.1 ∧ Authority.BatchAllowed k.profile b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok,run,at_⟩ := h
  obtain ⟨start,_,_,_,none⟩ := started ok _ _ _
  obtain ⟨fixed,slot,_⟩ := turns_allowed start.bindings
    (fun m eq => by rw [none] at eq; contradiction) run
  obtain ⟨same,good⟩ := at_.allowed fixed.entries slot
  exact ⟨same.trans fixed,good⟩

/-- The class of the command that a waiting transfer has in the slot is granted. -/
theorem Live.class_ {b : Batch σ μ ε ρ lim} (h : Live k b) (waiting : b.1.awaiting = true) :
    ∃ rt o r cap, b.1.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
      Capability.receipt r = some cap ∧ cap ∈ k.profile.policy.grants ∧
      cap ∈ [Capability.clipboardRead,.clipboardWrite,.fieldPaste] := by
  obtain ⟨⟨log,tied⟩,_⟩ := h.tied
  obtain ⟨rt,runtime⟩ : ∃ rt, b.1.runtime = some rt := by
    cases found : b.1.runtime with
    | some rt => exact ⟨rt,rfl⟩
    | none => rw [(tied.before found).2.1] at waiting; contradiction
  obtain ⟨c,_,_,held,opened,⟨_,r,full,fits⟩,_⟩ := tied.current waiting runtime
  rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at full
  have good := h.allowed.2.1 rt runtime _ full
  have known : ∃ cap, Capability.receipt r = some cap ∧
      cap ∈ [Capability.clipboardRead,.clipboardWrite,.fieldPaste] := by
    change ∃ cap, Capability.request r.request = some cap ∧ _
    unfold matchesSlot at fits
    split at fits
    all_goals first
      | contradiction
      | (rename_i eq; exact ⟨_,by simp only [eq]; rfl,by simp [Capability.privileged]⟩)
      | (exact ⟨_,rfl,by simp⟩)
  obtain ⟨cap,found,clip⟩ := known
  exact ⟨rt,_,r,cap,runtime,full,found,good cap found,clip⟩

end LeanGtk.X11.Multi.ScopedSlot

namespace LeanGtk.X11.Multi.ScopedTrail

open Windows.Restricted.Scoped (budgetEvents budgetEvents_append)
open ScopedSlot (Launch Tied Log)

variable {σ μ ε ρ : Type} {lim : Limits} {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim} {log : Log}
  {entries : List (Windows.History.Entry σ μ ε ρ lim)}

/-- Any number of turns keeps the history. Its budgets reported all events that the host got, and no
others. -/
theorem turns {reports : List (Windows.Output μ ε)} (tied : Tied k s log) (h : Kept k s entries)
    (run : Turns s reports t) :
    ∃ more, Kept k t (entries ++ more) ∧ reports.flatMap (·.events) = budgetEvents more := by
  suffices all : (∃ log, Tied k t log) ∧
      ∃ more, Kept k t (entries ++ more) ∧ reports.flatMap (·.events) = budgetEvents more from all.2
  induction run with
  | refl => exact ⟨⟨log,tied⟩,[],by rw [List.append_nil]; exact h,rfl⟩
  | step _ ok ih =>
    obtain ⟨⟨_,tied⟩,more,kept,events⟩ := ih
    obtain ⟨next,kept,again⟩ := stepped tied kept ok
    obtain ⟨log,tied,_⟩ := ScopedSlot.stepped tied ok
    refine ⟨⟨log,tied⟩,more ++ next,by rw [← List.append_assoc]; exact kept,?_⟩
    rw [List.flatMap_append,events,budgetEvents_append]
    exact congrArg (_ ++ ·) again

/-- So does every point of a turn, also of one that later fails. -/
theorem before {i : Input μ ρ} {b : Batch σ μ ε ρ lim} (tied : Tied k s log) (h : Kept k s entries)
    (run : Before s i b) :
    (∃ log, Tied k b.1 log) ∧
      ∃ more, Kept k b.1 (entries ++ more) ∧ told b.2.2.1 = budgetEvents more := by
  induction run with
  | start got =>
    exact ⟨⟨log,ScopedSlot.admitted tied got⟩,[],by rw [List.append_nil]; exact admitted h got,rfl⟩
  | more _ call ih =>
    obtain ⟨⟨_,tied⟩,more,kept,events⟩ := ih
    obtain ⟨next,kept,again⟩ := iterated tied kept call
    obtain ⟨log,tied,_⟩ := ScopedSlot.grows tied call
    exact ⟨⟨log,tied⟩,more ++ next,by rw [← List.append_assoc]; exact kept,
      again.trans (by rw [events,budgetEvents_append])⟩

/-- The history of the application at a point of a scoped connection: after any turns, and then any
iterations of the next turn. Its budgets reported exactly the events that the host got. -/
theorem reached {cfg : Backend.Config μ lim} {name data : ByteArray} {now : Instant}
    {first : State σ μ ε ρ lim} {out : Output μ ε} {shared paced latched : Bool}
    {reports : List (Windows.Output μ ε)} {i : Input μ ρ} {b : Batch σ μ ε ρ lim}
    (ok : startScoped k.profile k.config k.program cfg name data k.mode now = .ok (first,out))
    (run : Turns (((first.share shared).pace paced).latch latched) reports s) (at_ : Before s i b) :
    (∃ log, Tied k b.1 log) ∧ ∃ entries, Kept k b.1 entries ∧
      budgetEvents entries = reports.flatMap (·.events) ++ told b.2.2.1 := by
  obtain ⟨start,_,_,_,empty⟩ := ScopedSlot.started ok shared paced latched
  have fresh : Kept k (((first.share shared).pace paced).latch latched) [] :=
    ⟨start.bindings,fun _ => rfl,fun _ eq => by rw [empty] at eq; contradiction⟩
  obtain ⟨entries,kept,events⟩ := turns start fresh run
  obtain ⟨_,tied,_⟩ := ScopedSlot.turns start run
  obtain ⟨tied,more,kept,again⟩ := before tied kept at_
  exact ⟨tied,_,kept,by rw [List.nil_append,budgetEvents_append,events,again]⟩

/-- The step that gives a privileged command to the wire. The history of the application, from its
real start, has the budget that took this command from the queue after its checks, and the budget
that issued its token for a genuine event of the same window. The ledger of that window still accepts
the token at this step, and the wire got the text that the program gave. The grant of the step names
the same window, token and text, and it is the new entry of the log. -/
def Sent (k : Launch σ μ ε ρ) (s t : State σ μ ε ρ lim) (log : Log)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) (o : WindowRoster.Owner)
    (r : Commands.Receipt μ ε) (token : UserActivation) (op : Privileged) : Prop :=
  ∃ settings wire m next text ledger payload issued c, ∃ held : Windows.Machine σ μ ε ρ lim,
    s.session = some wire ∧ s.runtime = some m ∧ t.session = some next ∧ t.runtime = some held ∧
    t.selectionTag = s.selectionTag ∧
    Windows.Restricted.Scoped.Trail k.profile k.program settings k.config k.mode m entries ∧
    Windows.Restricted.Scoped.Trail k.profile k.program settings k.config k.mode held entries ∧
    op = .clipboardWrite text ∧ r.command = .clipboardWrite token text ∧
    Windows.Restricted.Scoped.Issued k.profile k.program settings k.mode entries o r token text ∧
    m.state.roster.live o = true ∧ Windows.History.ledger? m o = some ledger ∧
    (ledger.tick lim (s.now-s.epoch)).accepts lim token = true ∧
    Windows.Restricted.Scoped.Minted entries o token issued ∧ issued ≤ ledger.now ∧
    max ledger.now (s.now-s.epoch) ≤ issued + lim.activationWindow ∧
    payload.text = text ∧ payload.bytes = Utf8.encode text ∧
    wire.submitSelection o s.selectionTag .clipboard (.claim payload) = .ok next ∧
    c.target.window = o ∧ c.operation = .write token payload.bytes ∧
    Tied k t (log ++ [(s.selectionTag,c)])

private theorem matched {c : Clipboard.Permissions.Candidate} {r : Commands.Receipt μ ε}
    {token : UserActivation} {text : String}
    (fits : Windows.Restricted.Scoped.matchesSlot c r = true)
    (ask : r.request = .privileged token (.clipboardWrite text)) :
    c.operation = .write token (Utf8.encode text) := by
  cases op : c.operation with
  | write act sent =>
    obtain ⟨_,rfl,eq⟩ := Windows.Restricted.Scoped.matches_write op fits
    cases ask
    rw [eq]
  | field | application =>
    simp only [Windows.Restricted.Scoped.matchesSlot,op] at fits
    split at fits <;> simp_all

/-- Every privileged command that a scoped connection gives to the wire has all of this behind it. -/
theorem sent {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)} {o : WindowRoster.Owner}
    {receipt : Commands.Receipt μ ε} {token : UserActivation} {op : Privileged}
    (tied : Tied k b.1 log) (h : Kept k b.1 entries) (ok : iteration b = .ok r)
    (fresh : b.1.awaiting = false) (began : r.value.1.awaiting = true)
    (observed : b.1.runtime.bind (·.clipboard) = some (o,receipt))
    (ask : receipt.request = .privileged token op) :
    Sent k b.1 r.value.1 log entries o receipt token op := by
  obtain ⟨log',after,⟨_,_,still⟩ | moved⟩ := ScopedSlot.iterated tied ok
  · rw [still began] at fresh; contradiction
  have kind : b.1.granting := by
    by_cases kind : b.1.granting
    · exact kind
    · rw [(ScopedSlot.iterated_other tied kind ok).2 began] at fresh; contradiction
  obtain ⟨_,call,_⟩ := iteration_grant kind ok
  obtain ⟨wire,m,o',r',next,w,session,runtime,slot,same,kept,submit,session',runtime',tag⟩ :=
    ScopedSlot.submitted (State.grant_ok call) fresh began
  rw [runtime,Option.bind_some,slot] at observed
  cases observed
  cases moved with
  | stalled _ _ _ _ _ _ _ no | refused _ _ _ no | answered _ _ _ _ _ _ _ _ _ _ _ _ no =>
    rw [no.1] at began; contradiction
  | @handed _ rt r c _ _ _ session₂ runtime₂ slot₂ fits =>
    cases Option.some.inj (runtime.symm.trans runtime₂)
    have eq := Option.some.inj (slot.symm.trans slot₂)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨settings,run⟩ := h.ran m runtime
    have run' := run.host same kept
    obtain ⟨_,ledger,command,checked,wired⟩ := SlotTransfer.submit_iff.mp submit
    have write : ∃ payload, command = .claim payload := by
      rcases checked.classified with ⟨payload,rfl,_⟩ | ⟨rfl,_⟩
      · exact ⟨payload,rfl⟩
      · rcases checked.read with ⟨⟨_,eq⟩,_⟩ | ⟨⟨_,eq⟩,_⟩ <;> rw [ask] at eq <;> contradiction
    obtain ⟨payload,rfl⟩ := write
    obtain ⟨act,text,_,req,_,accepted,_,_,_,exactText,bytes⟩ := checked.write
    cases ask.symm.trans req
    have issued := run.issued slot ask
    have stored : Windows.History.ledger? m c.target.window = some ledger :=
      (same.ledgers _).symm.trans checked.stored
    obtain ⟨time,mint,early,bound,_⟩ := run.minted stored accepted
    have live := checked.live
    rw [same.roster] at live
    have operation : c.operation = .write token payload.bytes := by
      rw [bytes]; exact matched fits ask
    exact ⟨settings,wire,m,w,text,ledger,payload,time,c,next,session,runtime,session',runtime',tag,
      run,run',rfl,issued.2.1,issued,live,stored,accepted,mint,early,bound,exactText,bytes,wired,rfl,
      operation,after⟩

end LeanGtk.X11.Multi.ScopedTrail

namespace LeanGtk.Driver.XHost.Batch

open X11.Multi (ClaimFrame)
open X11.Multi.ScopedSlot (Launch Log Tied)
open X11.Multi.ClaimSlot (Unclaimed Claimed)
open Windows.Restricted.Scoped (identity)
open Clipboard.Permissions (Candidate)

variable {β σ μ ε ρ : Type} {initial b next : Batch β σ μ ε ρ} {stop : Option Duration}
  {k : Launch σ μ ε ρ}

/-- Turns after turns. -/
theorem Reached.trans (first : Reached stop initial b) (rest : Reached stop b next) :
    Reached stop initial next := by
  induction rest with
  | start => exact first
  | more _ edge ih => exact ih.more edge

/-- The host changes the display only through turns of the backend, so that every state it reaches
has an exact log, which goes on from the earlier one. -/
theorem Reached.tied {log : Log} (path : Reached stop initial b) (h : Tied k initial.display log) :
    ∃ log', Tied k b.display log' ∧ log <+: log' := by
  induction path with
  | start => exact ⟨log,h,List.prefix_rfl⟩
  | more _ edge ih =>
    obtain ⟨log',tied,more⟩ := ih
    cases edge with
    | withdraw => exact ⟨log',tied,more⟩
    | @short _ _ _ _ ready _ write =>
      exact ⟨log',by rw [((retry write).2.2 ready).1]; exact tied,more⟩
    | step _ write _ _ go =>
      obtain ⟨_,_,_,_,step⟩ := advanced write go
      obtain ⟨next,tied,again⟩ := X11.Multi.ScopedSlot.stepped tied step
      exact ⟨next,tied,more.trans again⟩

/-- The same invariant as for the other launches: a claim in the batch names the slot, and only an
approved sample at its first byte lets it start. -/
theorem Reached.scoped_tracked (path : Reached stop initial b) (h : Tied k initial.display [])
    (quiet : Unclaimed initial.display initial.out) (wire : initial.display.session = none) :
    Tracked stop initial b := by
  have idle : initial.display.awaiting = false := by
    cases live : initial.display.runtime with
    | none => exact (h.before live).2.1
    | some m =>
      by_cases wait : initial.display.awaiting = true
      · obtain ⟨_,_,mem,_⟩ := h.current wait live
        contradiction
      · simpa using wait
  exact path.tracked_from ⟨h.bindings.retaining,X11.Multi.ClaimSlot.slotted_start wire idle quiet,
    fun f eq => by rw [quiet.claim] at eq; contradiction,
    fun f eq => by rw [quiet.claim] at eq; contradiction,
    fun n eq => by rw [quiet.withdrawn] at eq; contradiction⟩

/-- At this sample the claim is that of the current grant. The grant is a write of exactly these
bytes under the token of the gesture, its window is live, and the activation ledger of that window
still accepts the token. -/
def Granted (k : Launch σ μ ε ρ) (log : Log) (b : Batch β σ μ ε ρ) (f : ClaimFrame)
    (sample : Instant) : Prop :=
  ∃ c token wire rt payload w, (b.display.selectionTag,c) ∈ log ∧
    b.display.transfer? = some (identity c) ∧ c.operation = .write token payload.bytes ∧
    b.display.session = some wire ∧ b.display.runtime = some rt ∧
    Windows.Restricted.Scoped.Submitted k.profile rt c ∧
    wire.selections.claim? f.serial = some (c.target.window,b.display.selectionTag,payload) ∧
    rt.state.roster.live c.target.window = true ∧
    rt.state.windows[c.target.window]? = some w ∧
    (w.host.route.activation.tick .default (max b.display.now sample - b.display.epoch)).accepts
      .default token = true

/-- A permitted first byte of a claim belongs to the current grant. -/
theorem granted {f : ClaimFrame} {sample : Instant} {log : Log} (tied : Tied k b.display log)
    (permitted : b.display.permitClaim f sample = true) : Granted k log b f sample := by
  obtain ⟨wire,rt,o,r,payload,token,text,w,session,runtime,waiting,claim,slot,request,bytes,live,
    stored,accepted⟩ := X11.Multi.State.permitClaim_checked permitted
  obtain ⟨c,same,entry,sub⟩ := tied.current waiting runtime
  obtain ⟨held,opened,⟨_,r',has,fits⟩,_⟩ := id sub
  rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at has
  cases Option.some.inj (slot.symm.trans has)
  refine ⟨c,token,wire,rt,payload,w,entry,same,?_,session,runtime,sub,claim,live,stored,accepted⟩
  cases op : c.operation with
  | write act sent =>
    obtain ⟨_,rfl,eq⟩ := Windows.Restricted.Scoped.matches_write op fits
    cases request
    rw [eq,bytes]
  | field | application =>
    simp only [Windows.Restricted.Scoped.matchesSlot,op] at fits
    split at fits <;> simp_all

/-! ## The gesture behind a scoped claim -/

open Windows.Restricted.Scoped (Trail Issued Minted budgetEvents)
open Windows.History (Entry ledger?)

/-- At this sample a validated gesture of the window that asked authorizes this very text.

The history has every budget of the application since its launch. Its events are those of the outputs
that the host completed and of the one that it sends now. In this history one budget took the
command from the queue, and one budget issued its token for a genuine event of the same window. The
current grant is for the same window, token and bytes. After the deadline of that gesture no sample
permits this frame. -/
def Traced (k : Launch σ μ ε ρ) (log : Log) (initial b : Batch β σ μ ε ρ) (f : ClaimFrame)
    (sample : Instant) : Prop :=
  ∃ done inputs settings, ∃ entries : List (Entry σ μ ε ρ .default),
  ∃ c wire rt r token text payload ledger issued,
    Driven initial done inputs b ∧
    Trail k.profile k.program settings k.config k.mode rt entries ∧
    budgetEvents entries =
      ((done ++ [b.out]).flatMap (·.outputs.toList)).flatMap (·.events) ∧
    b.display.session = some wire ∧ b.display.runtime = some rt ∧ b.display.awaiting = true ∧
    rt.clipboard = some (c.target.window,r) ∧
    Issued k.profile k.program settings k.mode entries c.target.window r token text ∧
    (b.display.selectionTag,c) ∈ log ∧ b.display.transfer? = some (identity c) ∧
    c.operation = .write token payload.bytes ∧
    wire.selections.claim? f.serial = some (c.target.window,b.display.selectionTag,payload) ∧
    payload.bytes = Utf8.encode text ∧ rt.state.roster.live c.target.window = true ∧
    Minted entries c.target.window token issued ∧
    ledger? rt c.target.window = some ledger ∧ issued ≤ ledger.now ∧
    max ledger.now (max b.display.now sample - b.display.epoch) ≤
      issued + Limits.default.activationWindow ∧
    ∀ later, issued + Limits.default.activationWindow < later - b.display.epoch →
      b.display.permitClaim f later = false

/-- A permitted sample on a scoped connection has all of this behind it. -/
theorem Reached.traced {f : ClaimFrame} {sample : Instant} {log : Log}
    (path : Reached stop initial b) (start : Tied k initial.display [])
    (empty : initial.display.runtime = none) (reports : initial.out.outputs = #[])
    (tied : Tied k b.display log) (permitted : b.display.permitClaim f sample = true) :
    Traced k log initial b f sample := by
  obtain ⟨done,inputs,driven⟩ := path.driven
  obtain ⟨entries,kept,events⟩ := X11.Multi.ScopedTrail.turns start
    (entries := []) ⟨start.bindings,fun _ => rfl,fun _ eq => by rw [empty] at eq; contradiction⟩
    (driven.turns reports)
  rw [List.nil_append] at kept
  obtain ⟨wire,rt,o,r,payload,token,text,w,session,runtime,waiting,claim,slot,request,bytes,live,
    stored,accepted⟩ := X11.Multi.State.permitClaim_checked permitted
  obtain ⟨c,act,wire',rt',sent,_,entry,same,op,session',runtime',_,claim',_⟩ := granted tied permitted
  cases Option.some.inj (runtime.symm.trans runtime')
  cases Option.some.inj (session.symm.trans session')
  have eq := Option.some.inj (claim.symm.trans claim')
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,_,rfl⟩ := eq
  obtain ⟨settings,run⟩ := kept.ran rt runtime
  have ledger : ledger? rt c.target.window = some w.host.route.activation := by
    simp only [ledger?,stored,Option.map_some]
  obtain ⟨issued,mint,early,bound,late⟩ := run.minted ledger accepted
  have token_ : act = token := by
    obtain ⟨c',same',entry',held,opened,⟨_,r',full,fits⟩,_⟩ := tied.current waiting runtime
    rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at full
    cases (tied.exact entry entry').1 rfl
    cases Option.some.inj (slot.symm.trans full)
    obtain ⟨_,rfl,_⟩ := Windows.Restricted.Scoped.matches_write op fits
    cases request; rfl
  subst act
  refine ⟨done,inputs,settings,entries,c,wire,rt,r,token,text,payload,_,issued,driven,run,events.symm,
    session,runtime,waiting,slot,run.issued slot request,entry,same,op,claim,bytes,live,mint,ledger,
    early,bound,fun later expired => ?_⟩
  refine Bool.eq_false_iff.mpr fun again => ?_
  obtain ⟨_,rt',o',r',_,token',text',w',_,runtime',_,_,slot',request',_,_,stored',accepted'⟩ :=
    X11.Multi.State.permitClaim_checked again
  cases Option.some.inj (runtime.symm.trans runtime')
  cases Option.some.inj (slot.symm.trans slot')
  have token_ : token = token' := by
    have same := request.symm.trans request'
    cases same; rfl
  subst token'
  cases Option.some.inj (stored.symm.trans stored')
  have none := late (max b.display.now later - b.display.epoch) (Nat.lt_of_lt_of_le expired
    (Nat.sub_le_sub_right (Nat.le_max_right b.display.now later) _))
  rw [none] at accepted'
  contradiction

/-! ## The command in the slot (review/PLAN.md §3c) -/

/-- While a command waits, the wire has the window, the number and the text of the receipt in the slot,
and the history of the scoped budgets has the budget that took this command from the queue. -/
theorem Reached.scoped_names {loop : Loop.State β σ μ ε ρ} {cfg : X11.Backend.Config μ .default}
    {name data : ByteArray} {now : Instant} {s : X11.Multi.State σ μ ε ρ .default}
    {out : X11.Multi.Output μ ε} {shared paced latched : Bool}
    (path : Reached stop ⟨loop,((s.share shared).pace paced).latch latched,out⟩ b)
    (ok : X11.Multi.startScoped k.profile k.config k.program cfg name data k.mode now = .ok (s,out))
    (waiting : b.display.awaiting = true) {wire : X11.MultiSession.State .default} {x}
    (session : b.display.session = some wire) (occupied : wire.selections.occupant? = some x) :
    ∃ entries settings rt o r,
      Trail k.profile k.program settings k.config k.mode rt entries ∧ b.display.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ X11.Multi.ClaimSlot.Names o r b.display.selectionTag x ∧
      ∀ payload, x.2.2.2 = some payload → ∃ token text, payload.bytes = Utf8.encode text ∧
        r.request = .privileged token (.clipboardWrite text) ∧
        Issued k.profile k.program settings k.mode entries o r token text := by
  obtain ⟨start,quiet,none_,_,empty⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
  obtain ⟨done,inputs,driven⟩ := path.driven
  obtain ⟨entries,kept,_⟩ := X11.Multi.ScopedTrail.turns start
    (entries := []) ⟨start.bindings,fun _ => rfl,fun _ eq => by rw [empty] at eq; contradiction⟩
    (driven.turns (X11.Multi.startScoped_reports ok))
  rw [List.nil_append] at kept
  obtain ⟨o,r,slot,names⟩ := (path.scoped_tracked start quiet none_).slot.names waiting session occupied
  obtain ⟨rt,runtime,full⟩ := Option.bind_eq_some_iff.mp slot
  obtain ⟨settings,run⟩ := kept.ran rt runtime
  refine ⟨entries,settings,rt,o,r,run,runtime,full,names,fun payload eq => ?_⟩
  obtain ⟨token,text,request,_,bytes⟩ := names.claim payload eq
  exact ⟨token,text,bytes,request,run.issued full request⟩

end LeanGtk.Driver.XHost.Batch

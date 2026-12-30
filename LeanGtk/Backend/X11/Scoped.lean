import LeanGtk.Backend.X11.ClaimHistory
import LeanGtk.Backend.X11.History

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
    .fresh start.bindings empty (ScopedSlot.started_deaf ok shared paced latched)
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
  obtain ⟨wire,m,o',r',next,w,session,runtime,slot,same,less,kept,submit,session',runtime',tag⟩ :=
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
    obtain ⟨settings,run,_⟩ := h.ran m runtime
    have run' := run.host same less kept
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

/-- The step that hands a read to the wire, for the grant `c`. The history of the application, from its
real start, has the input that asked for this grant (`turn`). The host has no other pending read. The grant is
the one of the command in the slot. At this step its deadline is not over, its window is live and its
class is in the profile. The wire got one request for text, under the current tag, which the log had
not used. The stored ID is that of the grant. -/
def Read (k : Launch σ μ ε ρ) (s t : State σ μ ε ρ lim) (log : Log)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) (c : Clipboard.Permissions.Candidate)
    (deadline : Instant) (turn : Nat) : Prop :=
  ∃ settings, ∃ m : Windows.Machine σ μ ε ρ lim, ∃ receipt wire next,
    s.runtime = some m ∧ s.session = some wire ∧ t.session = some next ∧
    Windows.Restricted.Scoped.Trail k.profile k.program settings k.config k.mode m entries ∧
    Windows.Restricted.Scoped.Asked k.config entries c deadline turn ∧
    Windows.Restricted.Scoped.pendingRead m = some (c,deadline) ∧
    m.clipboard = some (c.target.window,receipt) ∧
    Windows.Restricted.Scoped.matchesSlot c receipt = true ∧
    s.now-s.epoch ≤ deadline ∧ m.state.roster.live c.target.window = true ∧
    ((∃ q, c.operation = .field q ∧ Capability.fieldPaste ∈ k.profile.policy.grants) ∨
      ∃ r, c.operation = .application r ∧ Capability.clipboardRead ∈ k.profile.policy.grants) ∧
    wire.submitSelection c.target.window s.selectionTag .clipboard (.read .utf8) = .ok next ∧
    t.selectionTag = s.selectionTag ∧
    t.transfer? = some (Windows.Restricted.Scoped.identity c) ∧
    Tied k t (log ++ [(s.selectionTag,c)]) ∧
    ∀ x ∈ log, x.1 ≠ s.selectionTag ∧
      Windows.Restricted.Scoped.identity x.2 ≠ Windows.Restricted.Scoped.identity c

/-- Every read that a scoped connection gives to the wire has all of this behind it. -/
theorem read {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    {x : WindowRoster.Owner × Commands.Receipt μ ε}
    (tied : Tied k b.1 log) (h : Kept k b.1 entries) (ok : iteration b = .ok r)
    (fresh : b.1.awaiting = false) (began : r.value.1.awaiting = true)
    (observed : b.1.runtime.bind (·.clipboard) = some x)
    (ask : (∃ ticket, x.2.request = .fieldPaste ticket) ∨ ∃ f, x.2.request = .clipboardRead f) :
    ∃ c deadline turn, Read k b.1 r.value.1 log entries c deadline turn := by
  obtain ⟨log',after,⟨_,_,still⟩ | moved⟩ := ScopedSlot.iterated tied ok
  · rw [still began] at fresh; contradiction
  cases moved with
  | stalled _ _ _ _ _ _ _ no | refused _ _ _ no | answered _ _ _ _ _ _ _ _ _ _ _ _ no =>
    rw [no.1] at began; contradiction
  | @handed wire m receipt c held bound _ session runtime slot fits opened prepared allowed _ sent =>
    rcases sent.symm with ⟨no,_⟩ | ⟨_,tag,id,m',w,_,session',_,submit⟩
    · rw [no] at began; contradiction
    rw [runtime,Option.bind_some,slot] at observed
    cases observed
    dsimp only at ask
    obtain ⟨settings,run,_⟩ := h.ran m runtime
    -- A read in the slot has a grant of the read kind.
    have kind : ∃ serial, Windows.Restricted.Scoped.identity c = .read serial := by
      cases op : c.operation with
      | field | application => exact ⟨c.serial,by simp [Windows.Restricted.Scoped.identity,op]⟩
      | write =>
        obtain ⟨_,rfl,_⟩ := Windows.Restricted.Scoped.matches_write op fits
        rcases ask with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
    obtain ⟨serial,kind⟩ := kind
    obtain ⟨deadline,pending,time,live,class_⟩ := allowed.read kind
    have same := (Windows.Restricted.Scoped.Session.prepared prepared).1
    have less := held.prepare_narrows (b.1.now-b.1.epoch)
    obtain ⟨here,packed⟩ := Windows.Restricted.Scoped.pack_unpack opened
    rw [prepared,packed] at less
    rw [same,here] at live
    have pending := less.pending _ pending
    obtain ⟨_,ledger,command,checked,wired⟩ := SlotTransfer.submit_iff.mp submit
    have read : command = .read .utf8 := by
      rcases checked.classified with ⟨payload,rfl,_⟩ | ⟨rfl,_⟩
      · obtain ⟨_,_,_,req,_⟩ := checked.write
        rcases ask with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [req] at eq <;> cases eq
      · rfl
    subst read
    obtain ⟨turn,origin⟩ := run.asked.2 _ _ pending
    refine ⟨c,deadline,turn,settings,m,receipt,wire,w,runtime,session,session',run,origin,
      pending,slot,fits,time,live,class_,wired,tag,id,after,fun x mem => ?_⟩
    have less := ((tied.tracks m runtime).bound x mem).2 fresh
    refine ⟨Nat.ne_of_lt less,fun eq => ?_⟩
    have one := (after.exact (List.mem_append_left _ mem) (List.mem_append_right _
      (List.mem_singleton.mpr rfl))).2 eq
    rw [one] at less
    exact Nat.lt_irrefl _ less

end LeanGtk.X11.Multi.ScopedTrail

/-! ## Counting the transfers -/

namespace LeanGtk.X11.Multi.ScopedCount

open Windows.Restricted.Scoped (TransferId identity unpack?)
open ScopedSlot (Launch Tied Log)

variable {σ μ ε ρ : Type} {lim : Limits} {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim} {log : Log}

/-- The transfer that this iteration handed to the wire. The wire was not in use for a transfer before,
and it is after. -/
def handed (e : Edge σ μ ε ρ lim) : Option TransferId :=
  if e.1.1.awaiting = false ∧ e.2.value.1.awaiting = true then e.2.value.1.transfer? else none

/-- The transfer whose text this iteration gave to the application. The iteration takes the result of
the wire for the stored ID, and the session answers that it is delivered. The iteration does just this
call (`scoped_enforced`). -/
def delivered (k : Launch σ μ ε ρ) (e : Edge σ μ ε ρ lim) : Option TransferId :=
  let s := e.1.1
  match s.transfer?,s.runtime.bind (unpack? k.profile),s.session.bind (·.takeSelection) with
  | some id,some held,some (answer,_) =>
    if s.granting ∧ s.awaiting = true ∧
        (held.complete (s.now-s.epoch) id (terminal answer.result)).2 = .delivered then some id else none
  | _,_,_ => none

/-- The IDs handed over and delivered so far, in order. A transfer in progress is the last handover and
has no delivery. -/
private structure Counted (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (log : Log)
    (hs ds : List TransferId) : Prop where
  tied : Tied k s log
  known : hs.Sublist (log.map fun x => identity x.2)
  sub : ds.Sublist hs
  busy : s.awaiting = true → ∃ older id, hs = older ++ [id] ∧ s.transfer? = some id ∧ ds.Sublist older

/-- With the same log, a transfer in progress is the same one. -/
private theorem same_transfer (one : Tied k s log) (two : Tied k t log) (wait : s.awaiting = true)
    (still : t.awaiting = true) : t.transfer? = s.transfer? ∧ t.selectionTag = s.selectionTag := by
  have live {u : State σ μ ε ρ lim} (h : Tied k u log) (w : u.awaiting = true) :
      ∃ c, u.transfer? = some (identity c) ∧ (u.selectionTag,c) ∈ log ∧
        ∀ x ∈ log, x.1 ≤ u.selectionTag := by
    cases now : u.runtime with
    | none => rw [(h.before now).2.1] at w; contradiction
    | some m =>
      obtain ⟨c,same,mem,_⟩ := h.current w now
      exact ⟨c,same,mem,fun x hx => ((h.tracks m now).bound x hx).1⟩
  obtain ⟨c,a,mem,top⟩ := live one wait
  obtain ⟨d,b,mem',top'⟩ := live two still
  have tag := Nat.le_antisymm (top' _ mem) (top _ mem')
  have eq : c = d := congrArg Prod.snd ((one.exact mem mem').1 tag)
  subst eq
  exact ⟨b.trans a.symm,tag.symm⟩

private theorem Counted.move {hs ds : List TransferId} (h : Counted k s log hs ds) (next : Tied k t log)
    (still : t.awaiting = true → s.awaiting = true) : Counted k t log hs ds :=
  ⟨next,h.known,h.sub,fun wait => by
    obtain ⟨older,id,eq,same,sub⟩ := h.busy (still wait)
    exact ⟨older,id,eq,(same_transfer h.tied next (still wait) wait).1.trans same,sub⟩⟩

private theorem delivered_cases (e : Edge σ μ ε ρ lim) :
    delivered k e = none ∨ e.1.1.granting ∧ e.1.1.awaiting = true ∧ delivered k e = e.1.1.transfer? := by
  unfold delivered
  dsimp only
  split
  · rename_i same _ _
    split
    · rename_i all
      exact .inr ⟨all.1,all.2.1,same.symm⟩
    · exact .inl rfl
  · exact .inl rfl

private theorem Counted.iterated {hs ds : List TransferId} {b : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (h : Counted k b.1 log hs ds) (ok : iteration b = .ok r) :
    ∃ log', Counted k r.value.1 log' (hs ++ (handed (b,r)).toList) (ds ++ (delivered k (b,r)).toList) := by
  obtain ⟨log',next,moved⟩ := ScopedSlot.iterated h.tied ok
  refine ⟨log',?_⟩
  have rest : r.value.1.awaiting = false → handed (b,r) = none := fun no => by simp [handed,no]
  have quiet (idle : b.1.awaiting = false) : delivered k (b,r) = none := by
    rcases delivered_cases (k := k) (b,r) with eq | ⟨_,wait,_⟩
    · exact eq
    · rw [show b.1.awaiting = true from wait] at idle; contradiction
  rcases moved with ⟨kind,rfl,still⟩ | moved
  · have one : handed (b,r) = none := by
      unfold handed
      split
      · rename_i both
        rw [still both.2] at both; exact nomatch both.1
      · rfl
    have two : delivered k (b,r) = none :=
      (delivered_cases (k := k) (b,r)).resolve_right fun no => kind no.1
    simpa [one,two] using h.move next still
  cases moved with
  | @handed _ _ _ c _ _ fresh _ _ _ _ _ _ _ _ sent =>
    have grown : (log.map fun x => identity x.2).Sublist
        ((log ++ [(b.1.selectionTag,c)]).map fun x => identity x.2) := by simp
    rw [quiet fresh]
    rcases sent with ⟨wait,_,id,_⟩ | ⟨no,_⟩
    · have one : handed (b,r) = some (identity c) := by simp [handed,fresh,wait,id]
      rw [one]
      refine ⟨next,?_,by simpa using h.sub.trans (List.sublist_append_left ..),
        fun _ => ⟨hs,identity c,rfl,id,by simpa using h.sub⟩⟩
      simpa using h.known.append (List.Sublist.refl [identity c])
    · rw [rest no]
      exact ⟨next,by simpa using h.known.trans grown,by simpa using h.sub,
        fun wait => by rw [no] at wait; contradiction⟩
  | stalled fresh _ _ _ _ _ _ ended =>
    simpa [quiet fresh,rest ended.1] using h.move next fun w => by rw [ended.1] at w; contradiction
  | refused fresh _ _ ended =>
    simpa [quiet fresh,rest ended.1] using h.move next fun w => by rw [ended.1] at w; contradiction
  | answered waiting _ _ _ _ _ _ _ _ _ _ _ ended =>
    rw [rest ended.1]
    obtain ⟨older,id,rfl,same,sub⟩ := h.busy waiting
    refine ⟨next,by simpa using h.known,?_,fun w => by rw [ended.1] at w; contradiction⟩
    rcases delivered_cases (k := k) (b,r) with eq | ⟨_,_,eq⟩
    · simpa [eq] using h.sub
    · rw [eq,show b.1.transfer? = some id from same]
      simpa using sub.append (List.Sublist.refl [id])

/-- The steps of a run in order, from any state on. Between two of them the backend takes an input or
ends a turn. -/
private inductive Chain (s : State σ μ ε ρ lim) : List (Edge σ μ ε ρ lim) → State σ μ ε ρ lim → Prop where
  | start : Chain s [] s
  | input {xs t i a} (run : Chain s xs t) (got : Admitted t i a) : Chain s xs a
  | done {xs b t out} (run : Chain s xs b.1) (ok : completeBatch b = .ok (t,out)) : Chain s xs t
  | step {xs b r} (run : Chain s xs b.1) (ok : iteration b = .ok r) : Chain s (xs ++ [(b,r)]) r.value.1

private theorem Chain.iterations {n : Nat} {b last : Batch σ μ ε ρ lim}
    {xs ys : List (Edge σ μ ε ρ lim)} (h : Chain s xs b.1) (run : Iterations n b ys last) :
    Chain s (xs ++ ys) last.1 := by
  induction run generalizing xs with
  | empty => rw [List.append_nil]; exact h
  | stop ok => exact h.step ok
  | more ok _ ih =>
    have all := ih (h.step ok)
    rwa [List.append_assoc] at all

private theorem Chain.execution {xs : List (Edge σ μ ε ρ lim)} {seen : List (Windows.Output μ ε)}
    (run : Installation.Execution s seen xs t) : Chain s xs t := by
  induction run with
  | empty => exact .start
  | more _ trace ih =>
    obtain ⟨_,_,got,_,loop,done⟩ := trace
    exact (Chain.iterations (b := (_,_)) (ih.input got) loop).done done

private theorem Chain.split {all xs ys : List (Edge σ μ ε ρ lim)} {e : Edge σ μ ε ρ lim}
    (run : Chain s all t) (eq : all = xs ++ e :: ys) :
    Chain s xs e.1.1 ∧ iteration e.1 = .ok e.2 ∧ Chain e.2.value.1 ys t := by
  induction run generalizing ys with
  | start => simp at eq
  | input _ got ih => obtain ⟨a,b,rest⟩ := ih eq; exact ⟨a,b,rest.input got⟩
  | done _ ok ih => obtain ⟨a,b,rest⟩ := ih eq; exact ⟨a,b,rest.done ok⟩
  | step run ok ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨rest,z,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
      cases same
      exact ⟨run,ok,.start⟩
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
      obtain ⟨before,same⟩ := List.append_inj' eq rfl
      cases same
      obtain ⟨a,b,later⟩ := ih before
      exact ⟨a,b,by rw [List.concat_eq_append]; exact later.step ok⟩

private theorem Counted.chain {hs ds : List TransferId} {xs : List (Edge σ μ ε ρ lim)}
    (h : Counted k s log hs ds) (run : Chain s xs t) :
    ∃ log', Counted k t log' (hs ++ xs.filterMap handed) (ds ++ xs.filterMap (delivered k)) := by
  induction run with
  | start => exact ⟨log,by simpa using h⟩
  | input _ got ih =>
    obtain ⟨log',h⟩ := ih
    exact ⟨log',h.move (ScopedSlot.admitted h.tied got) (SlotStart.admitted got)⟩
  | done _ ok ih =>
    obtain ⟨log',h⟩ := ih
    exact ⟨log',h.move (ScopedSlot.completed h.tied ok) fun w =>
      (ScopedSlot.completed_awaiting ok).symm.trans w⟩
  | step _ ok ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨log',next⟩ := h.iterated ok
    refine ⟨log',?_⟩
    rw [List.filterMap_append,List.filterMap_append,← List.append_assoc,← List.append_assoc]
    have one (e : Edge σ μ ε ρ lim) (f : Edge σ μ ε ρ lim → Option TransferId) :
        [e].filterMap f = (f e).toList := by cases eq : f e <;> simp [eq]
    rw [one,one]
    exact next

/-- While a transfer goes on, whatever the wire does for it, it keeps its tag and its ID. -/
theorem goes_on {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)} (tied : Tied k b.1 log)
    (ok : iteration b = .ok r) (wait : b.1.awaiting = true) (still : r.value.1.awaiting = true) :
    r.value.1.transfer? = b.1.transfer? ∧ r.value.1.selectionTag = b.1.selectionTag := by
  obtain ⟨log',next,⟨_,rfl,_⟩ | moved⟩ := ScopedSlot.iterated tied ok
  · exact same_transfer tied next wait still
  · cases moved with
    | handed fresh => rw [fresh] at wait; contradiction
    | stalled _ _ _ _ _ _ _ no | refused _ _ _ no | answered _ _ _ _ _ _ _ _ _ _ _ _ no =>
      rw [no.1] at still; contradiction

/-- From a real start, at any point of any turn: no ID is handed over twice, and the deliveries are
some of the handovers, in the same order. The log at this point has every ID that was handed over. -/
theorem counts {seen : List (Windows.Output μ ε)} {xs ys : List (Edge σ μ ε ρ lim)} {i : Input μ ρ}
    {a : State σ μ ε ρ lim} {n : Nat} {b : Batch σ μ ε ρ lim} (start : Tied k s [])
    (idle : s.awaiting = false) (run : Installation.Execution s seen xs t) (got : Admitted t i a)
    (more : Iterations n (Iteration.initialBatch a) ys b) :
    ((xs ++ ys).filterMap handed).Nodup ∧
    ((xs ++ ys).filterMap (delivered k)).Sublist ((xs ++ ys).filterMap handed) ∧
    ∃ log, Tied k b.1 log ∧ ∀ id ∈ (xs ++ ys).filterMap handed, ∃ x ∈ log, identity x.2 = id := by
  have first : Counted k s [] [] [] :=
    ⟨start,.slnil,.slnil,fun w => by rw [idle] at w; contradiction⟩
  obtain ⟨log',h⟩ := first.chain
    (Chain.iterations (b := Iteration.initialBatch a) ((Chain.execution run).input got) more)
  rw [List.nil_append,List.nil_append] at h
  exact ⟨h.known.nodup h.tied.once,h.sub,log',h.tied,fun id mem => List.mem_map.mp (h.known.subset mem)⟩

open Windows.Restricted.Scoped (pendingRead)
open ScopedTrail (Kept)

variable {entries : List (Windows.History.Entry σ μ ε ρ lim)}

private theorem Chain.kept {xs : List (Edge σ μ ε ρ lim)} (tied : Tied k s log) (h : Kept k s entries)
    (run : Chain s xs t) : (∃ log, Tied k t log) ∧ ∃ more, Kept k t (entries ++ more) := by
  induction run with
  | start => exact ⟨⟨log,tied⟩,[],by rwa [List.append_nil]⟩
  | input _ got ih =>
    obtain ⟨⟨log,tied⟩,more,kept⟩ := ih
    exact ⟨⟨log,ScopedSlot.admitted tied got⟩,more,ScopedTrail.admitted kept got⟩
  | done _ ok ih =>
    obtain ⟨⟨log,tied⟩,more,kept⟩ := ih
    obtain ⟨runtime,_⟩ := Installation.complete_presence ok
    exact ⟨⟨log,ScopedSlot.completed tied ok⟩,more,(Iteration.complete_bindings ok).trans kept.bindings,
      by rw [runtime]; exact kept.before,by rw [runtime]; exact kept.ran,
      by rw [Iteration.complete_monitor ok]; exact kept.attended⟩
  | step _ ok ih =>
    obtain ⟨⟨_,tied⟩,more,kept⟩ := ih
    obtain ⟨log,next,_⟩ := ScopedSlot.grows tied ok
    obtain ⟨again,kept,_⟩ := ScopedTrail.iterated tied kept ok
    exact ⟨⟨log,next⟩,more ++ again,by rw [← List.append_assoc]; exact kept⟩

/-- A read that is handed over is the one that the host has pending. -/
theorem handed_pending {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)} {serial : Nat}
    (tied : Tied k b.1 log) (ok : iteration b = .ok r) (read : handed (b,r) = some (.read serial)) :
    ∃ rt c deadline, b.1.runtime = some rt ∧ pendingRead rt = some (c,deadline) ∧ c.serial = serial ∧
      b.1.now-b.1.epoch ≤ deadline := by
  unfold handed at read
  split at read
  case isFalse => contradiction
  rename_i flip
  dsimp only at flip read
  obtain ⟨_,_,⟨_,_,still⟩ | moved⟩ := ScopedSlot.iterated tied ok
  · rw [still flip.2] at flip; exact nomatch flip.1
  cases moved with
  | stalled _ _ _ _ _ _ _ no | refused _ _ _ no | answered _ _ _ _ _ _ _ _ _ _ _ _ no =>
    rw [no.1] at flip; exact nomatch flip.2
  | @handed _ rt _ c held bound _ _ runtime _ _ opened prepared allowed _ sent =>
    rcases sent with ⟨_,_,id,_⟩ | ⟨no,_⟩
    · have kind := Option.some.inj (id.symm.trans read)
      obtain ⟨deadline,pending,time,_⟩ := allowed.read kind
      have less := held.prepare_narrows (b.1.now-b.1.epoch)
      rw [prepared,(Windows.Restricted.Scoped.pack_unpack opened).2] at less
      refine ⟨rt,c,deadline,runtime,less.pending _ pending,?_,time⟩
      unfold identity at kind
      split at kind <;> cases kind
      all_goals rfl
    · rw [no] at flip; exact nomatch flip.2

private theorem lost {xs ys : List (Edge σ μ ε ρ lim)} {b : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (tied : Tied k s []) (empty : Kept k s [])
    (run : Chain s (xs ++ (b,r) :: ys) t) (kind : b.1.granting)
    {held : Windows.Restricted.Scoped.Session k.profile σ μ ε ρ lim}
    {c : Clipboard.Permissions.Candidate} {serial : Nat}
    (found : b.1.runtime.bind (unpack? k.profile) = some held) (holds : held.Holds c)
    (read : identity c = .read serial) (no : ¬ held.Authorized (b.1.now-b.1.epoch) c) :
    handed (b,r) = none ∧ delivered k (b,r) = none ∧
    (held.retire (identity c)).machine.todo = [] ∧
    ScopedSlot.Onward k (held.retire (identity c)).pack r.value.1 ∧
    ∀ e ∈ ys, handed e ≠ some (.read serial) ∧ delivered k e ≠ some (.read serial) := by
  obtain ⟨before,ok,later⟩ := run.split rfl
  dsimp only at before ok later
  obtain ⟨⟨log,here⟩,entries,kept⟩ := before.kept tied empty
  rw [List.nil_append] at kept
  obtain ⟨rt,runtime,opened⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨out,call,_⟩ := iteration_grant kind ok
  obtain ⟨idle,todo,onward,e₀,next,prior⟩ :=
    ScopedTrail.denied kept (State.grant_ok call) runtime opened holds.1 no
  have quiet : handed (b,r) = none := by simp [handed,idle]
  have silent : delivered k (b,r) = none := by
    unfold delivered
    dsimp only
    split
    · rename_i id held' answer _ same opened' _
      split
      · rename_i all
        cases Option.some.inj (found.symm.trans opened')
        obtain ⟨c',same',_,held',found',holds',_⟩ := here.current all.2.1 runtime
        cases Option.some.inj (opened.symm.trans found')
        cases Option.some.inj (holds.1.symm.trans holds'.1)
        cases Option.some.inj (same.symm.trans same')
        have free : held.machine.busy = false := by
          cases busy : held.machine.busy with
          | false => rfl
          | true => rw [Windows.Restricted.Scoped.Session.complete_busy busy] at all; simp at all
        rw [Windows.Restricted.Scoped.Session.complete_revoked free holds.1 no] at all
        simp at all
      · rfl
    · rfl
  obtain ⟨log',after,_⟩ := ScopedSlot.grows here ok
  -- The host had this grant after an earlier budget, and it has none when the next one begins.
  obtain ⟨number,deadline,pending⟩ := holds.read read
  rw [(Windows.Restricted.Scoped.pack_unpack opened).2] at pending
  have past : ∃ x ∈ entries, ∃ d deadline, pendingRead x.result = some (d,deadline) ∧ d.serial = serial := by
    obtain ⟨_,trail,_⟩ := kept.ran rt runtime
    obtain ⟨_,_,entry,_,_,_,_,_,split,_,_,_,_,full,_⟩ := trail.asked.2 _ _ pending
    exact ⟨entry,by rw [split]; simp,c,deadline,full,number⟩
  have never (e) (mem : e ∈ ys) : handed e ≠ some (.read serial) := by
    intro again
    obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
    obtain ⟨between,call,_⟩ := later.split rfl
    obtain ⟨⟨_,there⟩,more,kept'⟩ := between.kept after next
    obtain ⟨rt',d,_,runtime',pending',same,_⟩ := handed_pending there call again
    obtain ⟨_,trail,_⟩ := kept'.ran rt' runtime'
    refine trail.gone (serial := serial) entries e₀ more (by simp) past (fun x _ left => ?_) d _ pending' same
    rw [prior] at left
    exact Windows.Restricted.Scoped.Session.retire_gone holds.1 read left
  refine ⟨quiet,silent,todo,onward,fun e mem => ⟨never e mem,fun gave => ?_⟩⟩
  -- After this step nothing is in progress, so whatever is delivered later is handed over later.
  have start : Counted k r.value.1 log' [] [] :=
    ⟨after,List.nil_sublist _,.slnil,fun w => by rw [idle] at w; contradiction⟩
  obtain ⟨_,done⟩ := start.chain later
  have sub := done.sub
  rw [List.nil_append,List.nil_append] at sub
  obtain ⟨x,at_,same⟩ := List.mem_filterMap.mp (sub.subset (List.mem_filterMap.mpr ⟨e,mem,gave⟩))
  exact never x at_ same

/-- Take a real run and one of its steps in the scoped branch. The slot has the read `c`, and its grant
does not authorize at this time. Then this step hands nothing over and delivers nothing, the application
goes on without the grant and without an input, and no later step has a transfer with this ID. -/
theorem denied {seen : List (Windows.Output μ ε)} {before more xs ys : List (Edge σ μ ε ρ lim)}
    {i : Input μ ρ} {a : State σ μ ε ρ lim} {n : Nat} {b last : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (start : Tied k s []) (empty : s.runtime = none)
    (deaf : s.monitor = none)
    (run : Installation.Execution s seen before t) (got : Admitted t i a)
    (steps : Iterations n (Iteration.initialBatch a) more last)
    (split : before ++ more = xs ++ (b,r) :: ys) (kind : b.1.granting)
    {held : Windows.Restricted.Scoped.Session k.profile σ μ ε ρ lim}
    {c : Clipboard.Permissions.Candidate} {serial : Nat}
    (found : b.1.runtime.bind (unpack? k.profile) = some held) (holds : held.Holds c)
    (read : identity c = .read serial) (no : ¬ held.Authorized (b.1.now-b.1.epoch) c) :
    handed (b,r) = none ∧ delivered k (b,r) = none ∧
    (held.retire (identity c)).machine.todo = [] ∧
    ScopedSlot.Onward k (held.retire (identity c)).pack r.value.1 ∧
    ∀ e ∈ ys, handed e ≠ some (.read serial) ∧ delivered k e ≠ some (.read serial) := by
  have all := Chain.iterations (b := Iteration.initialBatch a) ((Chain.execution run).input got) steps
  rw [split] at all
  exact lost start (.fresh start.bindings empty deaf) all kind
    found holds read no

/-- Before every step of a run the state is tied to a log. -/
theorem step_tied {seen : List (Windows.Output μ ε)} {before more xs ys : List (Edge σ μ ε ρ lim)}
    {i : Input μ ρ} {a : State σ μ ε ρ lim} {n : Nat} {b last : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (start : Tied k s [])
    (run : Installation.Execution s seen before t) (got : Admitted t i a)
    (steps : Iterations n (Iteration.initialBatch a) more last)
    (split : before ++ more = xs ++ (b,r) :: ys) : ∃ log, Tied k b.1 log ∧ iteration b = .ok r := by
  have all := Chain.iterations (b := Iteration.initialBatch a) ((Chain.execution run).input got) steps
  obtain ⟨before,ok,_⟩ := all.split split
  suffices ∃ log, Tied k b.1 log from this.elim fun log tied => ⟨log,tied,ok⟩
  clear ok all split steps got run
  dsimp only at before
  generalize b.1 = u at before
  induction before with
  | start => exact ⟨_,start⟩
  | input _ got ih => obtain ⟨log,tied⟩ := ih; exact ⟨log,ScopedSlot.admitted tied got⟩
  | done _ ok ih => obtain ⟨log,tied⟩ := ih; exact ⟨log,ScopedSlot.completed tied ok⟩
  | step _ ok ih =>
    obtain ⟨_,tied⟩ := ih
    obtain ⟨log,next,_⟩ := ScopedSlot.grows tied ok
    exact ⟨log,next⟩

end LeanGtk.X11.Multi.ScopedCount

/-! ## Reads of the other launches -/

namespace LeanGtk.X11.Multi.SlotTransfer
open Windows WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {profile : Option Restricted.Profile} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ}

/-- The step that hands a read to the wire in an ordinary or a class-only connection, for the command
`r` in the slot. `entries` is the history of the application from its real start. The window is live,
and the wire got one request for text under the current tag. With a profile its class is granted.

The paste of a text field comes from the paste key in that window, in one budget of the history, and
its ticket names that budget. A read of the program has no gesture. -/
def Read (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s t : State σ μ ε ρ lim) (entries : List (Windows.History.Entry σ μ ε ρ lim)) (o : Owner)
    (r : Commands.Receipt μ ε) : Prop :=
  ∃ settings, ∃ m : Machine σ μ ε ρ lim, ∃ wire next, s.runtime = some m ∧ s.session = some wire ∧
    t.session = some next ∧ Windows.History.Run profile p settings mode true m entries ∧
    m.clipboard = some (o,r) ∧ m.state.roster.live o = true ∧
    wire.submitSelection o s.selectionTag .clipboard (.read .utf8) = .ok next ∧
    (∀ cfg, profile = some cfg → ∃ cap, Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants) ∧
    ((∃ k, r.request = .clipboardRead k) ∨ ∃ ticket turn, r.request = .fieldPaste ticket ∧
      Windows.History.Pressed entries o ticket turn ∧
      ∀ other, Windows.History.Pressed entries o ticket other → other = turn)

/-- Every read that such a connection gives to the wire has all of this behind it. -/
theorem read {b : Batch σ μ ε ρ lim} {result : ForInStep (Batch σ μ ε ρ lim)} {before}
    {entries : List (Windows.History.Entry σ μ ε ρ lim)} {o : Owner} {r : Commands.Receipt μ ε}
    (callbacks : Callbacks profile p mode b.1)
    (prior : Installation.Recorded profile p mode before b.1.runtime entries) (ok : iteration b = .ok result)
    (fresh : b.1.awaiting = false) (began : result.value.1.awaiting = true)
    (observed : b.1.runtime.bind (·.clipboard) = some (o,r))
    (ask : (∃ ticket, r.request = .fieldPaste ticket) ∨ ∃ f, r.request = .clipboardRead f) :
    Read profile p mode b.1 result.value.1 entries o r := by
  obtain ⟨_,_,_,_,wire,m,o',r',w,settings,hit,session,_,_,run,grant⟩ :=
    multi_selection_history callbacks prior ok
      ⟨(SlotStart.branch ok fresh began).resolve_right prior.not_granting,began⟩
  rw [hit.slot.runtime,Option.bind_some,hit.slot.slot] at observed
  cases observed
  obtain ⟨_,command,checked,wired⟩ := hit.checked
  have read : command = .read .utf8 := by
    rcases checked.classified with ⟨payload,rfl,_⟩ | ⟨rfl,_⟩
    · obtain ⟨_,_,_,req,_⟩ := checked.write
      rcases ask with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [req] at eq <;> cases eq
    · rfl
  subst read
  refine ⟨settings,m,wire,w,hit.slot.runtime,hit.slot.session,session,run,hit.slot.slot,checked.live,
    wired,grant,?_⟩
  rcases ask with ⟨ticket,eq⟩ | read
  · obtain ⟨turn,pressed⟩ := run.pressed _ ticket (.inr ⟨_,hit.slot.slot,eq⟩)
    exact .inr ⟨ticket,turn,eq,pressed,fun _ other => other.unique pressed⟩
  · exact .inl read

end LeanGtk.X11.Multi.SlotTransfer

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
    (empty : initial.display.runtime = none) (deaf : initial.display.monitor = none) (reports : initial.out.outputs = #[])
    (tied : Tied k b.display log) (permitted : b.display.permitClaim f sample = true) :
    Traced k log initial b f sample := by
  obtain ⟨done,inputs,driven⟩ := path.driven
  obtain ⟨entries,kept,events⟩ := X11.Multi.ScopedTrail.turns start
    (entries := []) (.fresh start.bindings empty deaf)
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
  obtain ⟨settings,run,_⟩ := kept.ran rt runtime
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
    (entries := []) (.fresh start.bindings empty (X11.Multi.ScopedSlot.started_deaf ok shared paced latched))
    (driven.turns (X11.Multi.startScoped_reports ok))
  rw [List.nil_append] at kept
  obtain ⟨o,r,slot,names⟩ := (path.scoped_tracked start quiet none_).slot.names waiting session occupied
  obtain ⟨rt,runtime,full⟩ := Option.bind_eq_some_iff.mp slot
  obtain ⟨settings,run,_⟩ := kept.ran rt runtime
  refine ⟨entries,settings,rt,o,r,run,runtime,full,names,fun payload eq => ?_⟩
  obtain ⟨token,text,request,_,bytes⟩ := names.claim payload eq
  exact ⟨token,text,bytes,request,run.issued full request⟩

end LeanGtk.Driver.XHost.Batch

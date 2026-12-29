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

end LeanGtk.Driver.XHost.Batch

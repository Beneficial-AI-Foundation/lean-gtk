import LeanGtk.Backend.X11.ClaimHistory

/-! # Scoped clipboard transfers on a connection (Plan.md §4.11 C-1, C-5; review/PLAN.md §2)

A scoped launch gives every transfer its own grant. This file follows the grants from the connection
setup through every returning turn of the host, however often the clipboard slot is used again. The
log of a run has the wire tag and the grant of each transfer that was handed to the wire.

The class-only launch of `startRestricted` has the histories of `Windows.History`. A scoped launch
has other callbacks, so that its history is the one here. -/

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

end LeanGtk.X11.Multi.ScopedSlot

namespace LeanGtk.Driver.XHost.Batch

open X11.Multi (ClaimFrame)
open X11.Multi.ScopedSlot (Launch Log Tied)
open X11.Multi.ClaimSlot (Unclaimed Claimed)
open Windows.Restricted.Scoped (identity)
open Clipboard.Permissions (Candidate)

variable {β σ μ ε ρ : Type} {initial b next : Batch β σ μ ε ρ} {stop : Option Duration}
  {k : Launch σ μ ε ρ}

/-- The host changes the display only through turns of the backend, so that every state it reaches
has an exact log. -/
theorem Reached.tied (path : Reached stop initial b) (h : Tied k initial.display []) :
    ∃ log, Tied k b.display log := by
  induction path with
  | start => exact ⟨[],h⟩
  | more _ edge ih =>
    obtain ⟨log,tied⟩ := ih
    cases edge with
    | withdraw => exact ⟨log,tied⟩
    | @short _ _ _ _ ready _ write =>
      exact ⟨log,by rw [((retry write).2.2 ready).1]; exact tied⟩
    | step _ write _ _ go =>
      obtain ⟨_,_,_,_,step⟩ := advanced write go
      obtain ⟨log',tied,_⟩ := X11.Multi.ScopedSlot.stepped tied step
      exact ⟨log',tied⟩

/-- The same invariant as for the other launches: a claim in the batch names the slot. -/
theorem Reached.scoped_slot (path : Reached stop initial b) (h : Tied k initial.display [])
    (quiet : Unclaimed initial.display initial.out) (wire : initial.display.session = none) :
    X11.Multi.ClaimSlot.Slotted b.display ∧ ∀ f, b.out.claim = some f → Claimed b.display b.out f := by
  have idle : initial.display.awaiting = false := by
    cases live : initial.display.runtime with
    | none => exact (h.before live).2.1
    | some m =>
      by_cases wait : initial.display.awaiting = true
      · obtain ⟨_,_,mem,_⟩ := h.current wait live
        contradiction
      · simpa using wait
  have base : Tracked stop initial initial :=
    ⟨h.bindings.retaining,X11.Multi.ClaimSlot.slotted_start wire idle quiet,
      fun f eq => by rw [quiet.claim] at eq; contradiction,
      fun f eq => by rw [quiet.claim] at eq; contradiction,
      fun n eq => by rw [quiet.withdrawn] at eq; contradiction⟩
  have all := path.tracked_from base
  exact ⟨all.slot,all.claim⟩

/-- A permitted first byte of a claim belongs to the current grant. It is a write of exactly these
bytes under the token of the gesture, its window is live, and at this sample the activation ledger
of that window still accepts the token. -/
theorem Reached.scoped_claim {f : ClaimFrame} {sample : Instant} (path : Reached stop initial b)
    (h : Tied k initial.display []) (permitted : b.display.permitClaim f sample = true) :
    ∃ log c token wire rt payload w, Tied k b.display log ∧ (b.display.selectionTag,c) ∈ log ∧
      b.display.transfer? = some (identity c) ∧ c.operation = .write token payload.bytes ∧
      b.display.session = some wire ∧ b.display.runtime = some rt ∧
      Windows.Restricted.Scoped.Submitted k.profile rt c ∧
      wire.selections.claim? f.serial = some (c.target.window,b.display.selectionTag,payload) ∧
      rt.state.roster.live c.target.window = true ∧
      rt.state.windows[c.target.window]? = some w ∧
      (w.host.route.activation.tick .default (max b.display.now sample - b.display.epoch)).accepts
        .default token = true := by
  obtain ⟨log,tied⟩ := path.tied h
  obtain ⟨wire,rt,o,r,payload,token,text,w,session,runtime,waiting,claim,slot,request,bytes,live,
    stored,accepted⟩ := X11.Multi.State.permitClaim_checked permitted
  obtain ⟨c,same,entry,sub⟩ := tied.current waiting runtime
  obtain ⟨held,opened,⟨_,r',has,fits⟩,_⟩ := id sub
  rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at has
  cases Option.some.inj (slot.symm.trans has)
  refine ⟨log,c,token,wire,rt,payload,w,tied,entry,same,?_,session,runtime,sub,claim,live,stored,accepted⟩
  cases op : c.operation with
  | write act sent =>
    obtain ⟨_,rfl,eq⟩ := Windows.Restricted.Scoped.matches_write op fits
    cases request
    rw [eq,bytes]
  | field | application =>
    simp only [Windows.Restricted.Scoped.matchesSlot,op] at fits
    split at fits <;> simp_all

end LeanGtk.Driver.XHost.Batch

import LeanGtk.Backend.X11.SourceHistory

/-! # Claims of the clipboard on the display socket (Plan.md §4.11 C-0, C-1; review/PLAN.md §3c)

From an initialized connection, through all returning turns of the host: a batch with a claim ends
with the request of the command in the clipboard slot. Its first byte leaves only with an approved
sample, the rest of the frame goes out without a change, and a denied frame is replaced.

The result is about what the host asks of its write operation and the count that this returns. The
native send and the server are outside of it. -/

namespace LeanGtk.Driver.XHost.Batch

open X11.Multi (ClaimFrame)
open X11.Multi.ClaimSlot (Slotted Retaining Claimed)
open LeanGtk.Driver.Posix

variable {β σ μ ε ρ : Type} {initial b next : Batch β σ μ ε ρ} {stop : Option Duration}

/-- The batch was in the same transfer, just before the first byte of its claim. -/
structure Begins (stop : Option Duration) (initial b start : Batch β σ μ ε ρ) (f : ClaimFrame) :
    Prop where
  reached : Reached stop initial start
  display : start.display = b.display
  out : start.out = b.out
  cursor : start.loop.off = f.offset

/-- What holds after every returning turn. -/
structure Tracked (stop : Option Duration) (initial b : Batch β σ μ ε ρ) : Prop where
  keep : Retaining b.display
  slot : Slotted b.display
  /-- A claim is the end of the batch and names the slot. -/
  claim : ∀ f, b.out.claim = some f → Claimed b.display b.out f
  /-- Bytes of the claim were sent, so its first byte had an approved sample. -/
  started : ∀ f, b.out.claim = some f → f.offset < b.loop.off →
    ∃ start, Begins stop initial b start f ∧ ∃ sample count, 0 < count ∧
      start.display.permitClaim f sample = true ∧ f.offset + count ≤ b.loop.off
  /-- A withdrawal comes from a denied sample at the first byte. -/
  withdrawn : ∀ serial, b.out.withdrawn = some serial →
    ∃ start f sample, Reached stop initial start ∧ start.out.claim = some f ∧ f.serial = serial ∧
      start.loop.off = f.offset ∧ Claimed start.display start.out f ∧
      start.display.permitClaim f sample = false ∧
      b.display = start.display ∧ b.out = start.out.withdraw f

/-- A report at the first byte has an approved sample, whatever its count. -/
theorem report_start {f : ClaimFrame} (start : b.loop.off = f.offset)
    (r : WriteReport (b.packet f) (b.loop.off-f.offset) (b.display.permitClaim f)) :
    ∃ t, r.sample = some t ∧ b.display.permitClaim f t = true := by
  have proof := r.checked
  cases found : r.sample with
  | none => rw [found] at proof; exact absurd proof (by simp only []; omega)
  | some t => rw [found] at proof; exact ⟨t,rfl,proof.2⟩

/-- No accepted count crosses the first byte of a claim without its report. -/
theorem Wrote.guarded {n : Nat} {f : ClaimFrame} (wrote : b.Wrote n) (mark : b.out.claim = some f)
    (inside : b.loop.off < b.out.display.size) :
    b.loop.off + n ≤ f.offset ∧ b.loop.off < f.offset ∨
    f.offset ≤ b.loop.off ∧ ∃ r : WriteReport (b.packet f) (b.loop.off-f.offset)
      (b.display.permitClaim f), r.count = n := by
  cases wrote with
  | done all => omega
  | plain none => rw [mark] at none; contradiction
  | before same outside stop =>
    cases Option.some.inj (mark.symm.trans same)
    exact .inl ⟨stop,outside⟩
  | claim same within r =>
    cases Option.some.inj (mark.symm.trans same)
    exact .inr ⟨within,r,rfl⟩

private theorem Tracked.more (h : Tracked stop initial b) (path : Reached stop initial b)
    (edge : Returned stop b next) : Tracked stop initial next := by
  cases edge with
  | @withdraw f sample mark inside start denied =>
    refine ⟨h.keep,h.slot,(fun _ eq => nomatch eq),(fun _ eq => nomatch eq),?_⟩
    intro serial eq
    exact ⟨b,f,sample,path,mark,Option.some.inj eq,start,h.claim f mark,denied,rfl,rfl⟩
  | @short n time sent keep ready wrote write exchange =>
    obtain ⟨display,out,cursor,short⟩ := (retry write).2.2 ready
    refine ⟨by rw [display]; exact h.keep,by rw [display]; exact h.slot,?_,?_,?_⟩
    · rw [display,out]; exact h.claim
    · intro f mark began
      rw [out] at mark
      rw [cursor] at began ⊢
      rcases wrote.guarded mark (by omega) with ⟨before,_⟩ | ⟨within,r,rfl⟩
      · omega
      by_cases first : b.loop.off = f.offset
      · obtain ⟨t,_,permitted⟩ := report_start first r
        exact ⟨b,⟨path,display.symm,out.symm,first⟩,t,r.count,by omega,permitted,by omega⟩
      · obtain ⟨start,same,t,count,some,permitted,le⟩ := h.started f mark (by omega)
        exact ⟨start,⟨same.reached,same.display.trans display.symm,same.out.trans out.symm,
          same.cursor⟩,t,count,some,permitted,by omega⟩
    · intro serial eq
      rw [out] at eq
      obtain ⟨start,f,t,reached,mark,same,first,claimed,denied,shown,sent⟩ := h.withdrawn serial eq
      exact ⟨start,f,t,reached,mark,same,first,claimed,denied,display.trans shown,out.trans sent⟩
  | step wrote write stable exchange go =>
    obtain ⟨_,_,_,cursor,step⟩ := advanced write go
    obtain ⟨keep,slot,claim⟩ := X11.Multi.ClaimSlot.stepped h.keep h.slot step
    refine ⟨keep,slot,claim,fun f _ began => ?_,fun serial eq => ?_⟩
    · rw [cursor] at began; exact absurd began (Nat.not_lt_zero _)
    · rw [X11.Multi.ClaimSlot.step_withdrawn step] at eq; contradiction

/-- Every run keeps it, whatever launch the callbacks belong to. -/
theorem Reached.tracked_from (path : Reached stop initial b) (base : Tracked stop initial initial) :
    Tracked stop initial b := by
  induction path with
  | start => exact base
  | more path edge ih => exact ih.more path edge

/-- An initialized connection keeps every part of the invariant. -/
theorem Reached.tracked {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : X11.Backend.Config μ .default} {mode : Runtime.Mode μ} {now : Instant} {ime : Bool}
    (path : Reached stop initial b)
    (start : X11.Multi.Discovering profile p cfg mode now ime initial.display initial.out)
    (quiet : X11.Multi.ClaimSlot.Unclaimed initial.display initial.out) : Tracked stop initial b := by
  exact path.tracked_from ⟨X11.Multi.ClaimSlot.retaining start.callbacks,
    X11.Multi.ClaimSlot.slotted_start start.wire start.idle quiet,
    fun f eq => by rw [quiet.claim] at eq; contradiction,
    fun f eq => by rw [quiet.claim] at eq; contradiction,
    fun n eq => by rw [quiet.withdrawn] at eq; contradiction⟩

/-! ## The approval of one sample -/

open Windows.History X11.Multi.SlotTransfer

/-- At this sample the window that asked is live and a validated gesture of that window authorizes
this very text. Both the origin of the command and the gesture are in the real history. After the
deadline of that gesture no sample permits this frame. -/
def Approved (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (initial b : Batch β σ μ ε ρ) (f : ClaimFrame) (sample : Instant) :
    Prop :=
  ∃ seen xs entries settings wire rt o r token text payload ledger issued,
    X11.Multi.Iteration.Path profile p mode initial.display seen xs b.display (some settings) entries ∧
    Run profile p settings mode true rt entries ∧
    b.display.session = some wire ∧ b.display.runtime = some rt ∧ b.display.awaiting = true ∧
    rt.clipboard = some (o,r) ∧ WriteOrigin profile p settings mode entries o r token text ∧
    wire.selections.claim? f.serial = some (o,b.display.selectionTag,payload) ∧
    payload.bytes = Utf8.encode text ∧ rt.state.roster.live o = true ∧
    ValidatedMint profile mode p settings true entries o token issued ∧
    ledger? rt o = some ledger ∧ issued ≤ ledger.now ∧
    max ledger.now (max b.display.now sample - b.display.epoch) ≤
      issued + Limits.default.activationWindow ∧
    ∀ later, issued + Limits.default.activationWindow < later - b.display.epoch →
      b.display.permitClaim f later = false

/-- A permitted sample on an initialized connection has the whole approval behind it. -/
theorem Reached.approved {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : X11.Backend.Config μ .default} {mode : Runtime.Mode μ} {now : Instant} {ime : Bool}
    {f : ClaimFrame} {sample : Instant} (path : Reached stop initial b)
    (start : X11.Multi.Discovering profile p cfg mode now ime initial.display initial.out)
    (permitted : b.display.permitClaim f sample = true) :
    Approved profile p mode initial b f sample := by
  obtain ⟨_,_,driven⟩ := path.driven
  obtain ⟨xs,after,entries,history⟩ := driven.history start
  obtain ⟨wire,rt,o,r,payload,token,text,w,session,runtime,waiting,claim,slot,request,bytes,live,
    stored,accepted⟩ := X11.Multi.State.permitClaim_checked permitted
  obtain ⟨settings,rfl,run⟩ := X11.Multi.RuntimeBudget.recorded_run history.history runtime
  obtain ⟨_,same,origin⟩ := write_origin run slot request
  cases same
  have ledger : ledger? rt o = some w.host.route.activation := by simp only [ledger?,stored,Option.map_some]
  obtain ⟨issued,mint,early,late⟩ := checked_mint run ledger accepted
  refine ⟨_,xs,entries,settings,wire,rt,o,r,token,text,payload,_,issued,history,run,session,runtime,
    waiting,slot,origin,claim,bytes,live,mint,ledger,early,late,?_⟩
  intro later expired
  refine Bool.eq_false_iff.mpr fun again => ?_
  obtain ⟨_,rt',o',r',_,token',text',w',_,runtime',_,_,slot',request',_,_,stored',accepted'⟩ :=
    X11.Multi.State.permitClaim_checked again
  cases Option.some.inj (runtime.symm.trans runtime')
  cases Option.some.inj (slot.symm.trans slot')
  have token : token = token' := by
    have same := request.symm.trans request'
    cases same; rfl
  subst token
  cases Option.some.inj (stored.symm.trans stored')
  obtain ⟨_,again,_,bound⟩ := checked_mint run ledger accepted'
  rw [← mint.mint.same_time again.mint] at bound
  have upper := Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_right b.display.now later) _)
    (Nat.le_trans (Nat.le_max_right _ _) bound)
  exact absurd expired (Nat.not_lt.mpr upper)

/-- From the submission to its result, the command on the wire is the one in the slot of the
application. This includes the wait for a timestamp and for the answer of the server. -/
theorem Reached.names {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : X11.Backend.Config μ .default} {mode : Runtime.Mode μ} {now : Instant} {ime : Bool}
    (path : Reached stop initial b)
    (start : X11.Multi.Discovering profile p cfg mode now ime initial.display initial.out)
    (quiet : X11.Multi.ClaimSlot.Unclaimed initial.display initial.out)
    (waiting : b.display.awaiting = true) {wire : X11.MultiSession.State .default} {x}
    (session : b.display.session = some wire) (occupied : wire.selections.occupant? = some x) :
    ∃ seen xs entries settings rt o r,
      X11.Multi.Iteration.Path profile p mode initial.display seen xs b.display (some settings) entries ∧
      Run profile p settings mode true rt entries ∧ b.display.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ X11.Multi.ClaimSlot.Names o r b.display.selectionTag x ∧
      ∀ payload, x.2.2.2 = some payload → ∃ token text, payload.bytes = Utf8.encode text ∧
        WriteOrigin profile p settings mode entries o r token text := by
  obtain ⟨_,_,driven⟩ := path.driven
  obtain ⟨xs,after,entries,history⟩ := driven.history start
  obtain ⟨o,r,slot,names⟩ := (path.tracked start quiet).slot.names waiting session occupied
  obtain ⟨rt,runtime,full⟩ := Option.bind_eq_some_iff.mp slot
  obtain ⟨settings,rfl,run⟩ := X11.Multi.RuntimeBudget.recorded_run history.history runtime
  refine ⟨_,xs,entries,settings,rt,o,r,history,run,runtime,full,names,fun payload eq => ?_⟩
  obtain ⟨token,text,request,_,bytes⟩ := names.claim payload eq
  obtain ⟨_,same,origin⟩ := write_origin run full request
  cases same
  exact ⟨token,text,bytes,origin⟩

/-! ## The bytes before a claim, and requests without a mark -/

/-- Before a claim the writer without a check gets a copy of bytes that end at the first byte of the
claim, or earlier. Whatever it does with them and whatever it counts, the claim is not among them. -/
theorem displayCall_before {m : Type → Type} [Monad m] {φ τ : Type} {f : ClaimFrame}
    {out : X11.Multi.Output μ ε} {off : Nat} (mark : out.claim = some f) (outside : off < f.offset)
    (inside : off < out.display.size) : ∃ stop, off < stop ∧ stop ≤ f.offset ∧
      ∀ (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ)),
        displayCall ops socket memory out off =
          offered ops socket memory (out.display.extract off stop) 0 (out.piece off).2 := by
  obtain ⟨stop,more,le,same⟩ := X11.Multi.Output.offer_before mark outside inside
  exact ⟨stop,more,le,fun _ _ _ => by simp only [displayCall,same]⟩

/-- Every batch after the setup asks for a selection at its mark or nowhere. -/
theorem Reached.only_claim (path : Reached stop initial b) (base : Tracked stop initial initial)
    (quiet : initial.out.claim = none) : b.out = initial.out ∨ b.out.OnlyClaim := by
  induction path with
  | start => exact .inl rfl
  | @more b next path edge ih =>
    have h := path.tracked_from base
    cases edge with
    | @withdraw f sample mark inside start denied =>
      rcases ih with same | only
      · rw [same,quiet] at mark; contradiction
      · exact .inr ((h.claim f mark).withdrawn_only mark only).2
    | @short n time sent keep ready wrote write exchange =>
      rw [((retry write).2.2 ready).2.1]
      exact ih
    | step wrote write stable exchange go =>
      obtain ⟨_,_,_,_,step⟩ := advanced write go
      exact .inr (X11.Multi.ClaimSlot.step_only h.keep h.slot step)

end LeanGtk.Driver.XHost.Batch

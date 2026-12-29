import LeanGtk.Backend.X11.Host
import LeanGtk.Backend.X11.ServiceHistory

/-! # Display batches in the X11 host (review/PLAN.md §3c)

The transfer and its continuations are those executed by `XHost.turn`.
We quantify over exchange results, clocks and write counts. This covers
every successful return through these branches without assuming laws of
an arbitrary IO interpreter. It does not establish the behaviour of the
service during exchange, the socket, or an implementation of `Ops.drive`.
-/

namespace LeanGtk.Driver.XHost.Batch

variable {β σ μ ε ρ : Type} {b next : Batch β σ μ ε ρ}
  {sent ready : Loop.State β σ μ ε ρ} {n : Nat} {stop : Option Duration}
  {time clock : Instant} {err : Error}
  {keep : Loop.State β σ μ ε ρ → Batch β σ μ ε ρ}
  {reports : List (Windows.Output μ ε)}
  {finish : Sum UInt32 (Loop.State β σ μ ε ρ → Instant → Result (Batch β σ μ ε ρ))}

theorem write_error :
    b.write n stop time = .error err ↔
      b.loop.sent b.out n stop time b.display.critical = .error err := by
  simp only [write,bind,Except.bind,pure,Except.pure]
  split <;> simp_all only [Except.error.injEq,reduceCtorEq]
  split <;> simp

/-- The retry continuation preserves the exact display, output and
advanced cursor, even if an exchange has processed unrelated work. -/
theorem retry_iff :
    b.write n stop time = .ok (.retry sent keep) ↔
      b.loop.sent b.out n stop time b.display.critical = .ok sent ∧
      sent.off < b.out.display.size ∧
      keep = fun s => {b with loop := {s with off := sent.off}} := by
  cases check : b.loop.sent b.out n stop time b.display.critical with
  | error => simp [write,check,bind,Except.bind]
  | ok s =>
    by_cases short : s.off < b.out.display.size
    · simp [write,check,bind,Except.bind,pure,Except.pure,short]
      grind
    · simp [write,check,bind,Except.bind,pure,Except.pure,short]
      grind

theorem retry (ok : b.write n stop time = .ok (.retry sent keep)) :
    sent.service = b.loop.service ∧ sent.notices = b.loop.notices ∧
      ∀ s, (keep s).display = b.display ∧ (keep s).out = b.out ∧
        (keep s).loop.off = b.loop.off + n ∧ (keep s).loop.off < b.out.display.size := by
  obtain ⟨check,short,rfl⟩ := retry_iff.mp ok
  obtain ⟨off,_,unchanged⟩ := Loop.State.sent_service check
  rw [ite_eq_left (.inl (off ▸ short))] at unchanged
  exact ⟨unchanged.1,unchanged.2,fun _ => ⟨rfl,rfl,off,short⟩⟩

/-- The entire output array is passed to command processing once the
last byte has been accepted. Only a nonterminal batch offers a step. -/
theorem complete_iff :
    b.write n stop time = .ok (.complete sent reports finish) ↔
      b.loop.sent b.out n stop time b.display.critical = .ok sent ∧
      sent.off = b.out.display.size ∧ reports = b.out.outputs.toList ∧
      finish = (match b.out.exit with
        | some code => .inl code
        | none => .inr b.advance) := by
  cases check : b.loop.sent b.out n stop time b.display.critical with
  | error => simp [write,check,bind,Except.bind]
  | ok s =>
    have bound := (Loop.State.sent_service check).2.1
    by_cases short : s.off < b.out.display.size
    · simp [write,check,bind,Except.bind,pure,Except.pure,short]
      grind
    · simp [write,check,bind,Except.bind,pure,Except.pure,short]
      grind

theorem complete_queue (ok : b.write n stop time = .ok (.complete sent reports finish)) :
    b.loop.off + n = b.out.display.size ∧
    sent.service.map (·.queue.toList) = b.loop.service.map fun service =>
      service.queue.toList ++ if b.display.critical then [] else service.hooks.selected reports := by
  obtain ⟨check,size,rfl,_⟩ := complete_iff.mp ok
  have eq := (Loop.State.sent_service check).1.symm.trans size
  exact ⟨eq,by simpa only [eq,Nat.lt_irrefl,false_or] using Loop.State.sent_queue check⟩

/-- No successful write premise is needed for an ordinary empty display
batch. Its reports can be nonempty and are still collected. -/
theorem zero (initial : b.loop.off = 0) (empty : b.out.display.size = 0)
    (ordinary : b.display.critical = false) (stop : Option Duration) (time : Instant) :
    ∃ sent finish, b.write 0 stop time = .ok (.complete sent b.out.outputs.toList finish) ∧
      sent.service.map (·.queue.toList) = b.loop.service.map fun service =>
        service.queue.toList ++ service.hooks.selected b.out.outputs.toList := by
  have check : ∃ sent, b.loop.sent b.out 0 stop time b.display.critical = .ok sent := by
    simp [Loop.State.sent,ordinary,initial,empty,pure,Except.pure]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨sent,ok⟩ := check
  have done := complete_iff.mpr ⟨ok,by rw [(Loop.State.sent_service ok).1,initial,empty],rfl,rfl⟩
  exact ⟨_,_,done,by simpa [ordinary] using (complete_queue done).2⟩

variable {advanceTo : Loop.State β σ μ ε ρ → Instant → Result (Batch β σ μ ε ρ)}
  {code : UInt32}

theorem exit (ok : b.write n stop time = .ok (.complete sent reports (.inl code))) :
    b.out.exit = some code ∧ reports = b.out.outputs.toList := by
  obtain ⟨_,_,rfl,eq⟩ := complete_iff.mp ok
  split at eq <;> cases eq
  exact ⟨by assumption,rfl⟩

theorem continuation (ok : b.write n stop time = .ok (.complete sent reports (.inr advanceTo))) :
    b.out.exit = none ∧ reports = b.out.outputs.toList ∧ advanceTo = b.advance := by
  obtain ⟨_,_,rfl,eq⟩ := complete_iff.mp ok
  split at eq <;> cases eq
  exact ⟨by assumption,rfl,rfl⟩

theorem advance_error (ok : b.write n stop time = .ok (.complete sent reports (.inr advanceTo))) :
    advanceTo ready clock = .error err ↔
      X11.Multi.step b.display (ready.next b.display b.out clock).2 = .error err := by
  rw [(continuation ok).2.2]
  simp only [advance,bind,Except.bind,pure,Except.pure]
  split <;> simp_all

/-- A successful continuation installs the exact result of the chosen
input, with a fresh cursor. Output values need not differ across steps. -/
theorem advanced (ok : b.write n stop time = .ok (.complete sent reports (.inr advanceTo)))
    (go : advanceTo ready clock = .ok next) :
    b.out.exit = none ∧ reports = b.out.outputs.toList ∧
    next.loop = (ready.next b.display b.out clock).1 ∧ next.loop.off = 0 ∧
    X11.Multi.step b.display (ready.next b.display b.out clock).2 = .ok (next.display,next.out) := by
  obtain ⟨live,same,rfl⟩ := continuation ok
  simp only [advance,bind,Except.bind,pure,Except.pure] at go
  split at go <;> try contradiction
  rename_i step
  cases go
  exact ⟨live,same,rfl,Loop.State.next_off ..,step⟩

/-- Prefix of returning driver turns, indexed by the ordered batches
completed and the inputs used for subsequent steps. The pending output
is separate. Neither an exit nor an error returns a successor batch.
Exchanges are arbitrary here so this relation proves no queue provenance
beyond the individual collection in `complete_queue`. -/
inductive Driven (initial : Batch β σ μ ε ρ) :
    List (X11.Multi.Output μ ε) → List (X11.Multi.Input μ ρ) → Batch β σ μ ε ρ → Prop where
  | start : Driven initial [] [] initial
  | short {done inputs b n stop time sent keep : _} (ready : Loop.State β σ μ ε ρ)
      (prior : Driven initial done inputs b)
      (ok : b.write n stop time = .ok (.retry sent keep)) :
      Driven initial done inputs (keep ready)
  | step {done inputs b n stop time sent reports advanceTo ready clock next : _}
      (prior : Driven initial done inputs b)
      (ok : b.write n stop time = .ok (.complete sent reports (.inr advanceTo)))
      (go : advanceTo ready clock = .ok next) :
      Driven initial (done ++ [b.out]) (inputs ++ [(ready.next b.display b.out clock).2]) next

variable {initial : Batch β σ μ ε ρ} {done : List (X11.Multi.Output μ ε)}
  {inputs : List (X11.Multi.Input μ ρ)}

/-- A retry retains the uncompleted occurrence. Every completed
occurrence on a returning path corresponds to exactly one step, even
with repeated or empty outputs. -/
theorem Driven.count (path : Driven initial done inputs b) :
    done.length = inputs.length ∧ ∀ out ∈ done, out.exit = none := by
  induction path with
  | start => simp
  | short _ _ _ ih => exact ih
  | step _ ok _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro out mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih.2 out earlier
    obtain rfl := List.mem_singleton.mp last
    exact (continuation ok).1

theorem Driven.cursor (path : Driven initial done inputs b) (fresh : initial.loop.off = 0) :
    b.loop.off = 0 ∨ b.loop.off < b.out.display.size := by
  cases path with
  | start => exact .inl fresh
  | short ready _ ok =>
    obtain ⟨_,out,_,lt⟩ := (retry ok).2.2 ready
    exact .inr (by rw [out]; exact lt)
  | step _ ok go => exact .inl (advanced ok go).2.2.2.1

theorem Driven.terminal (path : Driven initial done inputs b)
    (ok : b.write n stop time = .ok (.complete sent reports (.inl code))) :
    (done ++ [b.out]).length = inputs.length + 1 ∧
      (done.filterMap (·.exit) ++ [b.out].filterMap (·.exit)) = [code] := by
  obtain ⟨len,quiet⟩ := path.count
  have none : done.filterMap (·.exit) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v mem
    obtain ⟨o,inDone,eq⟩ := List.mem_filterMap.mp mem
    rw [quiet o inDone] at eq
    contradiction
  simp [len,none,(exit ok).1]

/-- Include the current pending output once in the application history.
It is already produced but has yet to be collected by `State.sent`. -/
theorem Driven.turns (path : Driven initial done inputs b) (empty : initial.out.outputs = #[]) :
    X11.Multi.Turns initial.display
      ((done ++ [b.out]).flatMap (·.outputs.toList)) b.display := by
  induction path with
  | start => simpa [empty] using X11.Multi.Turns.refl initial.display
  | short ready _ ok ih =>
    obtain ⟨x,out,_⟩ := (retry ok).2.2 ready
    rwa [x,out]
  | step _ ok go ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact .step ih (advanced ok go).2.2.2.2

open X11.Multi

/-- The actual initialized display has a history with all completed
reports in order followed by exactly the pending report list. The host
switches and startup branches are covered by `Opened.host`. -/
theorem Driven.history {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : X11.Backend.Config μ .default} {mode : Runtime.Mode μ} {now : Instant} {ime : Bool}
    (path : Driven initial done inputs b)
    (start : Discovering profile p cfg mode now ime initial.display initial.out) :
    ∃ xs after entries, Iteration.Path profile p mode initial.display
      (done.flatMap (·.outputs.toList) ++ b.out.outputs.toList) xs b.display after entries := by
  have turns := path.turns start.reports
  rw [List.flatMap_append,List.flatMap_singleton] at turns
  exact Iteration.multi_run_history start turns

end LeanGtk.Driver.XHost.Batch

import LeanGtk.App.NativePastes
import LeanGtk.Backend.Win.TransferHistory

/-! # The presented view on Win32 (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.11 C-1, review/PLAN.md §6)

Every initialized run of the Win32 loop is a run of `Runtime.Native`. So the claims about the presented view,
the monitor of protected actions and the holder of the pointer hold here as on X11.

One thing is special: a new density comes as one resize, with the new scale on both sides
(`Stages.resize`), and the saved one comes back if the view cannot be shown (`Stores.back`). A pointer event is
one record and one budget. The loop skips no records, and it reports no loss of a pointing device. -/

namespace LeanGtk.Win.Backend.History

open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {epoch : Instant} {bytes : ByteArray} {ops : List (Operation μ ρ)}
  {r : State σ μ ε ρ lim × Output μ ε} {entries : List (Runtime.History.Entry σ μ ε ρ lim)}
  {last : HostOutput μ ε}

/-- An entry of this driver as one of `Runtime.Native`. Win32 never skips samples. -/
def native (x : Runtime.History.Entry σ μ ε ρ lim) : Runtime.Native.Entry σ μ ε ρ lim :=
  {prior := x.prior,feed := .input x.input,commands := x.commands,result := x.result,output := x.output}

/-- The scale that the backend keeps for the case that the staged view cannot be shown. -/
def held (s : State σ μ ε ρ lim) : Option Scale := (kept s).map (·.1.scale)

/-- Every recorded run of the backend is a run of `Runtime.Native` from the program's initializer and the
policy of this configuration. The saved scale is the one of the last shown view. -/
theorem Recorded.native (run : Recorded p cfg mode epoch bytes ops r entries last) :
    ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) (entries.map History.native) := by
  suffices h : ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) (entries.map History.native) ∧
      ((kept r.1).isSome = true → Runtime.continuation (ρ := Unit) r.1.runtime last ≠ none) by
    obtain ⟨rc,host,native,_⟩ := h
    exact ⟨rc,host,native⟩
  induction run with
  | @start config decoder r out ok geometry _ first ready =>
    obtain ⟨_,_,_,_,_,_,_,clean,commit,_⟩ := launch ok
    have saved : kept r.1 = none := by
      have h := commit.restored
      rw [clean.kept,Runtime.Native.restore_none] at h
      exact congrArg Prod.snd h
    obtain ⟨_,_,_,_,_,config_⟩ := geometry
    refine ⟨config,by rw [config_],?_,by rw [saved]; exact nofun⟩
    unfold held
    rw [saved,List.map_singleton]
    exact .start rfl rfl rfl rfl (first.actual (List.mem_singleton.mpr rfl)) (.refl _) (.plain ⟨rfl,rfl⟩)
  | @next ops previous entries last op r entry prior edge ready ih =>
    obtain ⟨rc,host,native,idle⟩ := ih
    obtain ⟨b,admitted,same,commit,_⟩ := edge.staged
    obtain ⟨between,stages,plain⟩ := admitted.changes prior.ready.stored idle
    obtain ⟨after,stores,more⟩ := Runtime.Native.restore_stores (kept b) entry.result entry.output
    rw [← commit.restored] at after stores more
    refine ⟨rc,host,?_,more⟩
    rw [List.map_append,List.map_singleton]
    exact native.step (by rw [History.native,same]; exact between) (by rw [History.native,same]; exact stages)
      (fun value no => plain value (Runtime.Native.Feed.input.inj no)) edge.call after stores

end LeanGtk.Win.Backend.History

namespace LeanGtk.Win.Loop
open LeanGtk.Backend
open Backend.History Runtime.Native Loop.Transfer

variable {σ μ ε ρ τ ω : Type} {lim : Limits} {p : Program σ μ ε ρ} {settings : Config μ lim}
  {mode : Runtime.Mode μ} {driver : Ops (EStateM Error ω) μ ε ρ τ} {initial w : ω}
  {past : List (Option Attempt)} {s n : State σ μ ε ρ τ lim}

/-- What an operation has to do with the time of input. The input is a record of the window. -/
def tick : Operation μ ρ → Tick
  | .step (.clock now) => .time now
  | .step (.display _) => .input
  | _ => .aside

private theorem tick_aside {op : Operation μ ρ} (time : ∀ now, op ≠ .step (.clock now))
    (record : ∀ b, op ≠ .step (.display b)) : tick op = .aside := by
  unfold tick
  split
  · exact (time _ rfl).elim
  · exact (record _ rfl).elim
  · rfl

/-- The recorded run of the backend that a state of the loop has. Its operations are timely. -/
private inductive Read (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) : Prop where
  | waiting : s.session? = none → s.reading = none →
      s.Launches p settings mode → Read p settings mode s
  | running {look epoch bytes ops session entries last} : s.session? = some session →
      Recorded p (config settings look) mode epoch bytes ops session entries last →
      Timed tick ops (s.reading ≠ none) s.time → Read p settings mode s

private theorem Read.turn (h : Read p settings mode s) (later : s.time ≤ n.time) (turn : Timing s n) :
    Read p settings mode n := by
  have was (kept : n.reading = s.reading ∨ n.reading = none) (has : n.reading ≠ none) : s.reading ≠ none := by
    rcases kept with same | none
    · rw [← same]; exact has
    · exact (has none).elim
  cases h with
  | waiting absent free launch =>
    cases turn with
    | still session same kept =>
      exact .waiting (session.trans absent) (kept.trans free) (launch.keep same)
    | launch _ ok found none =>
      obtain ⟨_,_,run⟩ := (Execution.start (launch.start ok)).record
      exact .running found run ⟨.nil _,fun has => (has none).elim⟩
    | other found | clock found | display found => rw [absent] at found; cases found
  | running installed run timed =>
    have extend {b o op session} (found : s.session? = some (b,o)) (ok : Operation.run b op = .ok session) :=
      run.extend (op := op) (r := session) (by rw [Option.some.inj (installed.symm.trans found)]; exact ok)
    cases turn with
    | still session _ kept =>
      exact .running (session.trans installed) run (timed.still (was (.inl kept)) later)
    | launch none => rw [installed] at none; cases none
    | other found ok next time record kept =>
      obtain ⟨_,_,run⟩ := extend found ok
      exact .running next run (timed.other (tick_aside time record) (was kept) later)
    | clock found ok next =>
      obtain ⟨_,_,run⟩ := extend (op := .step (.clock n.time)) found ok
      exact .running next run (timed.clock rfl (Nat.le_refl _))
    | @display _ _ record _ found has ok next none =>
      obtain ⟨_,_,run⟩ := extend (op := .step (.display record)) found ok
      exact .running next run (timed.input (fun no => Option.some_ne_none _ (has.symm.trans no))
        (fun some_ => some_ none))

private theorem Steps.read (run : Steps p settings mode driver initial past s w) :
    s.Prompt ∧ Read p settings mode s := by
  induction run with
  | start ok =>
    obtain ⟨prompt,none⟩ := Clocked.start ok
    have before := Waiting.start ok
    exact ⟨prompt,.waiting before.absent none before.launches⟩
  | more _ observed ih =>
    obtain ⟨actual,_⟩ := observation (result := .ok (.ok (.inr _)) _) observed
    obtain ⟨t,act,after,plan,leads,same⟩ := perform_turn _ _ _ _ _ actual
    obtain ⟨prompt,later,timing⟩ := Clocked.turn ⟨t,after,plan,leads,same.imp_right fun h => ⟨_,h⟩⟩ ih.1
    exact ⟨prompt,ih.2.turn later timing⟩

/-- In no state of a run a clock reading waits in the loop. -/
theorem Transfer.Steps.prompt (run : Steps p settings mode driver initial past s w) : s.Prompt :=
  (Loop.Steps.read run).1

/-- Every initialized run of the production loop with a runtime is a run of `Runtime.Native`, with the policy
that the application gave to the driver. Its entries are the budgets of timely operations. -/
theorem Transfer.Steps.native (run : Steps p settings mode driver initial past s w)
    {session : Backend.State σ μ ε ρ lim × Output μ ε} (active : s.session? = some session) :
    ∃ look epoch bytes ops entries last, ∃ rc : Runtime.Config μ lim, Timely tick ops ∧
      Recorded p (config settings look) mode epoch bytes ops session entries last ∧
      rc.host = settings.backend.host ∧
      Runtime.Native.Run mode p rc session.1.runtime (held session.1) (entries.map Backend.History.native) := by
  cases (Loop.Steps.read run).2 with
  | waiting absent => rw [absent] at active; cases active
  | running found recorded timed =>
    cases Option.some.inj (found.symm.trans active)
    obtain ⟨rc,host,native⟩ := recorded.native
    exact ⟨_,_,_,_,_,_,rc,timed.timely,recorded,host,native⟩

end LeanGtk.Win.Loop

namespace LeanGtk.Win.Backend.History
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {epoch : Instant} {bytes : ByteArray} {ops : List (Operation μ ρ)}
  {previous r : State σ μ ε ρ lim × Output μ ε} {entries : List (Runtime.History.Entry σ μ ε ρ lim)}
  {last : HostOutput μ ε}

/-- A clock reading that the backend takes is one budget with this time, counted from the start of the
window. -/
theorem Recorded.clocked (run : Recorded p cfg mode epoch bytes ops previous entries last) {now : Instant}
    (ok : Backend.step previous.1 (.clock now) = .ok r) :
    ∃ entry, Recorded p cfg mode epoch bytes (ops ++ [.step (.clock now)]) r (entries ++ [entry]) entry.output ∧
      entry.input = .clock (now - epoch) := by
  obtain ⟨entry,edge,next⟩ := run.extend (op := .step (.clock now)) ok
  obtain ⟨b,admitted,_⟩ := edge.staged
  cases admitted with
  | step accepted => exact ⟨entry,next,(accepted.clock run.ready.configured).2⟩

end LeanGtk.Win.Backend.History

/-! ## The paste key behind a field paste (Plan.md §4.11 C-1) -/

namespace LeanGtk.Win.Backend.History
open LeanGtk.Backend
variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {epoch : Instant} {bytes : ByteArray} {ops : List (Operation μ ρ)}
  {r : State σ μ ε ρ lim × Output μ ε} {entries : List (Runtime.History.Entry σ μ ε ρ lim)}
  {last : HostOutput μ ε}

/-- The last entry has the report that the last call returned. -/
theorem Recorded.reported (run : Recorded p cfg mode epoch bytes ops r entries last) :
    ∃ e, (entries.map History.native).getLast? = some e ∧ e.output = last := by
  cases run with
  | start => exact ⟨_,rfl,rfl⟩
  | next => exact ⟨_,by rw [List.map_append]; exact List.getLast?_concat,rfl⟩
end LeanGtk.Win.Backend.History

namespace LeanGtk.Win.Loop
open LeanGtk.Backend
open Backend.History Loop.Transfer
variable {σ μ ε ρ τ ω : Type} {lim : Limits} {p : Program σ μ ε ρ} {settings : Config μ lim}
  {mode : Runtime.Mode μ} {driver : Ops (EStateM Error ω) μ ε ρ τ} {initial w : ω}
  {past : List (Option Attempt)} {s tail : State σ μ ε ρ τ lim} {sample : Instant}
  {b : Backend.State σ μ ε ρ lim} {r : Commands.Receipt μ ε} {ticket : Nat}

/-- The window of this loop, as a run of the backend and of `Runtime.Native`, and the one budget in it that asked
for the field paste with this ticket. -/
def PasteKey (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (b : Backend.State σ μ ε ρ lim) (r : Commands.Receipt μ ε) (ticket : Nat) : Prop :=
  ∃ look epoch bytes ops out entries last, ∃ rc : Runtime.Config μ lim, ∃ turn,
    Recorded p (config settings look) mode epoch bytes ops (b,out) entries last ∧ r ∈ last.records ∧
    rc.host = settings.backend.host ∧
    Runtime.Native.Run mode p rc b.runtime (held b) (entries.map Backend.History.native) ∧
    Runtime.Native.Pressed (entries.map Backend.History.native) ticket turn ∧
    ∀ other, Runtime.Native.Pressed (entries.map Backend.History.native) ticket other → other = turn

/-- The paste of a text field that the loop is about to carry out has the key press that asked for it. -/
theorem Transfer.Steps.paste_key (run : Steps p settings mode driver initial past s w)
    (turn : s.TransferTurn sample b r tail) (is : r.request = .fieldPaste ticket) :
    PasteKey p settings mode b r ticket := by
  obtain ⟨view,current⟩ := run.current
  obtain ⟨snap,rfl,eq,recorded,queue⟩ := current.installed turn.fields.1
  obtain ⟨_,_,_,pos,_⟩ := queue.position turn
  subst eq
  obtain ⟨rc,host,native⟩ := recorded.native
  obtain ⟨visible,one,records,_⟩ := recorded.exported.records
  have same : visible = snap.visible := by
    have := one.symm.trans queue.report
    simpa using this
  have mem : r ∈ snap.last.records := by rw [← records,same,pos]; simp
  obtain ⟨e,last,out⟩ := recorded.reported
  obtain ⟨at_,h,only⟩ := native.pressed_last last (by rw [out]; exact mem) is
  exact ⟨snap.look,snap.epoch,snap.geometry,snap.ops,snap.session.2,snap.entries,snap.last,rc,at_,
    recorded,mem,host,native,h,only⟩

end LeanGtk.Win.Loop

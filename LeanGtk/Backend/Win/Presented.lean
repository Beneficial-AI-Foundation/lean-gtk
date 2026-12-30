import LeanGtk.App.NativePastes
import LeanGtk.Backend.Win.TransferHistory

/-! # The presented view on Win32 (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.11 C-1, review/PLAN.md §6)

Every initialized run of the Win32 loop is a run of `Runtime.Native`. So the claims about the presented view,
the monitor of protected actions and the holder of the pointer hold here as on X11.

One thing is special: a new density comes as one resize, with the new scale on both sides
(`Stages.resize`), and the saved one comes back if the view cannot be shown (`Stores.back`). A pointer event is
one record and one budget. The loop skips no records, and it reports no loss of a pointing device. The monitor
starts anew only before a press that its stamp shows to be made too early (`Punctual`, docs/publications.md §4).
The entry has the stamp beside the event, because the runtime does not get it. -/

namespace LeanGtk.Win.Backend.History

open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {epoch : Instant} {bytes : ByteArray} {ops : List (Operation μ ρ)}
  {r : State σ μ ε ρ lim × Output μ ε} {entries : List (Runtime.History.Entry σ μ ε ρ lim)}
  {last : HostOutput μ ε}

/-- An entry of this driver as one of `Runtime.Native`, with the stamp of its record. `late` says that the driver
started the monitor anew before it. -/
def native (late : Bool) (stamp : Option UInt32) (x : Runtime.History.Entry σ μ ε ρ lim) :
    Runtime.Native.Entry σ μ ε ρ lim :=
  {restarted := late,stamp,prior := x.prior,feed := .input x.input,commands := x.commands,result := x.result,output := x.output}

/-- All entries of a run. The first budget has no operation, and each other one has the stamp that its operation
brought. `late` says before which of them the monitor started anew. -/
def natives (late : List Bool) (ops : List (Operation μ ρ)) (entries : List (Runtime.History.Entry σ μ ε ρ lim)) :
    List (Runtime.Native.Entry σ μ ε ρ lim) :=
  ((late.zip (none :: ops.map stamp)).zip entries).map fun x => native x.1.1 x.1.2 x.2

private theorem natives_snoc {late : List Bool} (same : late.length = entries.length)
    (each : entries.length = ops.length + 1) (m : Bool) (op : Operation μ ρ) (x) :
    natives (late ++ [m]) (ops ++ [op]) (entries ++ [x]) = natives late ops entries ++ [native m (stamp op) x] := by
  unfold natives
  rw [List.map_append,← List.cons_append,List.zip_append (by simp [same,each]),List.zip_append (by simp [same,each]),
    List.map_append]
  rfl

/-- Each entry has the stamp of its operation. -/
theorem natives_stamps {late : List Bool} (same : late.length = entries.length)
    (each : entries.length = ops.length + 1) :
    (natives late ops entries).map (·.stamp) = none :: ops.map stamp := by
  unfold natives
  rw [List.map_map]
  change ((late.zip (none :: ops.map stamp)).zip entries).map (Prod.snd ∘ Prod.fst) = _
  rw [← List.map_map,List.map_fst_zip (by simp [same,each]),List.map_snd_zip (by simp [same,each])]

/-- An entry is one of the budgets. -/
theorem natives_mem {late : List Bool} {x : Runtime.Native.Entry σ μ ε ρ lim}
    (mem : x ∈ natives late ops entries) : ∃ e ∈ entries, x.feed = .input e.input := by
  obtain ⟨⟨m,e⟩,inside,rfl⟩ := List.mem_map.mp mem
  exact ⟨e,(List.of_mem_zip inside).2,rfl⟩

/-- The scale that the backend keeps for the case that the staged view cannot be shown. -/
def held (s : State σ μ ε ρ lim) : Option Scale := (kept s).map (·.1.scale)

/-- A driver started the monitor anew only before a press with a stamp. -/
def OnlyLate (xs : List (Runtime.Native.Entry σ μ ε ρ lim)) : Prop :=
  ∀ x ∈ xs, x.restarted = true →
    ∃ q b, x.feed = .input (.native (.pointer q)) ∧ q.action = .down b ∧ x.stamp.isSome = true

/-- What the marks of a run say. There is one for each budget, and one budget for each operation after the
first. With the stamps no press was made too early. -/
structure Marked (late : List Bool) (ops : List (Operation μ ρ))
    (entries : List (Runtime.History.Entry σ μ ε ρ lim)) : Prop where
  /-- One mark for each budget. -/
  length : late.length = entries.length
  /-- One budget for each operation, after the first one. -/
  each : entries.length = ops.length + 1
  /-- The driver asked before each press. -/
  punctual : SecureAction.Punctual lim (Runtime.Native.arrivals (natives late ops entries))
  /-- It compared the stamps of each release with those of its press. -/
  measured : Runtime.Native.Measured (natives late ops entries)
  /-- It did nothing to the monitor before any other event. -/
  only : OnlyLate (natives late ops entries)

/-- Every recorded run of the backend is a run of `Runtime.Native` from the program's initializer and the
policy of this configuration. The saved scale is the one of the last shown view. -/
theorem Recorded.native (run : Recorded p cfg mode epoch bytes ops r entries last) :
    ∃ rc : Runtime.Config μ lim, ∃ late, rc.host = cfg.host ∧ Marked late ops entries ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) (natives late ops entries) := by
  suffices h : ∃ rc : Runtime.Config μ lim, ∃ late, rc.host = cfg.host ∧ Marked late ops entries ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) (natives late ops entries) ∧
      heard r.1 = Runtime.Native.memory (natives late ops entries) ∧
      ((kept r.1).isSome = true → Runtime.continuation (ρ := Unit) r.1.runtime last ≠ none) by
    obtain ⟨rc,late,host,marked,native,_⟩ := h
    exact ⟨rc,late,host,marked,native⟩
  induction run with
  | @start config decoder r out ok geometry _ first ready =>
    obtain ⟨_,_,_,_,_,_,_,clean,commit,_⟩ := launch ok
    have saved : kept r.1 = none := by
      have h := commit.restored
      rw [clean.kept,Runtime.Native.restore_none] at h
      exact congrArg Prod.snd h
    obtain ⟨_,_,_,_,_,config_⟩ := geometry
    refine ⟨config,[false],by rw [config_],⟨rfl,rfl,SecureAction.Punctual.nil.snoc rfl,.first rfl,?_⟩,?_,?_,
      by rw [saved]; exact nofun⟩
    · intro x mem yes
      cases List.mem_singleton.mp mem
      cases yes
    · unfold held
      rw [saved]
      exact .start rfl rfl rfl rfl (first.actual (List.mem_singleton.mpr rfl)) (.refl _) (.plain ⟨rfl,rfl⟩)
    · exact commit.heard.trans clean.unheard
  | @next ops previous entries last op r entry prior edge ready ih =>
    obtain ⟨rc,late,host,⟨same,each,punctual,measured,only⟩,native,known,idle⟩ := ih
    obtain ⟨b,admitted,at_,commit,_⟩ := edge.staged
    have plain := (prior.next edge ready).unstamped.2 entry (by simp)
    obtain ⟨m,between,stages,scaled,asked⟩ := admitted.changes prior.ready.stored idle fun q eq => plain _ eq q rfl
    obtain ⟨after,stores,more⟩ := Runtime.Native.restore_stores (kept b) entry.result entry.output
    rw [← commit.restored] at after stores more
    have hears := asked.heard
    have calm := asked.punctual
    have marks := asked.marks
    rw [known,← at_] at hears calm marks
    refine ⟨rc,late ++ [m],host,⟨by simp [same],by simp [each],?_,?_,?_⟩,?_,?_,more⟩
    all_goals rw [natives_snoc same each]
    · rw [Runtime.Native.arrivals,List.map_append]
      exact punctual.snoc calm
    · exact measured.snoc rfl marks
    · intro x mem yes
      rcases List.mem_append.mp mem with old | here
      · exact only x old yes
      cases List.mem_singleton.mp here
      obtain ⟨q,b,is,act,has⟩ := asked.press yes
      exact ⟨q,b,congrArg Runtime.Native.Feed.input is,act,has⟩
    · exact native.step (by rw [History.native,at_]; exact between) (by rw [History.native,at_]; exact stages)
        (fun value no => scaled value (Runtime.Native.Feed.input.inj no)) edge.call after stores
    · exact (commit.heard.trans hears).trans (Runtime.Native.memory_snoc _ (History.native m (stamp op) entry)).symm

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
    ∃ look epoch bytes ops entries last, ∃ rc : Runtime.Config μ lim, ∃ late, Timely tick ops ∧
      Recorded p (config settings look) mode epoch bytes ops session entries last ∧
      rc.host = settings.backend.host ∧ Marked late ops entries ∧
      Runtime.Native.Run mode p rc session.1.runtime (held session.1) (natives late ops entries) := by
  cases (Loop.Steps.read run).2 with
  | waiting absent => rw [absent] at active; cases active
  | running found recorded timed =>
    cases Option.some.inj (found.symm.trans active)
    obtain ⟨rc,late,host,marked,native⟩ := recorded.native
    exact ⟨_,_,_,_,_,_,rc,late,timed.timely,recorded,host,marked,native⟩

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
theorem Recorded.reported (run : Recorded p cfg mode epoch bytes ops r entries last) {late : List Bool}
    (marked : Marked late ops entries) : ∃ e, (natives late ops entries).getLast? = some e ∧ e.output = last := by
  obtain ⟨same,each,_,_⟩ := marked
  cases run with
  | start =>
    obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp same
    exact ⟨_,rfl,rfl⟩
  | @next ops _ entries _ op _ entry prior _ _ =>
    obtain ⟨rc,before,_,old,_⟩ := prior.native
    rcases List.eq_nil_or_concat late with rfl | ⟨init,m,rfl⟩
    · simp at same
    rw [List.concat_eq_append] at same ⊢
    have same : init.length = entries.length := by simpa using same
    exact ⟨_,by rw [natives_snoc same old.each]; exact List.getLast?_concat,rfl⟩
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
  ∃ look epoch bytes ops out entries last, ∃ rc : Runtime.Config μ lim, ∃ late turn,
    Recorded p (config settings look) mode epoch bytes ops (b,out) entries last ∧ r ∈ last.records ∧
    rc.host = settings.backend.host ∧ Marked late ops entries ∧
    Runtime.Native.Run mode p rc b.runtime (held b) (natives late ops entries) ∧
    Runtime.Native.Pressed (natives late ops entries) ticket turn ∧
    ∀ other, Runtime.Native.Pressed (natives late ops entries) ticket other → other = turn

/-- The paste of a text field that the loop is about to carry out has the key press that asked for it. -/
theorem Transfer.Steps.paste_key (run : Steps p settings mode driver initial past s w)
    (turn : s.TransferTurn sample b r tail) (is : r.request = .fieldPaste ticket) :
    PasteKey p settings mode b r ticket := by
  obtain ⟨view,current⟩ := run.current
  obtain ⟨snap,rfl,eq,recorded,queue⟩ := current.installed turn.fields.1
  obtain ⟨_,_,_,pos,_⟩ := queue.position turn
  subst eq
  obtain ⟨rc,late,host,marked,native⟩ := recorded.native
  obtain ⟨visible,one,records,_⟩ := recorded.exported.records
  have same : visible = snap.visible := by
    have := one.symm.trans queue.report
    simpa using this
  have mem : r ∈ snap.last.records := by rw [← records,same,pos]; simp
  obtain ⟨e,last,out⟩ := recorded.reported marked
  obtain ⟨at_,h,only⟩ := native.pressed_last last (by rw [out]; exact mem) is
  exact ⟨snap.look,snap.epoch,snap.geometry,snap.ops,snap.session.2,snap.entries,snap.last,rc,late,at_,
    recorded,mem,host,marked,native,h,only⟩

end LeanGtk.Win.Loop

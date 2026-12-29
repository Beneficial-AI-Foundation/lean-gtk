import LeanGtk.App.NativePastes
import LeanGtk.Backend.Wayland.LoopHistory

/-! # The presented view on Wayland (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.11 C-1, review/PLAN.md §6)

Every initialized run of the Wayland loop is a run of `Runtime.Native`. So the claims about the presented
view, the monitor of protected actions and the holder of the pointer hold here as on X11.

Three things are special:

* The events of a pointer frame are routed at one time (`Feed.group`). Each of them is one notice.
* When the pointing device goes, the validator makes up what is missing (`Feed.lost`). That ends a grab.
* A new scale is staged on both sides before the resize (`Stages.resize`), and the saved one comes back if
  the view cannot be shown (`Stores.back`). -/

namespace LeanGtk.Wayland.Backend.History


open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}

/-- The state that a budget really gets, after what was staged. -/
def Budget.prior (rt : Runtime.State σ μ lim) : Budget μ ρ → Runtime.State σ μ lim
  | .input stage _ => stage.prepare rt
  | .pointer late _ => Runtime.Native.restrain late rt

/-- What a budget is for the runtime. The empty group is the loss of the pointing device. -/
def Budget.feed : Budget μ ρ → Runtime.Native.Feed μ ρ
  | .input _ i => .input i
  | .pointer _ [] => .lost
  | .pointer _ (e :: es) => .group (e :: es)

/-- Both callbacks are budgets of `Runtime.Native`. -/
theorem Budget.run_feed (b : Budget μ ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (last : HostOutput μ ε) :
    b.run mode p rt last = b.feed.run mode p (b.prior rt) last.retryCommands := by
  cases b with
  | input stage i => rfl
  | pointer late raw => cases raw <;> rfl

/-- The rest on a protected target starts anew before a budget with a press that was made too early
(docs/publications.md §4). -/
def Budget.restarts : Budget μ ρ → Bool
  | .input .. => false
  | .pointer late _ => late

/-- An entry of this driver as one of `Runtime.Native`. Wayland never skips samples, but the rest can start
anew. -/
def Entry.native (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (x : Entry σ μ ε ρ lim) :
    Runtime.Native.Entry σ μ ε ρ lim :=
  {prior := x.budget.prior x.prior,restarted := x.budget.restarts,feed := x.budget.feed,commands := x.commands
   result := (x.budget.run mode p x.prior {retryCommands := x.commands}).1,output := x.output}

/-- The scale that the backend keeps for the case that the staged view cannot be shown. -/
def held (s : State σ μ ε ρ lim) : Option Scale := (kept s).1.map (·.1.scale)

private theorem Budget.between (b : Budget μ ρ) (rt : Runtime.State σ μ lim) :
    Runtime.Native.Between b.restarts rt (b.prior rt) := by
  cases b with
  | pointer late raw => exact Runtime.Native.restrain_between late rt
  | input stage i => cases stage <;> exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl⟩

private theorem Budget.stages (b : Budget μ ρ)
    {before now : Kept lim} (saves : b.Saves rt last before now)
    (settled : before.1.isSome = true → Runtime.continuation (ρ := Unit) rt last ≠ none) :
    Runtime.Native.Stages rt (b.prior rt) (before.1.map (·.1.scale)) (now.1.map (·.1.scale)) ∧
      ∀ value, b.feed ≠ .input (.scale value) := by
  cases b with
  | pointer late raw =>
    obtain ⟨rfl,_⟩ := saves
    exact ⟨.same ⟨rfl,rfl⟩,by cases raw <;> exact fun _ no => by cases no⟩
  | input stage i =>
    cases stage with
    | resize scale =>
      obtain ⟨idle,rfl,other⟩ := saves
      obtain ⟨before,monitor⟩ := before
      have none_ : before = none := by
        cases before with
        | none => rfl
        | some x =>
          refine absurd (Option.isNone_iff_eq_none.mp ?_) (settled rfl)
          rw [← Runtime.Native.continuation_any (ρ := ρ),idle]
          rfl
      subst none_
      exact ⟨.resize rfl,fun value no => other.1 value (by cases no; rfl)⟩
    | direct =>
      obtain ⟨rfl,other⟩ := saves
      exact ⟨.same ⟨rfl,rfl⟩,fun value no => other.1 value (by cases no; rfl)⟩
    | confirmation msg =>
      obtain ⟨rfl,other⟩ := saves
      exact ⟨.same ⟨rfl,rfl⟩,fun value no => other.1 value (by cases no; rfl)⟩

private theorem restored_eq (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) : restored s rt host = Runtime.Native.restore (kept s).1 rt host := by
  unfold restored Runtime.Native.restore kept
  rw [Runtime.Native.continuation_any]
  dsimp only
  generalize (if (host.published || rt.closed) = true then none else _) = saved
  cases saved <;> rfl

/-- Every recorded run of the backend is a run of `Runtime.Native` from the program's initializer and the
policy of this configuration. The saved scale is the one of the last shown view. -/
theorem Recorded.native {startTime epoch : Instant} {calls : List (Call μ ρ)}
    {r : State σ μ ε ρ lim × Output μ ε} {entries : List (Entry σ μ ε ρ lim)}
    (run : Recorded p cfg mode startTime calls r epoch rt last entries) :
    ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc rt (held r.1) (entries.map (Entry.native mode p)) := by
  suffices h : ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc rt (held r.1) (entries.map (Entry.native mode p)) ∧
      ((kept r.1).1.isSome = true → Runtime.continuation (ρ := Unit) rt last ≠ none) by
    obtain ⟨rc,host,native,_⟩ := h
    exact ⟨rc,host,native⟩
  induction run with
  | @launch ops r rc runtime report discovery init ready shown =>
    obtain ⟨g,d,rt',host',made,running,unstaged,_⟩ := (discovery.first ready.running.active).1.running
    cases Option.some.inj (running.active.symm.trans ready.running.active)
    have hosts : ∀ rc : Runtime.Config μ lim, (Runtime.startWith mode p rc).1.cfg.host = rc.host :=
      fun rc => Runtime.Native.Feed.run_host mode p (Runtime.History.seed rc p.init.1) p.init.2 (.input .pump)
    have same : rc.host = cfg.host := by
      have a := hosts rc
      have b := hosts (initial cfg g d)
      rw [init] at a
      rw [made] at b
      exact a.symm.trans b
    have none_ : held r.1 = none := by unfold held kept; rw [unstaged]; rfl
    refine ⟨rc,same,?_,by unfold kept; rw [unstaged]; exact nofun⟩
    rw [none_]
    have eq : runtime = (Entry.native mode p (firstEntry p rc report)).result :=
      (congrArg Prod.fst init).symm
    rw [List.map_singleton]
    refine .start rfl rfl rfl rfl ?_ (by rw [← eq]; exact .refl _) (by rw [← eq]; exact .plain ⟨rfl,rfl⟩)
    have two := congrArg Prod.snd init
    exact Prod.ext rfl two
  | quiet _ _ _ silent ih =>
    obtain ⟨rc,host,native,idle⟩ := ih
    refine ⟨rc,host,?_,by rw [silent.2]; exact idle⟩
    unfold held
    rw [silent.2]
    exact native
  | @commit ops prior origin runtime report log call r selected result output before _ made ready _ eq _ ih =>
    obtain ⟨rc,host,native,idle⟩ := ih
    obtain ⟨staged,next,full,running,⟨_,saves⟩,ran,installed⟩ := made.installed
    have full_ : output = full := by rw [eq,ran]
    subst full_
    cases Option.some.inj (ready.running.active.symm.trans installed.active)
    obtain ⟨after,stores,more⟩ := Runtime.Native.restore_stores (kept staged).1 next output
    rw [← restored_eq] at after stores more
    obtain ⟨stages,plain⟩ := selected.stages saves idle
    have call : selected.run mode p runtime {retryCommands := report.retryCommands} = (next,output) := by
      rw [← ran]; cases selected <;> rfl
    have now : (kept r.1).1 = (restored staged next output).2 := installed.staged
    refine ⟨rc,host,?_,by rw [now]; exact more⟩
    unfold held
    rw [now,List.map_append,List.map_singleton]
    have first : (Entry.native mode p ⟨runtime,report.retryCommands,selected,output⟩).result = next :=
      congrArg Prod.fst call
    refine native.step (selected.between runtime) stages plain ?_ (by rw [first]; exact after)
      (by rw [first]; exact stores)
    change selected.feed.run mode p (selected.prior runtime) report.retryCommands = _
    refine (selected.run_feed mode p runtime {retryCommands := report.retryCommands}).symm.trans ?_
    have two := congrArg Prod.snd call
    exact Prod.ext rfl two

/-- What one budget says about the clock of the display. A lone input is never an event of the pointer. -/
private theorem Budget.hears (b : Budget μ ρ) {before now : Kept lim} (saves : b.Saves rt last before now) :
    now.2 = SecureAction.hearAll lim (b.prior rt).host.clock.now b.feed.raw before.2 ∧
      SecureAction.anyLate lim (b.prior rt).host.route.gate (b.prior rt).host.clock.now b.feed.raw before.2 =
        false := by
  cases b with
  | pointer late raw =>
    obtain ⟨rfl,rfl⟩ := saves
    have all : (Budget.pointer (μ := μ) (ρ := ρ) (Runtime.Native.late rt before.2 raw) raw).feed.raw = raw := by
      cases raw <;> rfl
    rw [all]
    exact ⟨rfl,Runtime.Native.restrain_punctual rt before.2 raw⟩
  | input stage i =>
    have facts : now.2 = before.2 ∧ Aside i := by
      cases stage with
      | resize scale => obtain ⟨_,rfl,plain⟩ := saves; exact ⟨rfl,plain⟩
      | direct => obtain ⟨rfl,plain⟩ := saves; exact ⟨rfl,plain⟩
      | confirmation msg => obtain ⟨rfl,plain⟩ := saves; exact ⟨rfl,plain⟩
    obtain ⟨same,plain⟩ := facts
    have quiet : ∀ e ∈ (Budget.input stage i).feed.raw, SecureAction.isPress e = false ∧
        ∀ n, SecureAction.reading n e = none := by
      intro e mem
      cases i with
      | native raw =>
        cases List.mem_singleton.mp mem
        cases e with
        | pointer q => exact (plain.2 q rfl).elim
        | _ => exact ⟨rfl,fun _ => rfl⟩
      | _ => cases mem
    refine ⟨?_,SecureAction.anyLate_quiet fun e mem => (quiet e mem).1⟩
    rw [same,SecureAction.hearAll,SecureAction.readings,
      List.filterMap_eq_nil_iff.mpr fun e mem => (quiet e mem).2 _]
    rfl

/-- The backend knows exactly what the display said in all budgets, and no press in them was made before the
rest of its target was over, as far as the stamps tell. -/
theorem Recorded.punctual {startTime epoch : Instant} {calls : List (Call μ ρ)}
    {r : State σ μ ε ρ lim × Output μ ε} {entries : List (Entry σ μ ε ρ lim)}
    (run : Recorded p cfg mode startTime calls r epoch rt last entries) :
    let seen := Runtime.Native.arrivals (entries.map (Entry.native mode p))
    (kept r.1).2 = SecureAction.Arrival.replay lim (SecureAction.heard seen) ∧
      SecureAction.Punctual lim seen := by
  dsimp only
  induction run with
  | launch discovery _ ready _ =>
    refine ⟨(discovery.first ready.running.active).1.unheard,SecureAction.Punctual.nil.snoc rfl⟩
  | quiet _ _ _ silent ih => rw [silent.2]; exact ih
  | @commit ops prior origin runtime report log call r selected result output _ _ made _ _ _ _ ih =>
    obtain ⟨staged,_,_,_,⟨_,saves⟩,_,installed⟩ := made.installed
    obtain ⟨known,punctual⟩ := ih
    obtain ⟨hears,calm⟩ := selected.hears saves
    rw [known] at hears calm
    rw [List.map_append,List.map_singleton,Runtime.Native.arrivals,List.map_append,List.map_singleton]
    refine ⟨?_,punctual.snoc calm⟩
    refine (show (kept r.1).2 = (kept staged).2 from installed.heard).trans (hears.trans ?_)
    exact SecureAction.hearAll_heard _ (Runtime.Native.Entry.arrived (Entry.native mode p ⟨runtime,report.retryCommands,selected,output⟩))

/-- A clock reading that the running backend takes is one budget with this time, counted from the start of the
window. -/
theorem Recorded.clocked {startTime epoch now : Instant} {calls : List (Call μ ρ)}
    {previous r : State σ μ ε ρ lim × Output μ ε} {entries : List (Entry σ μ ε ρ lim)}
    (run : Recorded p cfg mode startTime calls previous epoch rt last entries)
    (ok : Backend.step previous.1 (.clock now) = .ok r) :
    ∃ next host x, Recorded p cfg mode startTime (calls ++ [.step (.clock now)]) r epoch next host
      (entries ++ [x]) ∧ x.budget = .input .direct (.clock (now - epoch)) := by
  obtain ⟨next,host,ready,shown,eq,stream⟩ := run.ready.commit (run.ready.running.clock ok)
  exact ⟨next,host,_,.commit run ok (run.ready.running.clock ok) ready shown eq stream,rfl⟩

end LeanGtk.Wayland.Backend.History

namespace LeanGtk.Wayland.Loop
open LeanGtk.Backend
open Backend.History (Call)

variable {σ μ ε ρ τ δ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Config μ lim}
  {mode : Runtime.Mode μ} {s : State σ μ ε ρ τ δ lim} {d : Desk}

/-- What a call has to do with the time of input. The input is what the display sent. -/
def tick : Call μ ρ → Runtime.Native.Tick
  | .step (.clock now) => .time now
  | .step (.display _) => .input
  | _ => .aside

private theorem tick_aside {op : Call μ ρ} (time : ∀ now, op ≠ .step (.clock now))
    (bytes : ∀ b, op ≠ .step (.display b)) : tick op = .aside := by
  unfold tick
  split
  · exact (time _ rfl).elim
  · exact (bytes _ rfl).elim
  · rfl

/-- The calls of a run are timely, and bytes that wait have their reading already. -/
private structure Read (s : State σ μ ε ρ τ δ lim) (calls : List (Call μ ρ)) : Prop where
  prompt : s.Prompt
  timed : Runtime.Native.Timed tick calls (s.reading ≠ none) s.time

/-- `Read` survives one turn. -/
private theorem Read.turn {s t : State σ μ ε ρ τ δ lim} {calls : List (Call μ ρ)} {tag : Option (Call μ ρ)}
    (h : Read s calls) (prompt : t.Prompt) (later : s.time ≤ t.time) (turn : Timing s t tag) :
    Read t (calls ++ tag.toList) := by
  refine ⟨prompt,?_⟩
  cases turn with
  | @other tag bytes time kept =>
    have was (has : t.reading ≠ none) : s.reading ≠ none := by
      rcases kept with same | none
      · rw [← same]; exact has
      · exact (has none).elim
    cases tag with
    | none => rw [Option.toList_none,List.append_nil]; exact h.timed.still was later
    | some op =>
      exact h.timed.other (tick_aside (fun n eq => time n (congrArg some eq))
        fun b eq => bytes b (congrArg some eq)) was later
  | clock _ _ => exact h.timed.clock rfl (Nat.le_refl _)
  | display has none =>
    exact h.timed.input (fun no => Option.some_ne_none _ (has.symm.trans no)) (fun some_ => some_ none)

private theorem History.read (run : History p cfg mode s d) :
    ∃ calls, Linked p cfg mode calls s ∧ Read s calls := by
  induction run with
  | start ok =>
    obtain ⟨prompt,none⟩ := start_reading ok
    exact ⟨[],(loop_start_history ok).1,prompt,.nil _,fun has => (has none).elim⟩
  | step _ now ok answer ih =>
    obtain ⟨calls,linked,read⟩ := ih
    obtain ⟨prompt,later,tag,advance,timing⟩ := plan_timing ok answer read.prompt
    exact ⟨_,linked.advance advance,read.turn prompt later timing⟩

/-- Every initialized run of the Wayland loop has a list of calls that is timely and gave the installed state
of the backend. -/
theorem History.timely (run : History p cfg mode s d) : ∃ calls, Linked p cfg mode calls s ∧ Runtime.Native.Timely tick calls := by
  obtain ⟨calls,linked,read⟩ := run.read
  exact ⟨calls,linked,read.timed.timely⟩

/-- In no state of a run a clock reading waits in the loop. -/
theorem History.prompt (run : History p cfg mode s d) : s.Prompt := by
  obtain ⟨_,_,read⟩ := run.read
  exact read.prompt

/-- Every initialized run of the Wayland loop with a runtime is a run of `Runtime.Native`, with the policy
that the application gave to the driver. Its entries are the budgets of calls that are timely. -/
theorem History.native (run : History p cfg mode s d) {rt : Runtime.State σ μ lim}
    (active : s.program.runtime = some rt) :
    ∃ calls epoch last entries, ∃ rc : Runtime.Config μ lim, Runtime.Native.Timely tick calls ∧
      Backend.History.Recorded p {cfg.backend with clipboard := true} mode 0 calls s.current epoch rt last
        entries ∧ rc.host = cfg.backend.host ∧
      Runtime.Native.Run mode p rc rt (Backend.History.held s.program)
        (entries.map (Backend.History.Entry.native mode p)) := by
  obtain ⟨calls,linked,timely⟩ := run.timely
  rcases linked.record with ⟨_,absent,_⟩ | ⟨epoch,rt',last,entries,recorded⟩
  · exact absurd (active.symm.trans absent) (Option.some_ne_none _)
  · cases Option.some.inj (active.symm.trans recorded.ready.running.active)
    obtain ⟨rc,host,native⟩ := recorded.native
    exact ⟨calls,epoch,last,entries,rc,timely,recorded,host,native⟩

end LeanGtk.Wayland.Loop

/-! ## The paste key behind a field paste (Plan.md §4.11 C-1) -/

namespace LeanGtk.Wayland.Backend.History
open LeanGtk.Backend
variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {startTime epoch : Instant} {calls : List (Call μ ρ)}
  {r : State σ μ ε ρ lim × Output μ ε} {rt : Runtime.State σ μ lim} {last visible : HostOutput μ ε}
  {entries : List (Entry σ μ ε ρ lim)}

/-- If the last call returned a report, it is that of the last entry. -/
theorem Recorded.reported (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (one : r.2.outputs = #[visible]) :
    ∃ e, (entries.map (Entry.native mode p)).getLast? = some e ∧ e.output.records = visible.records := by
  cases run with
  | launch _ _ _ shown =>
    have := Array.mk.inj (shown.symm.trans one)
    cases List.cons.inj this |>.1
    exact ⟨_,rfl,rfl⟩
  | quiet _ _ _ quiet => rw [quiet.1] at one; simp at one
  | commit _ _ _ _ shown =>
    have := Array.mk.inj (shown.symm.trans one)
    cases List.cons.inj this |>.1
    exact ⟨_,by rw [List.map_append]; exact List.getLast?_concat,rfl⟩

/-- The call that returned the receipt of a field paste with this ticket, as the end of a run of the backend and
of `Runtime.Native`, and the one budget in it that asked for this paste. -/
def PasteKey (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (startTime : Instant)
    (calls : List (Call μ ρ)) (ticket : Nat) : Prop :=
  ∃ earlier op later, ∃ made : State σ μ ε ρ lim × Output μ ε, ∃ visible receipt epoch rt last entries,
    ∃ rc : Runtime.Config μ lim, ∃ turn, calls = earlier ++ op :: later ∧
    Recorded p cfg mode startTime (earlier ++ [op]) made epoch rt last entries ∧
    made.2.outputs = #[visible] ∧ receipt ∈ visible.records ∧ receipt.request = .fieldPaste ticket ∧
    rc.host = cfg.host ∧
    Runtime.Native.Run mode p rc rt (held made.1) (entries.map (Entry.native mode p)) ∧
    Runtime.Native.Pressed (entries.map (Entry.native mode p)) ticket turn ∧
    ∀ other, Runtime.Native.Pressed (entries.map (Entry.native mode p)) ticket other → other = turn

/-- The reader of a field paste, active or waiting, has the key press that asked for it. -/
theorem Tracked.paste_key {ticket : Nat} {ahead}
    (tracked : Tracked p cfg mode startTime (.field ticket) calls r ahead) :
    PasteKey p cfg mode startTime calls ticket := by
  obtain ⟨earlier,op,later,state,report,visible,before,receipt,after,split,run,one,pos,kind⟩ := tracked.request
  obtain ⟨t,is,eq⟩ := kind.resolve_right fun ⟨_,_,no⟩ => by cases no
  cases eq
  have mem : receipt ∈ visible.records := by rw [pos]; simp
  rcases run.record with ⟨_,_,none_⟩ | ⟨epoch,rt,last,entries,recorded⟩
  · rw [show report.outputs = #[] from none_] at one; simp at one
  obtain ⟨rc,host,native⟩ := recorded.native
  obtain ⟨e,final,same⟩ := recorded.reported one
  obtain ⟨turn,h,only⟩ := native.pressed_last final (by rw [same]; exact mem) is
  exact ⟨earlier,op,later,_,visible,receipt,epoch,rt,last,entries,rc,turn,split,recorded,one,mem,is,host,
    native,h,only⟩
end LeanGtk.Wayland.Backend.History

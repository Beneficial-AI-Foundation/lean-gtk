import LeanGtk.App.SingleHistory
import LeanGtk.Backend.Mac.Backend

/-! # Admission to the macOS single-window runtime (review/PLAN.md §3c)

The reconstructed actions depend on incoming records and the installed
menu, before the admitted runtime or its ledger is inspected. A menu
choice is distinct from a native event. The shim's account of the cause
and the driver's retention of the correct state remain external.
-/

namespace LeanGtk.Mac.Backend

open Activation (Happening Cause)

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}
  {input e : HostInput μ ρ} {revision : UInt64} {tag : UInt32} {cause : Cause}

/-- A decoded selection record on the menu path. The row may subsequently
be refused. In particular no accessibility record follows this path. -/
def selection (s : State σ μ ε ρ lim) : HostInput μ ρ → Option (UInt64 × UInt32 × Cause)
  | .display b =>
    if Service.isAction b || s.services.menu.isNone then none else
      match Service.decode lim b with
      | .ok (.menu rev item (cause := why)) => some (rev,item,why)
      | _ => none
  | _ => none

theorem selection_iff :
    selection s input = some (revision,tag,cause) ↔
      ∃ b, input = .display b ∧ Service.isAction b = false ∧ s.services.menu.isSome = true ∧
        Service.decode lim b = .ok (.menu revision tag (cause := cause)) := by
  constructor
  · intro selected
    cases input <;> try contradiction
    rename_i b
    simp only [selection] at selected
    split at selected
    · contradiction
    rename_i enabled
    split at selected
    · rename_i read
      cases selected
      simp at enabled
      exact ⟨b,rfl,enabled.1,by cases m : s.services.menu <;> simp_all,read⟩
    · contradiction
  · rintro ⟨b,rfl,action,on,read⟩
    have has : s.services.menu.isNone = false := by cases m : s.services.menu <;> simp_all
    simp [selection,action,has,read]

/-- Every resolved target samples the runtime clock. Only a target with
an activated handler and a user cause additionally issues a token. -/
def menuActions (s : State σ μ ε ρ lim) (rev : UInt64) (item : UInt32) (why : Cause) :
    List Happening :=
  match s.installed.resolve rev item with
  | none => []
  | some current =>
    match s.installed.target s.installed.revision current with
    | none => []
    | some (_,handler) =>
      .clock s.runtime.host.clock.now :: if handler.isSome && why.byUser then [.choice why] else []

def admissionActions (s : State σ μ ε ρ lim) (input : HostInput μ ρ) : List Happening :=
  match selection s input with
  | some (rev,item,why) => menuActions s rev item why
  | none => []

private theorem late_actions (s : State σ μ ε ρ lim) (rev : UInt64) (item : UInt32) (why : Cause) :
    let a := s.runtime.host.route.activation
    let updated := (menuActions s rev item why).foldl (Activation.State.after lim) a
    match s.installed.late (a.tick lim s.runtime.host.clock.now) rev item why with
    | none => a = updated
    | some (ledger,_) => ledger = updated := by
  simp only [Menu.Snapshot.late,menuActions]
  cases s.installed.resolve rev item with
  | none => rfl
  | some key =>
    simp only [Menu.Snapshot.choose]
    cases s.installed.target s.installed.revision key with
    | none => rfl
    | some pair =>
      obtain ⟨_,handler⟩ := pair
      cases handler <;> cases why <;> rfl

/-- Exact contribution to a menu-aware activation history. This includes
staged geometry changes, pending events, focus, AX messages, About,
appearance, fullscreen, refusals, ordinary events and direct inputs. -/
theorem Admitted.delta (h : Admitted s input t e) :
    t.runtime.host.route.activation =
      (admissionActions s input).foldl (Activation.State.after lim) s.runtime.host.route.activation := by
  unfold admissionActions
  cases sel : selection s input with
  | none =>
    apply Classical.byContradiction
    intro changed
    obtain ⟨b,rev,item,why,_,eq,action,on,read,_⟩ := h.changed changed
    have some := (selection_iff (s := s) (revision := rev) (tag := item) (cause := why)).mpr
      ⟨b,eq,action,on,read⟩
    rw [sel] at some
    contradiction
  | some value =>
    obtain ⟨rev,item,why⟩ := value
    obtain ⟨b,rfl,action,on,read⟩ := selection_iff.mp sel
    have result := h.menu action on read
    have eq := late_actions s rev item why
    dsimp only at eq
    cases late : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        rev item why with
    | none =>
      rw [late] at result eq
      obtain ⟨rfl,_⟩ := result
      exact eq
    | some pair =>
      obtain ⟨ledger,msg⟩ := pair
      rw [late] at result eq
      obtain ⟨_,rfl,_⟩ := result
      exact eq


/-- Extension of a prior replay. The following synchronization lemma can
be used to compose it with the real runtime step. -/
theorem Admitted.replay (h : Admitted s input t e) {prior : List Happening}
    (history : s.runtime.host.route.activation = Activation.State.history lim prior) :
    t.runtime.host.route.activation =
      Activation.State.history lim (prior ++ admissionActions s input) := by
  rw [h.delta,history]
  exact (List.foldl_append ..).symm

theorem Admitted.sync (h : Admitted s input t e)
    (sync : s.runtime.host.route.activation.now = s.runtime.host.clock.now) :
    t.runtime.host.route.activation.now = t.runtime.host.clock.now := by
  rw [h.delta,h.keeps.2.2.2.1]
  simp only [admissionActions,menuActions]
  repeat' split
  all_goals simp [Activation.State.after,Activation.State.choose,Activation.State.tick,sync]
  all_goals split <;> rfl

/-- The current handler and exact decoded cause are necessary and
sufficient for a choice action. The causal record cannot be generated by
an accessibility request. -/
theorem choice_iff :
    Happening.choice cause ∈ admissionActions s input ↔
    ∃ b rev item current msg handler, input = .display b ∧ Service.isAction b = false ∧
      s.services.menu.isSome = true ∧ Service.decode lim b = .ok (.menu rev item (cause := cause)) ∧
      s.installed.resolve rev item = some current ∧
      s.installed.target s.installed.revision current = some (msg,some handler) ∧
      cause.byUser = true := by
  constructor
  · intro mem
    simp only [admissionActions,menuActions] at mem
    split at mem
    · rename_i rev item why sel
      obtain ⟨b,eq,action,on,read⟩ := selection_iff.mp sel
      split at mem
      · contradiction
      rename_i current found
      split at mem
      · contradiction
      rename_i msg handler target
      split at mem
      · rename_i both
        simp at mem
        subst why
        obtain ⟨present,user⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨f,rfl⟩ := Option.isSome_iff_exists.mp present
        exact ⟨b,rev,item,current,msg,f,eq,action,on,read,found,target,user⟩
      · simp at mem
    · contradiction
  · rintro ⟨b,rev,item,current,msg,f,eq,action,on,read,found,target,user⟩
    have sel : selection s input = some (rev,item,cause) :=
      selection_iff.mpr ⟨b,eq,action,on,read⟩
    simp [admissionActions,sel,menuActions,found,target,user]


/-- A menu action in this admission comes from the unique record format,
uses the resolved handler and queues precisely its activated message
without a residual retry. Its token is live at the sampled runtime time.
The subsequent runtime budget receives a pump. -/
theorem Admitted.choice (h : Admitted s input t e)
    (mem : Happening.choice cause ∈ admissionActions s input) :
    let a := s.runtime.host.route.activation.tick lim s.runtime.host.clock.now
    ∃ rev item current msg handler token,
      input = .display (Service.menuRecord rev item cause) ∧ rev ≠ 0 ∧ item ≠ 0 ∧
      Service.decode lim (Service.menuRecord rev item cause) = .ok (.menu rev item (cause := cause)) ∧
      s.services.menu.isSome = true ∧ s.installed.resolve rev item = some current ∧
      s.installed.target s.installed.revision current = some (msg,some handler) ∧
      (cause = .mouse ∨ cause = .key) ∧ (a.choose cause).2 = some token ∧
      token.serial = s.runtime.host.route.activation.issued ∧
      admissionActions s input = [.clock s.runtime.host.clock.now,.choice cause] ∧
      s.installed.late a rev item cause = some ((a.choose cause).1,handler token) ∧
      t.runtime.host.route.activation = (a.choose cause).1 ∧
      t.runtime.host.route.activation.Recorded token a.now ∧
      t.runtime.host.route.activation.accepts lim token = true ∧
      e = .pump ∧
      let offered := Host.enqueue {s.runtime.host with route.activation := (a.choose cause).1}
        [handler token]
      offered.retry = [] ∧ t = (s.refusing []).hosted offered.state := by
  intro a
  obtain ⟨b,rev,item,current,msg,f,rfl,action,on,read,found,target,user⟩ := choice_iff.mp mem
  obtain ⟨rfl,nz,positive⟩ := Service.decode_menu read
  have sel : selection s (.display (Service.menuRecord rev item cause)) = some (rev,item,cause) :=
    selection_iff.mpr ⟨_,rfl,action,on,read⟩
  obtain ⟨_,token,issued,serial,recorded,live⟩ := a.choose_minted lim cause user
  have late : s.installed.late a rev item cause = some ((a.choose cause).1,f token) := by
    simp only [Menu.Snapshot.late,found,Menu.Snapshot.choose,target]
    generalize a.choose cause = result at issued ⊢
    obtain ⟨ledger,grant⟩ := result
    change grant = some token at issued
    rw [issued]
  have result := h.menu action on read
  dsimp only [a] at late
  rw [late] at result
  obtain ⟨retry,rfl,rfl⟩ := result
  exact ⟨rev,item,current,msg,f,token,rfl,nz,positive,read,on,found,target,by
    cases cause <;> simp_all [Cause.byUser],issued,serial,
    by simp [admissionActions,sel,menuActions,found,target,user],late,rfl,recorded,live,rfl,retry,rfl⟩

/-- For a late successful selection, an enabled remembered row and a
matching enabled row of now both exist. Messages come from the current
table. This is the implementation lemma behind menu_choice_late. -/
theorem late_rows {a ledger : Activation.State} {msg : μ}
    (oldRev : revision ≠ s.installed.revision)
    (late : s.installed.late a revision tag cause = some (ledger,msg)) :
    ∃ groups, s.installed.shown revision = some groups ∧ ∃ g ∈ groups, ∃ old ∈ g.items,
      old.tag = tag ∧ old.enabled = true ∧ ∃ now ∈ s.installed.groups, now.key = g.key ∧
        ∃ row ∈ now.items, row.enabled = true ∧ row.key = old.key ∧ row.title = old.title ∧
          row.hint = old.hint ∧ s.installed.choose a s.installed.revision row.tag cause =
            some (ledger,msg) := by
  obtain ⟨groups,known,g,hg,old,ho,addr,now,hn,key,row,hr,same,eq⟩ :=
    Menu.Snapshot.late_some oldRev late
  simp only [Menu.Item.same,Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨⟨⟨⟨was,is⟩,id⟩,title⟩,hint⟩ := same
  exact ⟨groups,known,g,hg,old,ho,addr,was,now,hn,key,row,hr,is,id,title,hint,eq⟩

/-- An unknown, expired or disabled row contributes no ledger action,
even if the record claims a mouse or keyboard cause. -/
theorem Admitted.missing {b : ByteArray} (h : Admitted s (.display b) t e)
    (action : Service.isAction b = false) (on : s.services.menu.isSome = true)
    (read : Service.decode lim b = .ok (.menu revision tag (cause := cause)))
    (missing : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
      revision tag cause = none) :
    t = s.refusing [.notFound "row of a menu choice"] ∧ e = .pump ∧
      admissionActions s (.display b) = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  have result := h.menu action on read
  rw [missing] at result
  obtain ⟨rfl,rfl⟩ := result
  refine ⟨rfl,rfl,?_,rfl⟩
  have sel : selection s (.display b) = some (revision,tag,cause) :=
    selection_iff.mpr ⟨b,rfl,action,on,read⟩
  simp only [admissionActions,sel,menuActions]
  simp only [Menu.Snapshot.late,Menu.Snapshot.choose] at missing
  repeat' split at missing
  all_goals first | contradiction | simp_all


/-- This includes unsolicited menu selections, AX (including focus),
About and fullscreen records, queued input, and geometry staging. The
selected input may later create actions at runtime validation. -/
theorem Admitted.no_selection (h : Admitted s input t e) (absent : selection s input = none) :
    admissionActions s input = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  rw [h.delta]
  simp [admissionActions,absent]

theorem Admitted.accessibility {b : ByteArray} (h : Admitted s (.display b) t e)
    (action : Service.isAction b = true) :
    admissionActions s (.display b) = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation :=
  h.no_selection (by simp [selection,action])

theorem Admitted.not_display (h : Admitted s input t e) (other : ∀ b, input ≠ .display b) :
    admissionActions s input = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  apply h.no_selection
  cases input <;> first | rfl | exact False.elim (other _ rfl)


open Runtime.History
open LeanGtk.Backend

variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {rt : Runtime.State σ μ lim} {out : HostOutput μ ε}
  {r : State σ μ ε ρ lim × Output μ ε} {now : Instant} {origin : Option (HostInput μ ρ)}

/-- A direct callback has no decoded menu record. -/
def beforeBudget (s : State σ μ ε ρ lim) : Option (HostInput μ ρ) → List Happening
  | none => []
  | some i => admissionActions s i

theorem Source.replay (src : Source s origin rt e) {prior : List Happening}
    (history : s.runtime.host.route.activation = Activation.State.history lim prior)
    (sync : s.runtime.host.route.activation.now = s.runtime.host.clock.now) :
    rt.host.route.activation = Activation.State.history lim (prior ++ beforeBudget s origin) ∧
    rt.host.route.activation.now = rt.host.clock.now ∧ rt.host.clock = s.runtime.host.clock := by
  cases src with
  | admitted h => exact ⟨h.replay history,h.sync sync,h.keeps.2.2.2.1⟩
  | deliver msg h _ _ _ =>
    have eq := h.replay history
    exact ⟨eq,h.sync sync,h.keeps.2.2.2.1⟩
  | give | tell | paste => exact ⟨by simpa [beforeBudget] using history,sync,rfl⟩

/-- Menu-aware actions of a real budget, excluding the preceding
admission. Publication adds the post-issue scheduler sample. -/
def budgetActions (entry : Entry σ μ ε ρ lim) : List Happening :=
  (match entry.input with
    | .clock time => [Happening.clock (entry.prior.host.clock.tick time).now]
    | .native raw => Happening.clock entry.prior.host.clock.now ::
        (Validator.run lim entry.prior.host.route.stream [raw]).events.map Happening.input
    | _ => []) ++
  if entry.output.published then [.clock (inputNow entry.prior entry.input)] else []

private theorem budget_fold (entry : Entry σ μ ε ρ lim) (a : Activation.State) :
    (budgetActions entry).foldl (Activation.State.after lim) a =
    entry.actions.foldl (Activation.Trace.advance lim) a := by
  simp only [budgetActions,Entry.actions,stepActions,List.foldl_append]
  cases entry.input <;> cases entry.output.published <;>
    simp only [inputActions,Bool.false_eq_true,↓reduceIte,List.foldl_cons,List.foldl_nil,
      List.foldl_map,Activation.State.after,Activation.Trace.advance]

/-- An induction boundary for single-window histories with menu choices.
The prior full report supplies the deferred commands and scheduled input. -/
structure Boundary (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (now : Instant)
    (s : State σ μ ε ρ lim) (actions : List Happening) (last : HostOutput μ ε) : Prop where
  bound : s.bound p mode
  time : s.origin = now
  ledger : s.runtime.host.route.activation = Activation.State.history lim actions
  sync : s.runtime.host.route.activation.now = s.runtime.host.clock.now
  suffix : s.deferred = last.retryCommands
  pending : s.continuation = Runtime.continuation s.runtime last

variable {entry : Entry σ μ ε ρ lim} {actions : List Happening}

/-- The clock and ledger of the exact runtime budget survive commit,
even when geometry rolls back or the service configuration changes. -/
theorem Committed.boundary (done : Committed p mode now entry.result entry.output r)
    (real : entry.Actual mode p)
    (history : entry.prior.host.route.activation = Activation.State.history lim actions)
    (sync : entry.prior.host.route.activation.now = entry.prior.host.clock.now) :
    Boundary p mode now r.1 (actions ++ budgetActions entry) entry.output := by
  have delta := step_actions mode p entry.prior entry.input entry.commands
  have clocks := step_sync mode p entry.prior entry.input entry.commands sync
  unfold Entry.Actual at real
  rw [real] at delta clocks
  refine ⟨done.bound,done.time,?_,by rw [done.host]; exact clocks.1,done.suffix,done.next⟩
  rw [done.host,delta.2.2,history]
  unfold Activation.State.history
  rw [List.foldl_append,budget_fold]
  rfl


theorem Boundary.adjust (h : Boundary p mode now s actions out) (change : Adjustment s t) :
    Boundary p mode now t actions out := by
  cases change <;>
    exact ⟨h.bound,h.time,h.ledger,h.sync,h.suffix,h.pending⟩

/-- The real startup budget starts at time zero with the program's own
model and commands. The native epoch is stored independently. -/
theorem mac_initial {cfg : Config μ lim} {geometry : ByteArray} {services : Service.Config σ μ}
    (h : start p cfg geometry mode now services = .ok r) :
    ∃ config : Runtime.Config μ lim, ∃ initial report,
      let first : Entry σ μ ε ρ lim := ⟨seed config p.init.1,.pump,p.init.2,initial,report⟩
      Runtime.startWith mode p config = (initial,report) ∧
      Run p config mode p.init.1 p.init.2 initial report [first] ∧
      Committed p mode now initial report r ∧
      Boundary p mode now r.1 (budgetActions first) report := by
  obtain ⟨config,initial,report,ok,c⟩ := start_committed h
  let first : Entry σ μ ε ρ lim := ⟨seed config p.init.1,.pump,p.init.2,initial,report⟩
  exact ⟨config,initial,report,ok,Run.startWith p config mode ok,c,
    c.boundary (entry := first) (actions := []) ok rfl rfl⟩

/-- Real admission or direct callback followed by a single exact budget.
Use the previous full report, never the stripped native projection, to
retry commands. Admission actions precede the validator batch. -/
theorem State.Turn.progress (turn : s.Turn r) (prior : Boundary p mode now s actions out) :
    ∃ (origin : Option (HostInput μ ρ)) (entry : Entry σ μ ε ρ lim),
      Source s origin entry.prior entry.input ∧
      entry.commands = out.retryCommands ∧ entry.Actual mode p ∧
      Committed p mode now entry.result entry.output r ∧
      entry.prior.host.route.activation =
        Activation.State.history lim (actions ++ beforeBudget s origin) ∧
      entry.prior.host.clock = s.runtime.host.clock ∧
      r.1.runtime.host.clock.now = inputNow entry.prior entry.input ∧
      Boundary p mode now r.1 (actions ++ beforeBudget s origin ++ budgetActions entry)
        entry.output := by
  obtain ⟨origin,rt,i,next,report,src,real,done⟩ := turn.budget prior.bound
  let entry : Entry σ μ ε ρ lim := ⟨rt,i,s.deferred,next,report⟩
  obtain ⟨base,sync,clock⟩ := src.replay prior.ledger prior.sync
  rw [prior.time] at done
  have delta := step_actions mode p rt i s.deferred
  rw [real] at delta
  exact ⟨origin,entry,src,prior.suffix,real,done,base,clock,by rw [done.host]; exact delta.1,
    done.boundary (entry := entry) real base sync⟩

/-- One step of conservation including rejected commands and retries. -/
theorem State.Turn.commands (turn : s.Turn r) (prior : Boundary p mode now s actions out) :
    ∃ (origin : Option (HostInput μ ρ)) (entry : Entry σ μ ε ρ lim),
      Source s origin entry.prior entry.input ∧ entry.Actual mode p ∧
      Committed p mode now entry.result entry.output r ∧
      entry.decided ++ r.1.deferred = s.deferred ++ entry.created mode p := by
  obtain ⟨origin,entry,src,retry,actual,c,_⟩ := turn.progress prior
  refine ⟨origin,entry,src,actual,c,?_⟩
  rw [c.suffix,actual.commands,retry,prior.suffix]


/-- Refusal diagnostics can accompany ordinary budget work, but admission
of such a refused record never authorizes a menu choice. -/
theorem Admitted.refusal (h : Admitted s input t e) (refused : t.refused ≠ []) :
    admissionActions s input = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  cases sel : selection s input with
  | none => exact h.no_selection sel
  | some value =>
    obtain ⟨rev,item,why⟩ := value
    obtain ⟨b,rfl,action,on,read⟩ := selection_iff.mp sel
    cases late : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        rev item why with
    | none => exact (h.missing action on read late).2.2
    | some pair =>
      obtain ⟨ledger,msg⟩ := pair
      have result := h.menu action on read
      rw [late] at result
      obtain ⟨_,rfl,_⟩ := result
      exact False.elim (refused rfl)

/-- Direct delivery, paste and fullscreen messages cannot manufacture
a native validator event. Only admission or a raw give can do so. -/
theorem Source.native {raw : RawEvent} (src : Source s origin rt (.native raw)) :
    (∃ i t, origin = some i ∧ Admitted s i t (.native raw) ∧ rt = t.runtime) ∨
    (origin = none ∧ rt = s.runtime) := by
  cases src with
  | admitted ok => exact .inl ⟨_,_,rfl,ok,rfl⟩
  | give => exact .inr ⟨rfl,rfl⟩
  | deliver _ ok idle empty _ => exact nomatch ok.pump_idle idle empty

theorem Reported.records {visible : Output μ ε} {report : HostOutput μ ε}
    (h : Reported out visible) (mem : report ∈ visible.outputs) :
    report.records = out.records ∧ report.events = out.events ∧
    report.processed = out.processed ∧ report.errors = out.errors ∧ report.published = out.published := by
  obtain ⟨present,eq⟩ := h
  rw [eq] at mem
  simp only [Array.mem_singleton] at mem
  subst report
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end LeanGtk.Mac.Backend

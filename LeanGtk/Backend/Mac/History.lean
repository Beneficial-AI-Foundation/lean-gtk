import LeanGtk.App.NativeHistory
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


/-! ## Initialized histories of the single AppKit window -/

/-- A visible result of initialization or one successful callback. The
actual callback argument distinguishes otherwise identical results. -/
abbrev Return (μ ε ρ : Type) := Option (Call μ ρ) × Output μ ε

/-- Host projection. Errors do not expose a new budget. A caller retaining
the last immutable state can still be analyzed after a refused attempt. -/
inductive Calls (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (now : Instant) (services : Service.Config σ μ) :
    State σ μ ε ρ lim → List (Return μ ε ρ) → Prop where
  | start {geometry result} : Backend.start p cfg geometry mode now services = .ok result →
      Calls p cfg mode now services result.1 [(none,result.2)]
  | turn {old log result} {call : Call μ ρ} : Calls p cfg mode now services old log →
      call.perform old = .ok result →
      Calls p cfg mode now services result.1 (log ++ [(some call,result.2)])
  | adjust {old log next} : Calls p cfg mode now services old log → Adjustment old next →
      Calls p cfg mode now services next log
  | failed {old log err} {call : Call μ ρ} : Calls p cfg mode now services old log →
      call.perform old = .error err → Calls p cfg mode now services old log

/-- One full budget including its source, private report and public return. -/
structure Record (σ μ ε ρ : Type) (lim : Limits) where
  source : Option (State σ μ ε ρ lim × Call μ ρ)
  entry : Entry σ μ ε ρ lim
  result : State σ μ ε ρ lim × Output μ ε

variable {cfg : Config μ lim} {services : Service.Config σ μ}
  {log : List (Return μ ε ρ)} {records pre post : List (Record σ μ ε ρ lim)}
  {item : Record σ μ ε ρ lim}

def Record.visible (x : Record σ μ ε ρ lim) : Return μ ε ρ :=
  (x.source.map Prod.snd,x.result.2)

def Record.admission (x : Record σ μ ε ρ lim) : List Happening :=
  match x.source with
  | none => []
  | some (prior,call) => beforeBudget prior call.origin

def Record.changes (x : Record σ μ ε ρ lim) := x.admission ++ budgetActions x.entry

/-- A refinement recording the unstripped output of each actual call.
Only driver adjustments leave the list unchanged. -/
inductive Path (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (now : Instant) (services : Service.Config σ μ) :
    State σ μ ε ρ lim → List (Record σ μ ε ρ lim) → Prop where
  | start {geometry result config initial report}
      (ok : Backend.start p cfg geometry mode now services = .ok result)
      (actual : Runtime.startWith mode p config = (initial,report))
      (done : Committed p mode now initial report result) :
      Path p cfg mode now services result.1
        [⟨none,⟨seed config p.init.1,.pump,p.init.2,initial,report⟩,result⟩]
  | turn {old earlier result} {call : Call μ ρ} {x : Entry σ μ ε ρ lim}
      (prior : Path p cfg mode now services old earlier)
      (ok : call.perform old = .ok result)
      (src : Source old call.origin x.prior x.input)
      (input : call.enters old x.prior x.input)
      (retry : x.commands = old.deferred)
      (actual : x.Actual mode p)
      (done : Committed p mode now x.result x.output result) :
      Path p cfg mode now services result.1 (earlier ++ [⟨some (old,call),x,result⟩])
  | adjust {old earlier next} (prior : Path p cfg mode now services old earlier)
      (change : Adjustment old next) : Path p cfg mode now services next earlier

theorem Path.boundary (path : Path p cfg mode now services s records) :
    ∃ last, Boundary p mode now s (records.flatMap Record.changes) last := by
  induction path with
  | @start _ result config initial report _ actual done =>
    let first : Entry σ μ ε ρ lim := ⟨seed config p.init.1,.pump,p.init.2,initial,report⟩
    refine ⟨report,?_⟩
    rw [List.flatMap_singleton]
    exact done.boundary (entry := first) (actions := []) actual rfl rfl
  | @turn old earlier result call x _ _ src _ _ actual done ih =>
    obtain ⟨last,prior⟩ := ih
    obtain ⟨base,sync,_⟩ := src.replay prior.ledger prior.sync
    refine ⟨x.output,?_⟩
    rw [List.flatMap_append,List.flatMap_singleton,Record.changes,← List.append_assoc]
    exact done.boundary (entry := x) actual base sync
  | adjust _ change ih =>
    obtain ⟨last,prior⟩ := ih
    exact ⟨last,prior.adjust change⟩

theorem Calls.path (calls : Calls p cfg mode now services s log) :
    ∃ records, Path p cfg mode now services s records ∧ records.map Record.visible = log := by
  induction calls with
  | start ok =>
    obtain ⟨conf,initial,report,actual,_,done,_⟩ := mac_initial ok
    exact ⟨_,.start ok actual done,rfl⟩
  | @turn old earlier result call _ ok ih =>
    obtain ⟨records,path,rfl⟩ := ih
    obtain ⟨_,h⟩ := path.boundary
    obtain ⟨prior,i,next,report,src,enters,actual,c⟩ := Call.budget ok h.bound
    rw [h.time] at c
    let x : Entry σ μ ε ρ lim := ⟨prior,i,old.deferred,next,report⟩
    exact ⟨_,.turn (x := x) path ok src enters rfl actual c,by rw [List.map_append]; rfl⟩
  | adjust _ change ih =>
    obtain ⟨records,path,seen⟩ := ih
    exact ⟨_,path.adjust change,seen⟩
  | failed _ _ ih => exact ih

theorem Path.ordered (path : Path p cfg mode now services s records) :
    records.flatMap (fun x => x.entry.decided) ++ s.deferred =
      p.init.2 ++ records.flatMap (fun x => x.entry.created mode p) := by
  induction path with
  | @start _ result config initial report _ actual done =>
    rw [done.suffix,List.flatMap_singleton,List.flatMap_singleton]
    exact Entry.Actual.commands (mode := mode) (p := p)
      (entry := ⟨seed config p.init.1,.pump,p.init.2,initial,report⟩) actual
  | @turn old earlier result call x _ _ _ _ retry actual done ih =>
    simp only [List.flatMap_append,List.flatMap_singleton,done.suffix,List.append_assoc]
    rw [actual.commands,retry,← List.append_assoc,ih,List.append_assoc]
  | adjust _ change ih => rw [change.keeps.2.2.2.2.2.2]; exact ih

theorem Path.prefix (path : Path p cfg mode now services s records)
    (cut : pre ++ [item] <+: records) :
    Path p cfg mode now services item.result.1 (pre ++ [item]) := by
  induction path with
  | @start _ result config initial report ok actual done =>
    let first : Record σ μ ε ρ lim :=
      ⟨none,⟨seed config p.init.1,.pump,p.init.2,initial,report⟩,result⟩
    change pre ++ [item] <+: [] ++ [first] at cut
    rw [List.prefix_concat_iff,List.append_singleton_inj] at cut
    rcases cut with ⟨rfl,rfl⟩ | bad
    · exact .start ok actual done
    · simp at bad
  | turn prior ok src input retry actual done ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at cut
    rcases cut with ⟨rfl,rfl⟩ | short
    · exact .turn prior ok src input retry actual done
    · exact ih short
  | adjust _ _ ih => exact ih cut


/-- Exact ordered prefix, with a complete output and a committed state
for the selected visible report. An adjustment emits no report. -/
theorem Path.last (path : Path p cfg mode now services s records)
    (split : records = pre ++ [item]) :
    item.entry.Actual mode p ∧
    Committed p mode now item.entry.result item.entry.output item.result ∧
    item.entry.prior.host.route.activation.now = item.entry.prior.host.clock.now ∧
    item.entry.prior.host.route.activation =
      Activation.State.history lim (pre.flatMap Record.changes ++ item.admission) := by
  induction path with
  | @start _ result config initial report _ actual c =>
    let first : Record σ μ ε ρ lim :=
      ⟨none,⟨seed config p.init.1,.pump,p.init.2,initial,report⟩,result⟩
    change [] ++ [first] = _ at split
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
    exact ⟨actual,c,rfl,rfl⟩
  | turn prior _ src _ _ real done _ =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
    obtain ⟨_,h⟩ := prior.boundary
    obtain ⟨old,sync,_⟩ := src.replay h.ledger h.sync
    exact ⟨real,done,sync,old⟩
  | adjust _ _ ih => exact ih split

variable {token : UserActivation} {time : Instant}

/-- An issued token at an exact position in a real validated event list.
The prior ledger is taken from the input state of this very budget. -/
def NativeGrant (p : Program σ μ ε ρ) (x : Entry σ μ ε ρ lim) (token : UserActivation)
    (time : Instant) : Prop :=
  ∃ raw before event after,
    x.input = .native raw ∧
    x.output.events = (Validator.run lim x.prior.host.route.stream [raw]).events ∧
    Validator.Valid lim x.prior.host.route.stream x.output.events
      (Runtime.receiveInput p x.prior x.input).state.route.stream ∧
    x.output.events = before ++ event :: after ∧ Activation.genuine event = true ∧
    let prior := (before.map Activation.Trace.Action.input).foldl
      (Activation.Trace.advance lim)
      (x.prior.host.route.activation.tick lim x.prior.host.clock.now)
    (prior.observe event).2 = some token ∧ prior.now = time

private theorem native_recorded (actual : entry.Actual mode p)
    (stored : entry.result.host.route.activation.Recorded token time) :
    entry.prior.host.route.activation.Recorded token time ∨ NativeGrant p entry token time := by
  unfold Entry.Actual at actual
  have delta := step_actions mode p entry.prior entry.input entry.commands
  rw [actual] at delta
  rw [delta.2.2] at stored
  rcases Activation.Trace.provenance _ _ stored with old | ⟨front,event,back,eq,g,hit,stamp,_⟩
  · exact .inl old
  have pos := step_position mode p entry.prior entry.input entry.commands
    (pre := front) (post := back) (e := event)
  rw [actual] at pos
  obtain ⟨raw,before,after,native,valid,stream,split,rfl,_⟩ := pos eq
  exact .inr ⟨raw,before,event,after,native,valid,stream,split,g,hit,stamp⟩

/-- The decoded menu record, the resolved current handler and its
queued message. Delayed choices use the old and current menus through
late, with the row correspondence proved by late_rows. -/
def MenuGrant (s : State σ μ ε ρ lim) (input : HostInput μ ρ)
    (entry : Entry σ μ ε ρ lim) (token : UserActivation) (time : Instant) : Prop :=
  let a := s.runtime.host.route.activation.tick lim s.runtime.host.clock.now
  ∃ rev tag current msg handler why t, input = .display (Service.menuRecord rev tag why) ∧
    Service.decode lim (Service.menuRecord rev tag why) = .ok (.menu rev tag (cause := why)) ∧
    (why = .mouse ∨ why = .key) ∧
    s.installed.resolve rev tag = some current ∧
    s.installed.target s.installed.revision current = some (msg,some handler) ∧
    s.installed.late a rev tag why = some ((a.choose why).1,handler token) ∧
    (a.choose why).2 = some token ∧ a.now = time ∧
    Admitted s input t .pump ∧ entry.input = .pump ∧ entry.prior = t.runtime ∧
    let queued := Host.enqueue {s.runtime.host with route.activation := (a.choose why).1}
      [handler token]
    queued.retry = [] ∧ t = (s.refusing []).hosted queued.state

private theorem ordinary_menu (absent : ¬ ∃ why, Happening.choice why ∈ admissionActions s input) :
    admissionActions s input = [] ∨ admissionActions s input = [.clock s.runtime.host.clock.now] := by
  simp only [admissionActions,menuActions] at absent ⊢
  repeat' split
  all_goals simp_all

private theorem admitted_recorded (h : Admitted s input t e)
    (stored : t.runtime.host.route.activation.Recorded token time)
    (prior : entry.prior = t.runtime) (sent : entry.input = e) :
    s.runtime.host.route.activation.Recorded token time ∨ MenuGrant s input entry token time := by
  by_cases choice : ∃ why, Happening.choice why ∈ admissionActions s input
  · obtain ⟨why,mem⟩ := choice
    obtain ⟨rev,tag,current,msg,f,tok,raw,_,_,decode,_,resolve,target,who,issued,_,_,late,
      ledger,_,_,rfl,queued⟩ := h.choice mem
    rw [ledger] at stored
    rcases Activation.State.choose_recorded _ why stored with old | ⟨_,hit,stamp⟩
    · exact .inl (Activation.State.tick_recorded _ _ _ old)
    cases Option.some.inj (issued.symm.trans hit)
    exact .inr ⟨rev,tag,current,msg,f,why,t,raw,decode,who,resolve,target,late,
      issued,stamp.symm,h,sent,prior,queued⟩
  rw [h.delta] at stored
  rcases ordinary_menu choice with empty | sample
  · rw [empty] at stored
    exact .inl stored
  rw [sample] at stored
  exact .inl (Activation.State.tick_recorded _ _ _ stored)


/-- Position of the issuing call and its actual cause, distinguishing
validated raw input from a menu selection. -/
def Issued (p : Program σ μ ε ρ) (records : List (Record σ μ ε ρ lim))
    (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre item post, records = pre ++ item :: post ∧
    ((NativeGrant p item.entry token time ∧
      ∃ s call, item.source = some (s,call) ∧ call.enters s item.entry.prior item.entry.input) ∨
     (∃ s i, item.source = some (s,Call.step i) ∧ MenuGrant s i item.entry token time))

theorem Issued.extend (h : Issued p records token time) (suffix : List (Record σ μ ε ρ lim)) :
    Issued p (records ++ suffix) token time := by
  obtain ⟨pre,item,post,rfl,grant⟩ := h
  exact ⟨pre,item,post ++ suffix,by simp,grant⟩

private theorem source_recorded {call : Call μ ρ}
    (src : Source s call.origin entry.prior entry.input)
    (stored : entry.prior.host.route.activation.Recorded token time) :
    s.runtime.host.route.activation.Recorded token time ∨
      ∃ i, call = .step i ∧ MenuGrant s i entry token time := by
  cases call with
  | step i =>
    have admitted : ∃ t, Admitted s i t entry.input ∧ entry.prior = t.runtime := by
      generalize entry.prior = rt at src ⊢
      cases src with
      | admitted h => exact ⟨_,h,rfl⟩
    obtain ⟨t,h,prior⟩ := admitted
    rw [prior] at stored
    rcases admitted_recorded h stored prior rfl with old | grant
    · exact .inl old
    exact .inr ⟨i,rfl,grant⟩
  | deliver | give | tell | write | paste =>
    have plain : Source s none entry.prior entry.input := src
    generalize entry.prior = rt at plain stored
    generalize entry.input = i at plain
    apply Or.inl
    cases plain with
    | deliver msg ok _ _ _ =>
      rw [(ok.not_display (by simp)).2] at stored
      exact stored
    | give | tell | paste => exact stored

theorem Path.recorded (path : Path p cfg mode now services s records)
    (stored : s.runtime.host.route.activation.Recorded token time) : Issued p records token time := by
  induction path with
  | @start _ result config initial report _ actual done =>
    rw [done.host] at stored
    let first : Entry σ μ ε ρ lim := ⟨seed config p.init.1,.pump,p.init.2,initial,report⟩
    rcases native_recorded (entry := first) (mode := mode) (p := p) actual stored with old | grant
    · exact False.elim (Activation.State.initial_empty _ _ old)
    obtain ⟨raw,_,_,_,native,_⟩ := grant
    contradiction
  | @turn old earlier result call x prior ok src selected retry real done ih =>
    rw [done.host] at stored
    rcases native_recorded real stored with prev | grant
    · rcases source_recorded (entry := x) (call := call) src prev with old | ⟨i,rfl,menu⟩
      · exact (ih old).extend _
      exact ⟨earlier,_,[],rfl,.inr ⟨_,i,rfl,menu⟩⟩
    exact ⟨earlier,_,[],rfl,.inl ⟨grant,_,_,rfl,selected⟩⟩
  | adjust _ change ih =>
    rw [change.keeps.2.2.1] at stored
    exact ih stored


/-- Authorization in the retained backend ledger, including after
interruption. Useful when checking a delayed transfer after another turn. -/
theorem Path.accepted (path : Path p cfg mode now services s records)
    (live : s.runtime.host.route.activation.accepts lim token = true) :
    ∃ time, Issued p records token time ∧ time ≤ s.runtime.host.clock.now ∧
      s.runtime.host.clock.now ≤ time + lim.activationWindow := by
  obtain ⟨_,h⟩ := path.boundary
  obtain ⟨time,stored,lo,hi⟩ := (Activation.State.accepts_iff _ _ _).mp live
  rw [← h.sync]
  exact ⟨time,path.recorded stored,lo,hi⟩

/-- Reachability, activation replay, retry conservation and an exact
input source for every accepted token at every initialized prefix. -/
theorem mac_history (calls : Calls p cfg mode now services s log) :
    ∃ records last, Path p cfg mode now services s records ∧
      records.map Record.visible = log ∧
      Boundary p mode now s (records.flatMap Record.changes) last ∧
      records.flatMap (fun x => x.entry.decided) ++ s.deferred =
        p.init.2 ++ records.flatMap (fun x => x.entry.created mode p) ∧
      ∀ token, s.runtime.host.route.activation.accepts lim token = true →
        ∃ time, Issued p records token time ∧ time ≤ s.runtime.host.clock.now ∧
          s.runtime.host.clock.now ≤ time + lim.activationWindow := by
  obtain ⟨records,path,seen⟩ := calls.path
  obtain ⟨last,h⟩ := path.boundary
  exact ⟨records,last,path,seen,h,path.ordered,fun _ => path.accepted⟩

variable {op : Privileged} {receipt : Commands.Receipt μ ε}
  {before after : List (Commands.Receipt μ ε)}

/-- The command decision, including its original position. Equal
commands and receipts are distinguished by their respective prefixes.
Use only the initialized prefix ending at this report for authorization. -/
structure Authorized (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (pre : List (Record σ μ ε ρ lim)) (item : Record σ μ ε ρ lim)
    (before : List (Commands.Receipt μ ε)) (receipt : Commands.Receipt μ ε)
    (after : List (Commands.Receipt μ ε)) (token : UserActivation) (op : Privileged) : Prop where
  position : item.entry.output.records = before ++ receipt :: after
  request : receipt.request = .privileged token op
  command : receipt.command = Cmd.guarded token op
  checked : receipt.command.check = .ok ()
  order : p.init.2 ++ (pre ++ [item]).flatMap (fun x => x.entry.created mode p) =
    (pre.flatMap (fun x => x.entry.decided) ++ (Commands.commanded before).map Commands.Receipt.command) ++
      Cmd.guarded token op ::
        ((Commands.commanded after).map Commands.Receipt.command ++ item.result.1.deferred)
  live : item.result.1.runtime.host.route.activation.accepts lim token = true
  grant : ∃ time, Issued p (pre ++ [item]) token time ∧
    time ≤ item.result.1.runtime.host.clock.now ∧
    item.result.1.runtime.host.clock.now ≤ time + lim.activationWindow

theorem Path.authorized (path : Path p cfg mode now services item.result.1 (pre ++ [item]))
    (position : item.entry.output.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token op) :
    Authorized p mode pre item before receipt after token op := by
  obtain ⟨actual,done,sync,_⟩ := path.last (pre := pre) (item := item) rfl
  have guarded := step_privileged mode p item.entry.prior item.entry.input item.entry.commands receipt
  have aligned := step_sync mode p item.entry.prior item.entry.input item.entry.commands sync
  unfold Entry.Actual at actual
  rw [actual] at guarded aligned
  obtain ⟨cmd,check,issued,_⟩ := guarded (by rw [position]; simp) req
  have live : item.result.1.runtime.host.route.activation.accepts lim token = true := by
    rw [done.host]
    exact (aligned.2 token).mpr issued
  refine ⟨position,req,cmd,check,?_,live,path.accepted live⟩
  have localEq : item.entry.decided = (Commands.commanded before).map Commands.Receipt.command ++
      Cmd.guarded token op :: (Commands.commanded after).map Commands.Receipt.command := by
    simp [Entry.decided,Commands.commanded,position,List.filter_append,req,Commands.Request.ticket?,cmd]
  rw [← path.ordered,List.flatMap_append,List.flatMap_singleton]
  simp only [localEq,List.append_assoc,List.cons_append]

/-- The exact outward handoff, even when later turns have already
expired its authority. Execution and any delayed recheck are separate. -/
theorem mac_handoff {front back : List (Return μ ε ρ)} {call : Option (Call μ ρ)}
    {visible : Output μ ε} {report : HostOutput μ ε}
    (calls : Calls p cfg mode now services s (front ++ (call,visible) :: back))
    (mem : report ∈ visible.outputs) (position : report.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token op) :
    ∃ pre item post, Path p cfg mode now services s (pre ++ item :: post) ∧
      pre.map Record.visible = front ∧ item.visible = (call,visible) ∧ post.map Record.visible = back ∧
      Path p cfg mode now services item.result.1 (pre ++ [item]) ∧
      Authorized p mode pre item before receipt after token op := by
  obtain ⟨records,path,seen⟩ := calls.path
  obtain ⟨startList,tail,split,earlier,later⟩ := List.map_eq_append_iff.mp seen
  obtain ⟨item,post,cons,here,more⟩ := List.map_eq_cons_iff.mp later
  rw [split,cons] at path
  have cut := path.prefix (pre := startList) (item := item) ⟨post,by simp⟩
  have done := (cut.last (pre := startList) (item := item) rfl).2.1
  have eq : item.result.2 = visible := congrArg Prod.snd here
  rw [← eq] at mem
  rw [(done.reported.records mem).1] at position
  exact ⟨startList,item,post,path,earlier,here,more,cut,cut.authorized position req⟩


/-- Constructor for loop branches already expressed as State.Turn. -/
theorem Calls.follow (calls : Calls p cfg mode now services s log) (turn : s.Turn r) :
    ∃ call, Calls p cfg mode now services r.1 (log ++ [(some call,r.2)]) := by
  obtain ⟨call,ok⟩ := turn.called
  exact ⟨call,calls.turn ok⟩

/-- Relate the worker's sample to the original launch epoch, even after
interruptions, adjustments and late transfers. -/
theorem Path.sample {sample : Instant} {clock : Transfer.Clock lim}
    (path : Path p cfg mode now services s records)
    (read : s.transferClock sample = .ok clock) :
    s.runtime.closed = false ∧ s.runtime.closing = false ∧
    now + s.runtime.host.clock.now ≤ sample ∧ sample ≤ 0xffffffffffffffff ∧
    clock.epoch = now ∧ clock.ledger = s.runtime.host.route.activation.tick lim (sample - now) ∧
    clock.ledger.now = sample - now := by
  obtain ⟨_,h⟩ := path.boundary
  rw [← h.time]
  simp only [State.transferClock,Transfer.clock,Transfer.sample,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at read
  repeat' split at read
  all_goals first | contradiction | skip
  rename_i active valid
  simp at active valid
  cases read
  refine ⟨active.1.1,active.1.2,active.2,valid.2,rfl,rfl,?_⟩
  change max s.runtime.host.route.activation.now (sample - s.origin) = _
  rw [Nat.max_eq_right]
  unfold State.origin
  omega

/-- Deadline availability on the fresh worker sample produces an
initialized mint, independent of the earlier issue check. -/
theorem Path.deadline {sample deadline : Instant} {clock : Transfer.Clock lim}
    (path : Path p cfg mode now services s records)
    (read : s.transferClock sample = .ok clock)
    (found : clock.ledger.deadline? lim token = some deadline) :
    ∃ time, Issued p records token time ∧ deadline = time + lim.activationWindow ∧
      now + time ≤ sample ∧ sample ≤ now + deadline := by
  obtain ⟨_,_,lo,_,_,ledger,stamp⟩ := path.sample read
  obtain ⟨time,stored,before,after,eq⟩ := clock.ledger.deadline_recorded lim token found
  rw [ledger] at stored
  rw [stamp] at before after
  have enough : now ≤ sample := Nat.le_trans (Nat.le_add_right _ _) lo
  change (time : Nat) ≤ (sample : Nat) - now at before
  unfold Instant at *
  exact ⟨time,path.recorded (Activation.State.tick_recorded _ _ _ stored),eq,by omega,by omega⟩

/-- Successful authorization ties the native absolute expiry to the
sampled runtime and actual issuer. Receipt queue correspondence and
physical execution remain separate obligations for the driver. -/
theorem Calls.transfer_authorized {sample : Instant} {expires : UInt64} {clock : Transfer.Clock lim}
    (calls : Calls p cfg mode now services s log)
    (read : s.transferClock sample = .ok clock)
    (authorized : clock.authorize receipt token op = .ok expires) :
    ∃ records time, Path p cfg mode now services s records ∧ records.map Record.visible = log ∧
      Issued p records token time ∧ now + time ≤ sample ∧ sample ≤ expires.toNat ∧
      expires.toNat = now + (time + lim.activationWindow) := by
  obtain ⟨records,path,seen⟩ := calls.path
  obtain ⟨_,_,lo,_,epoch,ledger,stamp⟩ := path.sample read
  obtain ⟨time,stored,before,after,expiry⟩ := clock.authorize_recorded receipt token op expires authorized
  rw [ledger] at stored
  rw [stamp] at before after
  have enough : now ≤ sample := Nat.le_trans (Nat.le_add_right _ _) lo
  change (time : Nat) ≤ (sample : Nat) - now at before
  unfold Instant at *
  rw [epoch] at expiry
  exact ⟨records,time,path,seen,path.recorded (Activation.State.tick_recorded _ _ _ stored),
    by omega,by omega,expiry⟩

/-! ## What a program can make the window keep (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- After every turn and every change between turns, what a window in use keeps is within the limits. -/
theorem Path.fits (path : Path p cfg mode now services s records) (use : s.running = true) :
    Runtime.Fits s.runtime s.deferred s.leftover := by
  induction path with
  | start _ _ done => exact done.fits use
  | turn _ _ _ _ _ _ done _ => exact done.fits use
  | adjust _ change ih =>
    have f := ih (change.running ▸ use)
    obtain ⟨_,_,ledger,_,_,next,same⟩ := change.keeps
    exact ⟨same ▸ f.count,same ▸ f.bytes,by rw [ledger]; exact f.activations,
      (congrArg (fun x => (HostInput.leftover x).length ≤ lim.nodes) next).mpr f.messages,
      by rw [change.subscriptions]; exact f.subscriptions⟩

/-- Every successful call moves the queue: `Runtime.Native.Feed.Moves`. -/
theorem Path.moves (path : Path p cfg mode now services s records) {call : Call μ ρ}
    {r : State σ μ ε ρ lim × Output μ ε} (ok : call.perform s = .ok r) :
    ∃ prior i, call.enters s prior i ∧ (Runtime.Native.Feed.input i).Moves mode p prior s.deferred r.1.deferred := by
  obtain ⟨_,h⟩ := path.boundary
  obtain ⟨prior,i,next,report,_,enters,actual,c⟩ := Call.budget ok h.bound
  refine ⟨prior,i,enters,?_⟩
  have h := Runtime.Native.Feed.run_progress mode p prior s.deferred (.input i)
  rw [Runtime.Native.Feed.run_input,actual] at h
  rw [c.suffix]
  exact h

end LeanGtk.Mac.Backend

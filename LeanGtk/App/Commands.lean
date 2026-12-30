import LeanGtk.App.Program
import LeanGtk.App.ScrollMotion
import LeanGtk.App.Scheduler
import LeanGtk.Tree.Lifecycle

/-!
# Ordered runtime commands (Plan.md §3.3, §4.7 V-2 and V-10, §4.11 C-1 and C-2)

One receipt per processed command, including refusals. Capacity exhaustion stops
at the first blocked command and returns the entire untouched suffix for retry.
Retry uses the same owner and the current clock and activation ledger. Tasks
and host effects have independent monotone ID spaces. The host acknowledges
a fire-and-forget effect without a response to release its pending slot.
-/

namespace LeanGtk.Commands

variable {σ μ ε ρ : Type} {lim : Limits}

/-! ## What a program can make a session keep

`Limits.commands` and `Limits.commandBytes` bound the commands of a session by number and by the text
in them (`docs/resource-bounds.md`). The size of an application effect, of a message and of what a
function has captured cannot be measured: these are values of any type. -/

/-- The UTF-8 bytes of the text in a command. A string knows its size, so nothing is read. An effect, a
message and a function count as nothing. -/
def bytes : Cmd μ ε → Nat
  | .clipboardWrite _ text | .openURI _ text | .removeNotification _ text | .startDrag _ text
  | .announce text => text.utf8ByteSize
  | .notify _ r => r.id.utf8ByteSize + r.title.utf8ByteSize + r.body.utf8ByteSize
  | .openDialog _ r => r.types.foldl (fun n t => n + t.utf8ByteSize) r.title.utf8ByteSize
  | .app _ | .task _ | .after .. | .clipboardRead _ | .focus _ | .scrollTo .. | .closeWindow | .quit => 0

/-- Commands by number and by their text. -/
structure Load where
  count : Nat := 0
  bytes : Nat := 0
  deriving DecidableEq, Repr

namespace Load

/-- With one more command. -/
def add (l : Load) (c : Cmd μ ε) : Load := ⟨l.count+1,l.bytes + Commands.bytes c⟩

/-- Without one command that was counted. -/
def drop (l : Load) (c : Cmd μ ε) : Load := ⟨l.count-1,l.bytes - Commands.bytes c⟩

/-- The load of a list of commands. -/
def of (cs : List (Cmd μ ε)) : Load := ⟨cs.length,(cs.map Commands.bytes).sum⟩

/-- Adding one command after the other gives the load of all. -/
theorem foldl_add (l : Load) (cs : List (Cmd μ ε)) :
    cs.foldl add l = ⟨l.count + (of cs).count,l.bytes + (of cs).bytes⟩ := by
  induction cs generalizing l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    simp only [add,of,List.length_cons,List.map_cons,List.sum_cons]
    congr 1 <;> omega

/-- Two lists together. -/
theorem of_append (a b : List (Cmd μ ε)) :
    of (a ++ b) = ⟨(of a).count + (of b).count,(of a).bytes + (of b).bytes⟩ := by
  simp [of]

/-- One command more at the end. -/
theorem of_concat (cs : List (Cmd μ ε)) (c : Cmd μ ε) : of (cs ++ [c]) = (of cs).add c := by
  simp [of,add]

/-- The first command of a list can be taken out of its load. -/
theorem drop_cons (c : Cmd μ ε) (cs : List (Cmd μ ε)) : (of (c :: cs)).drop c = of cs := by
  simp [of,drop]

/-- Two loads together. -/
def plus (a b : Load) : Load := ⟨a.count+b.count,a.bytes+b.bytes⟩

/-- Taking out the commands of the front, one after the other, leaves the load of the rest. -/
theorem foldl_drop (front rest : List (Cmd μ ε)) : front.foldl drop (of (front ++ rest)) = of rest := by
  induction front with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons,List.cons_append,drop_cons,ih]

/-- Both numbers are within the limits. A load over them is refused, never cut. -/
def check (l : Load) (lim : Limits) : Result Unit := do
  lim.check .commands l.count
  lim.check .commandBytes l.bytes

/-- When the check passes. -/
theorem check_iff (l : Load) (lim : Limits) :
    l.check lim = .ok () ↔ l.count ≤ lim.commands ∧ l.bytes ≤ lim.commandBytes := by
  simp only [check,bind,Except.bind]
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i first
      exact ⟨(Limits.check_eq_ok_iff ..).mp first,(Limits.check_eq_ok_iff ..).mp ok⟩
  · intro h
    rw [(Limits.check_eq_ok_iff lim .commands l.count).mpr h.1]
    exact (Limits.check_eq_ok_iff lim .commandBytes l.bytes).mpr h.2

end Load

/-- What a turn asks its host to keep, in numbers. `messages` found no room in the queue, `activations` are those
of the window with the most, and `subscriptions` is the largest `Sub.total` of a list. -/
structure Demand where
  load : Load
  activations : Nat
  messages : Nat
  subscriptions : Nat

/-- The limits for it. The first one that is exceeded is the error. -/
def Demand.check (d : Demand) (lim : Limits) : Result Unit := do
  d.load.check lim
  lim.check .activations d.activations
  lim.check .nodes d.messages
  lim.check .nodes d.subscriptions

/-- When a demand is within the limits. -/
theorem Demand.check_iff (d : Demand) (lim : Limits) : d.check lim = .ok () ↔
    d.load.count ≤ lim.commands ∧ d.load.bytes ≤ lim.commandBytes ∧ d.activations ≤ lim.activations ∧
      d.messages ≤ lim.nodes ∧ d.subscriptions ≤ lim.nodes := by
  have one (r : Result Unit) (f : Unit → Result Unit) : (r >>= f) = .ok () ↔ r = .ok () ∧ f () = .ok () := by
    cases r <;> simp [bind,Except.bind]
  unfold check
  rw [one,one,one,Load.check_iff,Limits.check_eq_ok_iff,Limits.check_eq_ok_iff,Limits.check_eq_ok_iff,and_assoc]
  exact Iff.rfl

/-- A refusal is a limit error that says which limit, and it is right. -/
theorem Demand.check_error {d : Demand} {lim : Limits} {e : Error} (failed : d.check lim = .error e) :
    ∃ kind n, e = .limitExceeded kind n (lim.get kind) ∧ lim.get kind < n ∧
      (kind = .commands ∨ kind = .commandBytes ∨ kind = .activations ∨ kind = .nodes) := by
  have one (r : Result Unit) (f : Unit → Result Unit) (h : (r >>= f) = .error e) :
      r = .error e ∨ f () = .error e := by
    cases r with
    | error => exact .inl h
    | ok => exact .inr h
  unfold check at failed
  rcases one _ _ failed with first | failed
  · rcases one _ _ first with count | bytes
    · obtain ⟨rfl,over⟩ := Limits.check_eq_error count
      exact ⟨_,_,rfl,over,.inl rfl⟩
    · obtain ⟨rfl,over⟩ := Limits.check_eq_error bytes
      exact ⟨_,_,rfl,over,.inr (.inl rfl)⟩
  rcases one _ _ failed with active | failed
  · obtain ⟨rfl,over⟩ := Limits.check_eq_error active
    exact ⟨_,_,rfl,over,.inr (.inr (.inl rfl))⟩
  rcases one _ _ failed with messages | subs
  · obtain ⟨rfl,over⟩ := Limits.check_eq_error messages
    exact ⟨_,_,rfl,over,.inr (.inr (.inr rfl))⟩
  · obtain ⟨rfl,over⟩ := Limits.check_eq_error subs
    exact ⟨_,_,rfl,over,.inr (.inr (.inr rfl))⟩

/-- A window-wide task has no local owner. A scoped job carries its birth generation. -/
structure Job where
  id : TaskId
  owner : Option Lifecycle.Owner
  deriving DecidableEq, Repr

/-- Timers and pending completions are individually bounded by the runtime queue limit. -/
structure State (μ : Type) (lim : Limits) where
  timers : Scheduler.Timers lim μ := {}
  nextTask : TaskId := 0
  nextEffect : EffectId := 0
  jobs : List Job := []
  effects : List EffectId := []
  jobsBound : jobs.length ≤ lim.eventQueue := by simp
  effectsBound : effects.length ≤ lim.eventQueue := by simp

/-- Runtime decisions in command order. A timer receipt confirms registration.
A refused request is diagnostic data only and confers no host authority. -/
inductive Request (μ ε : Type) where
  | app (id : EffectId) (effect : ε)
  | task (id : TaskId) (job : Task μ)
  | scheduled (due : Instant)
  | privileged (token : UserActivation) (op : Privileged)
  | clipboardRead (reply : String → μ)
  /-- The user pressed the paste key in a text field. Read the text of the clipboard and give it back
  as `HostInput.pasted ticket text`. No `Cmd` makes this request (`issue_ticket`). A host that cannot
  answer leaves it: the next press asks again, with another ticket. -/
  | fieldPaste (ticket : Nat)
  | focus (id : NodeId)
  | scrollTo (request : ScrollMotion.Request)
  | announce (text : String)
  | closeWindow
  | quit
  | denied (reason : Error)

/-- The original request paired with its execution-time decision. -/
structure Receipt (μ ε : Type) where
  command : Cmd μ ε
  request : Request μ ε

/-- The ticket of a paste into a text field, `none` for every request that a command made. -/
def Request.ticket? : Request μ ε → Option Nat
  | .fieldPaste ticket => some ticket
  | _ => none

/-- The receipt of a paste into a text field. No program issued a command for it, so an announcement of
nothing stands in the place of the command. A host carries out the request, never the command. -/
def Receipt.paste (ticket : Nat) : Receipt μ ε := ⟨.announce "",.fieldPaste ticket⟩

/-- The receipts of commands, without the pastes into text fields. -/
def commanded (records : List (Receipt μ ε)) : List (Receipt μ ε) :=
  records.filter (·.request.ticket?.isNone)

/-- A load without the commands of these receipts. A paste into a text field was never counted, so it is not
taken out. -/
def Load.settle (l : Load) (records : List (Receipt μ ε)) : Load :=
  records.foldl (fun l r => if r.request.ticket?.isNone then l.drop r.command else l) l

/-- That takes out exactly the receipts of commands. -/
theorem Load.settle_eq (l : Load) (records : List (Receipt μ ε)) :
    l.settle records = ((commanded records).map Receipt.command).foldl drop l := by
  induction records generalizing l with
  | nil => rfl
  | cons r rs ih =>
    unfold settle at ih ⊢
    rw [List.foldl_cons,ih]
    unfold commanded
    rw [List.filter_cons]
    split <;> simp_all

/-- Return the unprocessed suffix to the producer on backpressure. -/
structure Output (μ ε : Type) (lim : Limits) where
  state : State μ lim
  records : List (Receipt μ ε)
  retry : List (Cmd μ ε)
  owner : Option Lifecycle.Owner

/-- Original commands in input order, including refused and deferred requests. -/
def Output.commands (out : Output μ ε lim) : List (Cmd μ ε) :=
  out.records.map Receipt.command ++ out.retry

/-- Extract the host effect and its fresh identifier. -/
def effect? : Request μ ε → Option (EffectId × ε)
  | .app id e => some (id,e)
  | _ => none

/-- The task ID and deferred computation in a host decision. -/
def task? : Request μ ε → Option (TaskId × Task μ)
  | .task id job => some (id,job)
  | _ => none

/-- Forward only accepted application effects, in their issue order. -/
def Output.effects (out : Output μ ε lim) : List (EffectId × ε) :=
  out.records.filterMap fun r => effect? r.request

/-- Deferred computations, never evaluated during command processing. -/
def Output.tasks (out : Output μ ε lim) : List (TaskId × Task μ) :=
  out.records.filterMap fun r => task? r.request

/-- Focus targets for the routing layer to check against the current window. -/
def Output.focusRequests (out : Output μ ε lim) : List NodeId :=
  out.records.filterMap fun r => match r.request with
    | .focus id => some id
    | _ => none

/-- Scroll edits in issue order. An unissued suffix waits for the next budget. -/
def Output.scrollRequests (out : Output μ ε lim) : List ScrollMotion.Request :=
  out.records.filterMap fun r => match r.request with
    | .scrollTo req => some req
    | _ => none

/-- Only successful activation checks reach the privileged host channel. -/
def Output.guarded (out : Output μ ε lim) : List (UserActivation × Privileged) :=
  out.records.filterMap fun r => match r.request with
    | .privileged t op => some (t,op)
    | _ => none

/-- Explicit refusal diagnostics in command order. -/
def Output.errors (out : Output μ ε lim) : List Error :=
  out.records.filterMap fun r => match r.request with
    | .denied e => some e
    | _ => none

/-- Why commands with these receipts were denied, in command order. -/
def denials (records : List (Receipt μ ε)) : List Error :=
  records.filterMap fun r => match r.request with
    | .denied e => some e
    | _ => none

/-- Whether an error can be the refusal of a single command. An exceeded limit is a failure. -/
def refusable (e : Error) : Bool := !(e matches .limitExceeded ..)

/-- What is left of the errors when every refusal takes out one equal error. Anything that was not
reported as a refusal stays, so an error of unknown origin counts as a failure. -/
def failures (errors refused : List Error) : List Error := refused.foldl List.erase errors

/-- Taking out refusals keeps the order of the rest. -/
theorem failures_sublist (errors refused : List Error) :
    (failures errors refused).Sublist errors := by
  induction refused generalizing errors with
  | nil => exact List.Sublist.refl _
  | cons r rest ih => exact (ih (errors.erase r)).trans List.erase_sublist

/-- An error occurs among the failures as often as it was reported beyond its refusals. -/
theorem count_failures (e : Error) (errors refused : List Error) :
    (failures errors refused).count e = errors.count e - refused.count e := by
  induction refused generalizing errors with
  | nil => simp [failures]
  | cons r rest ih =>
    have step : failures errors (r :: rest) = failures (errors.erase r) rest := rfl
    rw [step,ih,List.count_erase,List.count_cons]
    omega

/-- A quit decision does not discard commands later in the batch. -/
def Output.quit (out : Output μ ε lim) : Bool :=
  out.records.any fun r => match r.request with | .quit => true | _ => false

/-- A single-window close is kept distinct from quitting the application. -/
def Output.closeWindow (out : Output μ ε lim) : Bool :=
  out.records.any fun r => match r.request with | .closeWindow => true | _ => false

/-- Check a scoped lifetime against the latest committed presentation. -/
def live (session : Lifecycle.Session μ) : Option Lifecycle.Owner → Bool
  | none => true
  | some owner => Lifecycle.owner? session owner.id == some owner

private def builtin (session : Lifecycle.Session μ) (now : Instant)
    (owner : Option Lifecycle.Owner) (s : State μ lim) :
    Builtin μ → Option (State μ lim × Request μ ε)
  | .task job =>
    if !live session owner then some (s,.denied (.notFound "task owner"))
    else if h : s.jobs.length < lim.eventQueue then
      some ({s with
        nextTask := s.nextTask + 1, jobs := ⟨s.nextTask,owner⟩ :: s.jobs,
        jobsBound := Nat.succ_le_of_lt h},.task s.nextTask job)
    else none
  | .after d msg =>
    match s.timers.after now d msg with
    | (timers,none) => some ({s with timers},.scheduled (now+d))
    | (_,some _) => none
  | .clipboardRead k => some (s,.clipboardRead k)
  | .focus id => some (s,.focus id)
  | .scrollTo id x a => some (s,.scrollTo ⟨id,x,a⟩)
  | .announce text => some (s,.announce text)
  | .closeWindow => some (s,.closeWindow)
  | .quit => some (s,.quit)

/-- Execute exactly one command. A capacity failure commits nothing. A guarded request that passed the gate
is still denied if `Cmd.check` refuses what it asks for. -/
def issue (activation : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner) (s : State μ lim) (cmd : Cmd μ ε) :
    Option (State μ lim × Request μ ε) :=
  match cmd.check,cmd.execute lim activation with
  | _,.error reason => some (s,.denied reason)
  | _,.ok (.app e) =>
    if h : s.effects.length < lim.eventQueue then
      some ({s with
        nextEffect := s.nextEffect+1,effects := s.nextEffect :: s.effects,
        effectsBound := Nat.succ_le_of_lt h},.app s.nextEffect e)
    else none
  | .ok (),.ok (.privileged token op) => some (s,.privileged token op)
  | .error reason,.ok (.privileged _ _) => some (s,.denied reason)
  | _,.ok (.builtin op) => builtin session activation.now owner s op

private def go (a : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner) (s : State μ lim) (rev : List (Receipt μ ε)) :
    List (Cmd μ ε) → Output μ ε lim
  | [] => ⟨s,rev.reverse,[],owner⟩
  | cmd :: rest =>
    match issue a session owner s cmd with
    | none => ⟨s,rev.reverse,cmd :: rest,owner⟩
    | some (next,r) => go a session owner next (⟨cmd,r⟩ :: rev) rest

/-- The table that this command needs has no free place. No other command ever waits here. -/
def Full (now : Instant) (s : State μ lim) : Cmd μ ε → Prop
  | .task _ => s.jobs.length = lim.eventQueue
  | .app _ => s.effects.length = lim.eventQueue
  | .after d msg => (s.timers.after now d msg).2.isSome = true
  | _ => False

/-- A command waits only for a place in its own table. -/
theorem issue_full {a : Activation.State} {session : Lifecycle.Session μ} {owner : Option Lifecycle.Owner}
    {s : State μ lim} {c : Cmd μ ε} (stuck : issue a session owner s c = none) : Full a.now s c := by
  cases c <;> simp only [issue,Cmd.execute,Cmd.check] at stuck
  case app =>
    split at stuck
    · contradiction
    · rename_i full; exact Nat.le_antisymm s.effectsBound (Nat.le_of_not_lt full)
  case task =>
    simp only [builtin] at stuck
    repeat' split at stuck
    all_goals first
      | contradiction
      | (rename_i full; exact Nat.le_antisymm s.jobsBound (Nat.le_of_not_lt full))
  case after d msg =>
    simp only [builtin] at stuck
    split at stuck
    · contradiction
    · rename_i full; simp [Full,full]
  all_goals
    simp only [builtin] at stuck
    repeat' split at stuck
    all_goals first | contradiction | grind

/-- Process an ordered batch, stopping only when a pending table or timer queue is full. -/
def run (activation : Activation.State) (session : Lifecycle.Session μ)
    (state : State μ lim) (cmds : List (Cmd μ ε)) (owner : Option Lifecycle.Owner := none) :
    Output μ ε lim :=
  go activation session owner state [] cmds

/-- The same for a batch of one: it comes back only if its table is full. -/
theorem run_full {a : Activation.State} {session : Lifecycle.Session μ} {owner : Option Lifecycle.Owner}
    {s : State μ lim} {c : Cmd μ ε} (stuck : (run a session s [c] owner).retry ≠ []) :
    Full a.now s c := by
  apply issue_full (session := session) (owner := owner)
  unfold run go at stuck
  split at stuck
  · assumption
  · exact absurd rfl stuck

/-- Retire a pending request exactly once, including a fire-and-forget acknowledgment. -/
def acknowledge (s : State μ lim) (id : EffectId) : State μ lim × Bool :=
  ({s with
    effects := s.effects.filter (· != id),
    effectsBound := Nat.le_trans (List.length_filter_le ..) s.effectsBound},s.effects.contains id)

/-- Unknown and duplicate host responses never reach the application. -/
def effectDone (p : Program σ μ ε ρ) (s : State μ lim) (id : EffectId) (reply : ρ) :
    State μ lim × Option μ :=
  let (next,accepted) := acknowledge s id
  (next,if accepted then p.onEffect id reply else none)

private def keepJobs (s : State μ lim) (keep : Job → Bool) : State μ lim :=
  {s with
   jobs := s.jobs.filter keep,
   jobsBound := Nat.le_trans (List.length_filter_le ..) s.jobsBound}

/-- Consume a completion once. A stale ticket cannot deliver even if the host
finishes before receiving a cancellation request. -/
def taskDone (session : Lifecycle.Session μ) (s : State μ lim) (id : TaskId) (msg : μ) :
    State μ lim × Option μ :=
  match s.jobs.find? (fun j => j.id == id) with
  | none => (s,none)
  | some j =>
    let next := keepJobs s (fun job => job.id != id)
    match j.owner with
    | none => (next,some msg)
    | some owner => (next,Lifecycle.deliver session ⟨id,owner⟩ msg)

/-- On commit, retire stale tasks and notify the host in launch order. -/
def cancelDead (session : Lifecycle.Session μ) (s : State μ lim) : State μ lim × List TaskId :=
  (keepJobs s (fun j => live session j.owner),
    (s.jobs.filterMap (fun j => if live session j.owner then none else some j.id)).reverse)

/-- On shutdown cancel even unscoped tasks, without recycling identifiers. -/
def cancelAll (s : State μ lim) : State μ lim × List TaskId :=
  ({s with jobs := [],jobsBound := by simp},(s.jobs.map Job.id).reverse)

variable (a : Activation.State) (session : Lifecycle.Session μ) (owner : Option Lifecycle.Owner)

private theorem go_rev (cs : List (Cmd μ ε)) (s : State μ lim) (rev : List (Receipt μ ε)) :
    go a session owner s rev cs =
      {run a session s cs owner with records := rev.reverse ++ (run a session s cs owner).records} := by
  induction cs generalizing s rev with
  | nil => simp [run,go]
  | cons c cs ih =>
    simp only [run,go]
    cases h : issue a session owner s c with
    | none => simp
    | some z =>
      obtain ⟨t,r⟩ := z
      simp only
      rw [ih t (⟨c,r⟩ :: rev),ih t [⟨c,r⟩]]
      simp

/-- An accepted command extends the transcript, and a blocked one stops the entire batch. -/
theorem run_cons (s : State μ lim) (c : Cmd μ ε) (cs : List (Cmd μ ε)) :
    run a session s (c :: cs) owner =
      match issue a session owner s c with
      | none => ⟨s,[],c :: cs,owner⟩
      | some (t,r) =>
        let out := run a session t cs owner
        {out with records := ⟨c,r⟩ :: out.records} := by
  unfold run
  rw [go]
  cases issue a session owner s c with
  | none => rfl
  | some z =>
    obtain ⟨t,r⟩ := z
    exact go_rev a session owner cs t [⟨c,r⟩]

/-- Reassemble the input, witness each decision and identify the blocked head on retry. -/
theorem transcript (s : State μ lim) (cs : List (Cmd μ ε)) :
    let out := run a session s cs owner
    out.commands = cs ∧ out.owner = owner ∧
    (∀ r ∈ out.records, ∃ u v : State μ lim, issue a session owner u r.command = some (v,r.request)) ∧
    (out.retry = [] ∨ ∃ c rest, out.retry = c :: rest ∧ issue a session owner out.state c = none) := by
  induction cs generalizing s with
  | nil => simp [run,go,Output.commands]
  | cons c cs ih =>
    rw [run_cons]
    cases h : issue a session owner s c with
    | none => simp [Output.commands,h]
    | some z =>
      obtain ⟨t,r⟩ := z
      obtain ⟨hc,ho,hr,ht⟩ := ih t
      refine ⟨congrArg (List.cons c) hc,ho,?_,ht⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨s,t,h⟩
      · exact hr q hq

/-- A receipt for a privileged action requires an authorization from the actual gate. -/
theorem issued_guard (s t : State μ lim) (c : Cmd μ ε) (token : UserActivation) (op : Privileged)
    (h : issue a session owner s c = some (t,.privileged token op)) :
    c.execute lim a = .ok (.privileged token op) := by
  unfold issue at h
  split at h
  · cases h
  · split at h <;> cases h
  · cases h; assumption
  · cases h
  · unfold builtin at h
    repeat' split at h
    all_goals cases h

/-- A receipt for a privileged action also passed the check of what it asks for. -/
theorem issued_check (s t : State μ lim) (c : Cmd μ ε) (token : UserActivation) (op : Privileged)
    (h : issue a session owner s c = some (t,.privileged token op)) : c.check = .ok () := by
  unfold issue at h
  split at h
  · cases h
  · split at h <;> cases h
  · assumption
  · cases h
  · unfold builtin at h
    repeat' split at h
    all_goals cases h

/-- No command makes the request to paste into a text field, so no program can ask for one. -/
theorem issue_ticket (s t : State μ lim) (c : Cmd μ ε) (r : Request μ ε)
    (h : issue a session owner s c = some (t,r)) : r.ticket? = none := by
  unfold issue at h
  repeat' split at h
  all_goals try cases h
  all_goals try rfl
  unfold builtin at h
  repeat' split at h
  all_goals cases h <;> rfl

/-- So the receipts of a run of commands have no such request. -/
theorem run_ticket (s : State μ lim) (cs : List (Cmd μ ε)) :
    ∀ r ∈ (run a session s cs owner).records, r.request.ticket? = none := by
  intro r mem
  obtain ⟨_,_,all,_⟩ := transcript a session owner s cs
  obtain ⟨_,_,made⟩ := all r mem
  exact issue_ticket a session owner _ _ _ _ made

/-- Receipts of commands followed by pastes are the receipts of commands. -/
theorem commanded_append (records : List (Receipt μ ε)) (tickets : List Nat)
    (own : ∀ r ∈ records, r.request.ticket? = none) :
    commanded (records ++ tickets.map Receipt.paste) = records := by
  unfold commanded
  rw [List.filter_append,List.filter_eq_self.mpr fun r mem => by rw [own r mem]; rfl]
  simp [Receipt.paste,Request.ticket?,List.filter_map,Function.comp_def]

/-- A projection used to compare host-visible payloads with the original application commands. -/
def appEffect : Cmd μ ε → Option ε
  | .app e => some e
  | _ => none

/-- Advance one identifier supply exactly when the request consumes an id. -/
def Advances {α : Type} (start stop : Nat) : Option (Nat × α) → Prop
  | some (id,_) => id = start ∧ stop = start+1
  | none => stop = start

/-- A decision consumes exactly one fresh identifier of its own class, if any. -/
def Assigned (s t : State μ lim) (r : Request μ ε) : Prop :=
  Advances s.nextEffect t.nextEffect (effect? r) ∧ Advances s.nextTask t.nextTask (task? r)

/-- Every admitted command satisfies the identifier and payload protocol. -/
theorem issued (s t : State μ lim) (c : Cmd μ ε) (r : Request μ ε)
    (h : issue a session owner s c = some (t,r)) :
    Assigned s t r ∧ (effect? r).map Prod.snd = appEffect c := by
  unfold issue at h
  cases he : c.execute lim a with
  | error reason =>
    have hc : appEffect c = none := by
      cases c <;> first | rfl | simp [Cmd.execute] at he
    rw [he] at h
    cases h
    simp [Assigned,Advances,effect?,task?,hc]
  | ok d =>
    rw [he] at h
    cases d with
    | app e =>
      have hc := (Cmd.execute_app ..).mp he
      simp only at h
      split at h
      · cases h; simp [Assigned,Advances,effect?,task?,hc,appEffect]
      · contradiction
    | privileged token op =>
      have hc : appEffect c = none := by
        cases c <;> first | rfl | simp [Cmd.execute] at he
      cases hk : c.check <;> rw [hk] at h <;> cases h <;> simp [Assigned,Advances,effect?,task?,hc]
    | builtin op =>
      have hc : appEffect c = none := by
        cases c <;> first | rfl | simp [Cmd.execute] at he
      simp only at h
      unfold builtin at h
      repeat' split at h
      all_goals cases h <;> simp [Assigned,Advances,effect?,task?,hc]

/-- Project a programmatic scroll command before admission. -/
def commandScroll : Cmd μ ε → Option ScrollMotion.Request
  | .scrollTo id x anim => some ⟨id,x,anim⟩
  | _ => none

private theorem projection {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Every viewport request reaches either motion or the unissued suffix,
exactly once and in the original order. -/
theorem scroll_order (s : State μ lim) (cs : List (Cmd μ ε)) :
    let out := run a session s cs owner
    out.scrollRequests ++ out.retry.filterMap commandScroll = cs.filterMap commandScroll := by
  intro out
  have tr := transcript a session owner s cs
  change _ = cs.filterMap commandScroll
  conv => rhs; rw [← tr.1, Output.commands, List.filterMap_append, List.filterMap_map]
  apply congrArg (· ++ out.retry.filterMap commandScroll)
  apply projection
  intro r hr
  obtain ⟨u,v,h⟩ := tr.2.2.1 r hr
  rcases r with ⟨c,d⟩
  cases c <;> simp only [issue,Cmd.execute,builtin] at h
  all_goals repeat' split at h
  all_goals cases h <;> first | rfl | rename_i he; split at he <;> cases he

/-- A sequence of freshly allocated identifiers, with no duplicates or gaps. -/
def Numbered {α : Type} (start stop : Nat) (xs : List (Nat × α)) : Prop :=
  xs.map Prod.fst = List.range' start xs.length ∧ stop = start + xs.length

private theorem prepend {α : Type} (start mid stop : Nat) (x : Option (Nat × α))
    (xs : List (Nat × α))
    (h : Advances start mid x)
    (hs : Numbered mid stop xs) : Numbered start stop (x.toList ++ xs) := by
  cases x with
  | none => simp only [Advances] at h; subst mid; exact hs
  | some p =>
    obtain ⟨id,v⟩ := p
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hi,he⟩ := hs
    simp [Numbered,hi,List.range'_succ]
    omega

private theorem filter_cons {α β : Type} (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  cases h : f x <;> simp [h]

/-- Both host channels allocate consecutive IDs. The application channel is
exactly the application subsequence of the admitted inputs. -/
theorem host_order (s : State μ lim) (cs : List (Cmd μ ε)) :
    let out := run a session s cs owner
    Numbered s.nextTask out.state.nextTask out.tasks ∧
    Numbered s.nextEffect out.state.nextEffect out.effects ∧
    out.effects.map Prod.snd = (out.records.map Receipt.command).filterMap appEffect := by
  induction cs generalizing s with
  | nil => simp [run,go,Numbered,Output.tasks,Output.effects]
  | cons c cs ih =>
    rw [run_cons]
    cases h : issue a session owner s c with
    | none => simp [Numbered,Output.tasks,Output.effects]
    | some z =>
      obtain ⟨t,r⟩ := z
      obtain ⟨⟨he,ht⟩,hc⟩ := issued a session owner s t c r h
      obtain ⟨hit,hie,him⟩ := ih t
      simp only [Output.effects,Output.tasks,filter_cons,List.map_cons,List.map_append]
      refine ⟨prepend _ t.nextTask _ _ _ ht hit,prepend _ t.nextEffect _ _ _ he hie,?_⟩
      rw [← hc,← Option.toList_map]
      exact congrArg (_ ++ ·) him

/-- Every guarded output has a source command authorized by the given ledger. -/
theorem guarded_source (s : State μ lim) (cs : List (Cmd μ ε)) (token : UserActivation)
    (op : Privileged) (h : (token,op) ∈ (run a session s cs owner).guarded) :
    Cmd.guarded token op ∈ cs ∧ a.accepts lim token := by
  obtain ⟨hc,_,hr,_⟩ := transcript a session owner s cs
  obtain ⟨r,hm,he⟩ := List.mem_filterMap.mp h
  have hreq : r.request = .privileged token op := by
    split at he <;> first | contradiction | cases he; assumption
  obtain ⟨u,v,hu⟩ := hr r hm
  rw [hreq] at hu
  have ha := issued_guard a session owner _ _ _ _ _ hu
  obtain ⟨heq,hacc⟩ := Cmd.execute_checked _ _ _ _ _ ha
  refine ⟨?_,hacc⟩
  rw [← heq,← hc]
  exact List.mem_append_left _ (List.mem_map_of_mem hm)

/-- A delivered completion consumes its identifier. Scoped deliveries additionally
require the same active owner generation as at launch. -/
theorem task_live (s : State μ lim) (id : TaskId) (msg : μ)
    (h : (taskDone session s id msg).2 = some msg) :
    (∃ j ∈ s.jobs, j.id = id ∧ live session j.owner) ∧
    ∀ j ∈ (taskDone session s id msg).1.jobs, j.id ≠ id := by
  unfold taskDone at *
  split at h
  · contradiction
  · rename_i j hj
    have hm := List.mem_of_find?_eq_some hj
    have hb := List.find?_some hj
    have he : j.id = id := eq_of_beq hb
    cases ho : j.owner with
    | none => exact ⟨⟨j,hm,he,by simp [live,ho]⟩,by simp [keepJobs]⟩
    | some o =>
      simp [ho,Lifecycle.deliver] at h
      exact ⟨⟨j,hm,he,by simp [live,ho,h]⟩,by simp [keepJobs]⟩

/-- Every removed task is cancelled, with no surviving job losing its registration. -/
theorem cancelled (s : State μ lim) :
    (∀ j, j ∈ (cancelDead session s).1.jobs ↔ j ∈ s.jobs ∧ live session j.owner) ∧
    ∀ id, id ∈ (cancelDead session s).2 ↔
      ∃ j ∈ s.jobs, ¬live session j.owner ∧ j.id = id := by
  constructor
  · simp [cancelDead,keepJobs]
  · intro id
    simp [cancelDead,List.mem_filterMap]

/-- Explicit acknowledgments retire identifiers even when there is no response. -/
theorem acknowledged (s : State μ lim) (id : EffectId) :
    ((acknowledge s id).2 = true ↔ id ∈ s.effects) ∧
    id ∉ (acknowledge s id).1.effects ∧ (acknowledge s id).1.nextEffect = s.nextEffect := by
  simp [acknowledge]

/-- Completion messages are forwarded without replacement or transformation. -/
theorem task_payload (s : State μ lim) (id : TaskId) (msg reply : μ)
    (h : (taskDone session s id msg).2 = some reply) : reply = msg := by
  unfold taskDone at h
  split at h
  · contradiction
  · rename_i j hj
    cases ho : j.owner <;> simp [ho,Lifecycle.deliver] at h <;> grind

/-- What waits after a try is the end of what was there before. A command at its head found its table full. If
the first command had a place, at least one command was decided. -/
theorem run_progress (a : Activation.State) (session : Lifecycle.Session μ) (owner : Option Lifecycle.Owner)
    (s : State μ lim) (cs : List (Cmd μ ε)) :
    let out := run a session s cs owner
    out.retry <:+ cs ∧ (∀ c, out.retry.head? = some c → Full a.now out.state c) ∧
    ∀ c, cs.head? = some c → ¬ Full a.now s c → out.retry.length < cs.length := by
  intro out
  obtain ⟨all,_,_,left⟩ := transcript a session owner s cs
  have suffix : out.retry <:+ cs := ⟨_,all⟩
  refine ⟨suffix,fun c head => ?_,fun c head room => ?_⟩
  · rcases left with none_ | ⟨d,rest,eq,stuck⟩
    · rw [show out.retry = [] from none_] at head; cases head
    · rw [show out.retry = d :: rest from eq] at head
      cases head
      exact issue_full stuck
  · cases cs with
    | nil => cases head
    | cons d rest =>
      cases head
      cases h : issue a session owner s c with
      | none => exact absurd (issue_full h) room
      | some z =>
        obtain ⟨t,r⟩ := z
        have eq : out.retry = (run a session t rest owner).retry := by
          show (run a session s (c :: rest) owner).retry = _
          rw [run_cons,h]
        have shorter : (run a session t rest owner).retry <:+ rest := ⟨_,(transcript a session owner t rest).1⟩
        rw [eq,List.length_cons]
        exact Nat.lt_succ_of_le shorter.length_le

/-! ## Where the messages of the timers come from (review/PLAN.md §4b.inv) -/

/-- The message that the runtime keeps for this command satisfies `Q`. Only `.after` leaves one. -/
def _root_.LeanGtk.Cmd.Gives (Q : μ → Prop) : Cmd μ ε → Prop
  | .after _ m => Q m
  | _ => True

private theorem builtin_gives {Q : μ → Prop} {session : Lifecycle.Session μ} {now : Instant}
    {owner : Option Lifecycle.Owner} {s t : State μ lim} {op : Builtin μ} {r : Request μ ε}
    (h : ∀ x ∈ s.timers.entries, Q x.message) (new : ∀ d m, op = .after d m → Q m)
    (done : builtin session now owner s op = some (t,r)) : ∀ x ∈ t.timers.entries, Q x.message := by
  cases op with
  | after d m =>
    simp only [builtin,Scheduler.Timers.after,Scheduler.Timers.offer] at done
    split at done
    · rename_i eq
      split at eq <;> cases eq
      cases done
      intro x mem
      rcases List.mem_append.mp mem with old | mem
      · exact h x old
      · cases List.mem_singleton.mp mem; exact new d m rfl
    · contradiction
  | _ =>
    simp only [builtin] at done
    repeat' split at done
    all_goals first
      | contradiction
      | (cases done; exact h)

private theorem issue_gives {Q : μ → Prop} {a : Activation.State} {session : Lifecycle.Session μ}
    {owner : Option Lifecycle.Owner} {s t : State μ lim} {c : Cmd μ ε} {r : Request μ ε}
    (h : ∀ x ∈ s.timers.entries, Q x.message) (given : c.Gives Q)
    (done : issue a session owner s c = some (t,r)) : ∀ x ∈ t.timers.entries, Q x.message := by
  unfold issue at done
  split at done
  · cases done; exact h
  · split at done <;> cases done
    exact h
  · cases done; exact h
  · cases done; exact h
  · rename_i op ok
    refine builtin_gives h (fun d m eq => ?_) done
    subst eq
    cases c <;> simp only [Cmd.execute] at ok
    all_goals first
      | (cases ok <;> exact given)
      | (split at ok <;> cases ok)
      | contradiction

/-- The timers after a batch of commands have the messages of before and those of the commands. -/
theorem run_gives {Q : μ → Prop} (a : Activation.State) (session : Lifecycle.Session μ) {s : State μ lim}
    (h : ∀ x ∈ s.timers.entries, Q x.message) {cs : List (Cmd μ ε)} (given : ∀ c ∈ cs, c.Gives Q)
    (owner : Option Lifecycle.Owner := none) :
    ∀ x ∈ (run a session s cs owner).state.timers.entries, Q x.message := by
  have all (rev : List (Receipt μ ε)) : ∀ x ∈ (go a session owner s rev cs).state.timers.entries, Q x.message := by
    induction cs generalizing s rev with
    | nil => exact h
    | cons c cs ih =>
      unfold go
      split
      · exact h
      · rename_i done
        exact ih (issue_gives h (given c (.head _)) done) (fun c mem => given c (.tail _ mem)) _
  exact all []

end LeanGtk.Commands

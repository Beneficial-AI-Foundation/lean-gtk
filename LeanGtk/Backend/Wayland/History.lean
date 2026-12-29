import LeanGtk.Backend.Wayland.Backend
import LeanGtk.App.SingleHistory

/-! # Wayland grouped input history (Plan.md §4.11 C-1, review/PLAN.md §3c)

The private pointer callback admits a whole validator batch before command
issue. The empty input regenerates cancellations. Other native events use
the single runtime path, including repeats after any queued pointer prefix.
-/

namespace LeanGtk.Wayland.Backend.History
open Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The exact validation result before any gesture routing. -/
def events (rt : Runtime.State σ μ lim) (raw : List RawEvent) : List Event :=
  if raw.isEmpty then Validator.repairs lim rt.host.route.stream
  else (Validator.run lim rt.host.route.stream raw).events

/-- The private callback's input to the runtime update, exposed separately
to compare pre-publication authorization and the published ledger. -/
def incoming (rt : Runtime.State σ μ lim) (raw : List RawEvent) : Host.Output μ lim :=
  let h := rt.dispatchHost
  let cfg := Host.routing rt.cfg.host rt.subscriptions
  let routed := if raw.isEmpty then Route.cancelPointer cfg h.route h.clock.now
    else Route.batch cfg h.route h.clock.now raw
  {Host.enqueueTransactions {h with route := routed.state} routed.emissions with
    events := routed.events,errors := routed.errors}

/-- A sample before the batch and one after issue for a published frame. -/
def actions (rt : Runtime.State σ μ lim) (raw : List RawEvent) (published : Bool) : List Action :=
  (.clock rt.host.clock.now :: (events rt raw).map Action.input) ++
    if published then [.clock rt.host.clock.now] else []

/-- The exact pre-publication ledger, from the original stream and raw input. -/
def issueLedger (rt : Runtime.State σ μ lim) (raw : List RawEvent) : Activation.State :=
  ((events rt raw).map Action.input).foldl (advance lim)
    (rt.host.route.activation.tick lim rt.host.clock.now)

/-- Validation and activation replay for either form of grouped input. -/
theorem incoming_exact (rt : Runtime.State σ μ lim) (raw : List RawEvent) :
    let input := incoming rt raw
    input.events = events rt raw ∧
    Validator.Valid lim rt.host.route.stream input.events input.state.route.stream ∧
    input.state.route.activation = issueLedger rt raw := by
  let h := rt.dispatchHost
  let cfg := Host.routing rt.cfg.host rt.subscriptions
  unfold issueLedger
  rw [List.foldl_map]
  cases raw with
  | nil =>
    have a := Route.cancelPointer_state cfg h.route h.clock.now
    exact ⟨rfl,a.1,a.2.2⟩
  | cons x xs =>
    have a := Route.batch_state cfg h.route h.clock.now (x :: xs)
    exact ⟨rfl,a.1,a.2.2⟩

/-- The production callback reports exactly the validated batch. Update,
publication failure and shutdown all preserve its contribution. -/
theorem group_actions (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε)) :
    let (next,out) := group mode p rt raw cs
    next.host.clock.now = rt.host.clock.now ∧ out.events = events rt raw ∧
    next.host.route.activation = (actions rt raw out.published).foldl (advance lim)
      rt.host.route.activation := by
  let input := incoming rt raw
  let w := Runtime.update mode p rt input cs
  let post := Runtime.publish mode p input w
  have pub := Runtime.publish_activation mode p input w
  have upd := Runtime.History.update_activation mode p rt input cs .pump .grid
  have eq : w.state.host.route.activation = issueLedger rt raw :=
    upd.2.trans (incoming_exact rt raw).2.2
  have time : w.state.host.clock.now = rt.host.clock.now := upd.1
  refine ⟨pub.1.trans time,(incoming_exact rt raw).1,?_⟩
  change post.state.host.route.activation =
    (actions rt raw post.published).foldl (advance lim) rt.host.route.activation
  rw [actions,List.foldl_append]
  change _ = (if post.published then [Action.clock rt.host.clock.now] else []).foldl
    (advance lim) (issueLedger rt raw)
  rw [← eq,← time]
  exact pub.2.trans (by split <;> rfl)

private theorem batch_time (a : Activation.State) (xs : List Event) :
    ((xs.map Action.input).foldl (advance lim) a).now = a.now := by
  induction xs generalizing a with
  | nil => rfl
  | cons e rest ih =>
    rw [List.map_cons,List.foldl_cons,ih,advance,Activation.State.observe]
    split <;> rfl

/-- Appending the actual callback preserves the runtime history invariant.
The same rule applies even when the queue has a previous command suffix. -/
theorem aligned_group {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {rt next : Runtime.State σ μ lim} {raw : List RawEvent} {cs : List (Cmd μ ε)}
    {out : HostOutput μ ε} {past : List Action} (prior : Runtime.History.Aligned rt past)
    (ok : group mode p rt raw cs = (next,out)) :
    Runtime.History.Aligned next (past ++ actions rt raw out.published) := by
  have h := group_actions mode p rt raw cs
  rw [ok] at h
  refine ⟨?_,?_⟩
  · rw [Activation.Trace.append,← prior.ledger]
    exact h.2.2
  · dsimp only at h
    rw [h.1,h.2.2,actions,List.foldl_append]
    split <;> simp only [List.foldl_cons,List.foldl_nil,advance,Activation.State.tick,batch_time,
      prior.sync,Nat.max_self]

/-- Every grouped action occurrence is a specific position in the callback's
validated report. Equal values at different positions remain distinguishable. -/
theorem group_position (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε))
    {pre post : List Action} {e : Event}
    (pos : actions rt raw (group mode p rt raw cs).2.published = pre ++ .input e :: post) :
    let out := (group mode p rt raw cs).2
    ∃ before after, out.events = events rt raw ∧
      Validator.Valid lim rt.host.route.stream out.events (incoming rt raw).state.route.stream ∧
      out.events = before ++ e :: after ∧
      pre = .clock rt.host.clock.now :: before.map Action.input ∧
      post = after.map Action.input ++ if out.published then [.clock rt.host.clock.now] else [] := by
  let out := (group mode p rt raw cs).2
  let extra : List Action := if out.published then [.clock rt.host.clock.now] else []
  change (.clock rt.host.clock.now :: (events rt raw).map Action.input) ++ extra = _ at pos
  have absent : Action.input e ∉ extra := by unfold extra; split <;> simp
  rcases List.append_eq_append_iff.mp pos with ⟨rest,_,bad⟩ | ⟨rest,head,tail⟩
  · exact False.elim (absent (by rw [bad]; simp))
  cases rest with
  | nil => exact False.elim (absent (by rw [← List.nil_append extra,← tail]; simp))
  | cons a rest =>
    simp only [List.cons_append,List.cons.injEq] at tail
    rw [← tail.1] at head
    cases pre with
    | nil => cases head
    | cons first rest =>
      simp only [List.cons_append,List.cons.injEq] at head
      obtain ⟨left,right,all,before,items⟩ := List.map_eq_append_iff.mp head.2
      obtain ⟨f,after,r,hit,last⟩ := List.map_eq_cons_iff.mp items
      cases hit
      have eq : out.events = events rt raw := (group_actions mode p rt raw cs).2.1
      have info := incoming_exact rt raw
      exact ⟨left,after,eq,by rw [eq,← info.1]; exact info.2.1,eq.trans (by rw [all,r]),
        by rw [head.1,before],tail.2.trans (by rw [last])⟩

/-- The regenerated cancellations can only be synthetic, even if the
pointer was holding multiple buttons while a pinch was open. -/
theorem cancellation_synthetic (rt : Runtime.State σ μ lim) :
    ∀ e ∈ events rt [], e.synthetic = true := by
  intro e mem
  change e ∈ Validator.repairs lim rt.host.route.stream at mem
  simp only [Validator.repairs,Validator.cancelPinch,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | last
  · rfl
  · rfl
  · split at last <;> simp at last
    subst e
    rfl

/-- Device loss can expire a token by time, but cannot issue one. -/
theorem cancellation_ledger (rt : Runtime.State σ μ lim) :
    issueLedger rt [] = rt.host.route.activation.tick lim rt.host.clock.now := by
  have neutral (xs : List Event) (all : ∀ e ∈ xs, e.synthetic = true) (a : Activation.State) :
      (xs.map Action.input).foldl (advance lim) a = a := by
    induction xs generalizing a with
    | nil => rfl
    | cons e xs ih =>
      rw [List.map_cons,List.foldl_cons,ih (fun x mem => all x (by simp [mem]))]
      simp [advance,Activation.State.observe,Activation.genuine,all e (by simp)]
  exact neutral _ (cancellation_synthetic rt) _

/-- A repeat contains only an explicitly repeating press and its optional
printed text. Neither can become part of a pointer group. -/
def Repeated (e : Event) : Prop :=
  e.synthetic = false ∧ match e.raw with
    | .key k => k.down = true ∧ k.repeat = true
    | .text (.commit _) => True
    | _ => False

private theorem translated_repeat (map : XkbKeymap) (state : XkbKeymap.State) (code : UInt32)
    (k : KeyEvent) (eq : map.translate state code true true = some k) :
    k.down = true ∧ k.repeat = true := by
  simp only [XkbKeymap.translate,bind,Option.bind_eq_some_iff,pure] at eq
  obtain ⟨_,_,_,_,_,_,_,_,last⟩ := eq
  cases last
  exact ⟨rfl,rfl⟩

private theorem keymap_repeat (map : XkbKeymap) (state : XkbKeymap.State) (code : UInt32) :
    ∀ e ∈ (map.events state code true true).map (⟨·,false⟩), Repeated e := by
  intro e mem
  unfold XkbKeymap.events at mem
  split at mem
  · simp at mem
  rename_i k eq
  simp only [List.mem_map,List.mem_cons] at mem
  obtain ⟨raw,hit,rfl⟩ := mem
  rcases hit with rfl | ⟨_,_,rfl⟩
  · exact ⟨rfl,translated_repeat _ _ _ k eq⟩
  · exact ⟨rfl,trivial⟩

/-- All events added by the actual session repeat satisfy the neutral
shape. Earlier events are preserved separately and can include gestures. -/
theorem session_repeat {s t : Session lim} {now : Instant} (ok : s.again now = .ok t) :
    ∃ added, t.events = s.events ++ added ∧ ∀ e ∈ added, Repeated e := by
  refine ⟨_,(Session.again_exact ok).1,?_⟩
  repeat' split
  all_goals first | exact keymap_repeat _ _ _ | simp

/-- The native validator preserves both the repeat bit and any printable
companion. A repeat is delivered, with no token even at command issue. -/
theorem repeat_validated (rt : Runtime.State σ μ lim) {e : Event} (rep : Repeated e) :
    (Validator.run lim rt.host.route.stream [e.raw]).events = [e] ∧
    Activation.genuine e = false ∧
    Runtime.History.issueLedger rt (HostInput.native (ρ := ρ) e.raw) =
      rt.host.route.activation.tick lim rt.host.clock.now := by
  rcases e with ⟨raw,synth⟩
  obtain ⟨rfl,kind⟩ := rep
  have exactEvent : (Validator.run lim rt.host.route.stream [raw]).events = [⟨raw,false⟩] ∧
      Activation.genuine ⟨raw,false⟩ = false := by
    cases raw <;> try contradiction
    · rename_i key
      exact ⟨rfl,by simp [Activation.genuine,show key.repeat = true from kind.2]⟩
    · rename_i text
      cases text <;> try contradiction
      exact ⟨rfl,rfl⟩
  refine ⟨exactEvent.1,exactEvent.2,?_⟩
  simp [Runtime.History.issueLedger,Runtime.History.inputActions,exactEvent.1,advance,
    Activation.State.observe,exactEvent.2]

/-- Even after a successful publication the runtime reports the repeat
exactly and can only advance time. This covers the actual single native
step with arbitrary preceding pointer history and command backlog. -/
theorem repeat_actions (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (cs : List (Cmd μ ε)) {e : Event} (rep : Repeated e) :
    let (next,out) := Runtime.stepWith mode p rt (.native e.raw) cs
    let tick := rt.host.route.activation.tick lim rt.host.clock.now
    out.events = [e] ∧ next.host.route.activation =
      if out.published then tick.tick lim rt.host.clock.now else tick := by
  have h := Runtime.History.step_actions mode p rt (.native e.raw) cs
  obtain ⟨batch,_,ledger⟩ := repeat_validated (ρ := ρ) rt rep
  dsimp only at h ⊢
  refine ⟨h.2.1.trans batch,?_⟩
  rw [h.2.2,Runtime.History.stepActions,List.foldl_append]
  unfold Runtime.History.issueLedger at ledger
  rw [ledger]
  split <;> rfl

/-- Actual command order at a group, including a retained suffix. -/
def offered (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (raw : List RawEvent) (cs : List (Cmd μ ε)) : List (Cmd μ ε) :=
  let input := incoming rt raw
  let messages := (Host.drain input.state).messages
  cs ++ (input.writes ++ (Snapshot.fold p rt.model (mode.application messages)).commands)

/-- Recover every command and check each receipt against the replayed
ledger. A paste record, if present, carries no privileged request. -/
theorem group_transcript (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε)) :
    let out := (group mode p rt raw cs).2
    let records := Commands.commanded out.records
    let session := (incoming rt raw).state.route.session
    records.map Commands.Receipt.command ++ out.retryCommands = offered mode p rt raw cs ∧
    ∀ r ∈ records, ∃ u v : Commands.State μ lim,
      Commands.issue (issueLedger rt raw) session none u r.command = some (v,r.request) := by
  let input := incoming rt raw
  let w := Runtime.update mode p rt input cs
  let post := Runtime.publish mode p input w
  let out := (group mode p rt raw cs).2
  have recs : Commands.commanded out.records = w.issued.records :=
    Commands.commanded_append w.issued.records
      (if w.issued.retry.isEmpty then ((Runtime.openPaste post.state input).toList,none)
        else ([],Runtime.openPaste post.state input)).1
      (Commands.run_ticket _ _ _ _ _)
  dsimp only
  rw [recs,← (incoming_exact rt raw).2.2]
  have t := Commands.transcript input.state.route.activation input.state.route.session none
    input.state.commands (offered mode p rt raw cs)
  exact ⟨t.1,t.2.2.1⟩

/-- A privileged request came from a matching checked, offered command
whose token was valid after the entire grouped input. -/
theorem group_privileged (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε))
    (r : Commands.Receipt μ ε) (mem : r ∈ (group mode p rt raw cs).2.records)
    {token : UserActivation} {op : Privileged} (req : r.request = .privileged token op) :
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    (issueLedger rt raw).accepts lim token = true ∧
    Cmd.guarded token op ∈ offered mode p rt raw cs := by
  have receipt : r ∈ Commands.commanded (group mode p rt raw cs).2.records :=
    List.mem_filter.mpr ⟨mem,by rw [req]; rfl⟩
  have t := group_transcript mode p rt raw cs
  obtain ⟨u,v,ran⟩ := t.2 r receipt
  rw [req] at ran
  obtain ⟨cmd,live⟩ := Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v _ _ _ ran)
  refine ⟨cmd,Commands.issued_check _ _ _ u v _ _ _ ran,live,?_⟩
  rw [← cmd,← t.1]
  exact List.mem_append_left _ (List.mem_map_of_mem receipt)

/-- The list staged by a due repeat consists of the previously buffered
pointer events in order and only then the repeat suffix. -/
theorem repeat_suffix {s t : Session lim} {now : Instant}
    (ok : s.clear.again now = .ok t) (pointerRev : List Event) :
    ∃ added, pointerRev.reverseAux t.events = pointerRev.reverse ++ added ∧
      ∀ e ∈ added, Repeated e := by
  obtain ⟨added,eq,all⟩ := session_repeat ok
  exact ⟨added,by rw [List.reverseAux_eq_append,eq]; rfl,all⟩

/-- Each qualifying event in a reported group issues a fresh token usable
after all the other events of the same group and through its deadline. -/
theorem group_mint (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε))
    (before : List Event) (e : Event) (after : List Event)
    (pos : (group mode p rt raw cs).2.events = before ++ e :: after)
    (g : Activation.genuine e = true) :
    let start := rt.host.route.activation.tick lim rt.host.clock.now
    let prior := (before.map Action.input).foldl (advance lim) start
    let ledger := issueLedger rt raw
    ∃ token, (prior.observe e).2 = some token ∧ token.serial = prior.issued ∧
      rt.host.route.activation.issued ≤ token.serial ∧ token.serial < ledger.issued ∧
      ledger.Recorded token start.now ∧ ledger.accepts lim token = true ∧
      ∀ t, t ≤ start.now + lim.activationWindow → (ledger.tick lim t).accepts lim token = true := by
  have eq : events rt raw = before ++ e :: after :=
    (group_actions mode p rt raw cs).2.1.symm.trans pos
  unfold issueLedger
  rw [eq]
  exact input_mint lim _ before e after g


/-! ## From discovery to the first runtime call -/

open LeanGtk.Backend

/-- All external operations that can return a successor of a Wayland backend. -/
inductive Call (μ ρ : Type) where
  | step (input : HostInput μ ρ)
  | keymap (bytes : ByteArray)
  | served
  | pasted (result : Result ByteArray)
  | repeated (time : Instant)

/-- Keep errors in the result. A rejected call has no successor or report. -/
def Call.invoke (s : State σ μ ε ρ lim) : Call μ ρ → Result (State σ μ ε ρ lim × Output μ ε)
  | .step input => Backend.step s input
  | .keymap bytes => Backend.keymap s bytes
  | .served => Backend.served s
  | .pasted result => Backend.pasted s result
  | .repeated time => Backend.repeated s time

/-- Only an admitted host clock can change the time origin during discovery.
A timer attempting a key repeat is a separate operation. -/
def Call.origin (epoch : Instant) : Call μ ρ → Instant
  | .step input => History.origin epoch input
  | _ => epoch

variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {cfg : Config μ lim}
  {s t : State σ μ ε ρ lim} {out : Output μ ε} {epoch : Instant}

/-- A successful discovery call cannot lower the clock origin. -/
theorem Call.monotone (epoch : Instant) (call : Call μ ρ) : epoch ≤ call.origin epoch := by
  cases call with
  | step input => cases input <;> simp [Call.origin,History.origin,Nat.le_max_left]
  | _ => exact Nat.le_refl _

/-- Pre-configure preservation for the entire external interface. -/
theorem Waiting.invoke {call : Call μ ρ} (wait : Waiting mode p cfg epoch s)
    (ok : call.invoke s = .ok (t,out)) : Arrival mode p cfg (call.origin epoch) t out := by
  cases call with
  | step input => exact wait.step ok
  | keymap bytes => exact wait.keymap ok
  | served => exact wait.served ok
  | pasted result => exact .inl (wait.pasted ok)
  | repeated now => exact .inl (wait.repeated ok)

/-- Actual finite prefixes from discovery until and including first
configuration. The sole guard before each call is absence of a runtime. -/
inductive Discovery (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (startTime : Instant) :
    List (Call μ ρ) → State σ μ ε ρ lim → Output μ ε → Prop where
  | start {s out : _} : Backend.start p cfg mode startTime = .ok (s,out) →
      Discovery mode p cfg startTime [] s out
  | call {calls s last op t out : _} : Discovery mode p cfg startTime calls s last →
      s.runtime = none → Call.invoke s op = .ok (t,out) →
      Discovery mode p cfg startTime (calls ++ [op]) t out

/-- A configured result has a runtime, ruling it out at every proper
prefix of discovery. -/
theorem Arrival.waiting (h : Arrival mode p cfg epoch s out) (absent : s.runtime = none) :
    Waiting mode p cfg epoch s ∧ out.outputs = #[] := by
  rcases h with wait | launched
  · exact wait
  obtain ⟨_,_,_,_,_,running,_⟩ := launched.running
  exact False.elim ((Option.eq_none_iff_forall_ne_some.mp absent) _ running.active)

/-- Arbitrary discovery prefixes use the original callbacks and precisely
the maximum origin accumulated over the accepted clock samples. -/
theorem Discovery.arrival {calls : List (Call μ ρ)} (h : Discovery mode p cfg epoch calls s out) :
    Arrival mode p cfg (calls.foldl Call.origin epoch) s out ∧
    epoch ≤ calls.foldl Call.origin epoch := by
  induction h with
  | start ok => exact ⟨.inl (waiting_start ok),Nat.le_refl _⟩
  | call _ absent ok ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨(ih.1.waiting absent).1.invoke ok,Nat.le_trans ih.2 (Call.monotone _ _)⟩

/-- The first measured runtime uses the application's initializer and owes
exactly the undecided suffix. Its local clock and ledger start at zero,
even when discovery accumulated a nonzero origin. The public report cannot
contain a privileged request. -/
theorem Launched.initialized (h : Launched mode p cfg epoch t out) :
    ∃ g d rt host, Running mode p cfg epoch t rt host ∧
      out.outputs = #[passed host] ∧
      let rc := initial cfg g d
      let entry : Runtime.History.Entry σ μ ε ρ lim :=
        ⟨Runtime.History.seed rc p.init.1,.pump,p.init.2,rt,host⟩
      Runtime.History.Run p rc mode p.init.1 p.init.2 rt host [entry] ∧
      Runtime.History.Aligned rt entry.actions ∧
      rt.host.route.activation = Activation.State.initial ∧ rt.host.clock.now = 0 ∧
      entry.decided ++ host.retryCommands = p.init.2 ++ entry.created mode p ∧
      ∀ report ∈ out.outputs, ∀ r ∈ report.records, ∀ token op, r.request ≠ .privileged token op := by
  obtain ⟨g,d,rt,host,made,running,_,reports,_⟩ := h.running
  let rc := initial cfg g d
  let entry : Runtime.History.Entry σ μ ε ρ lim :=
    ⟨Runtime.History.seed rc p.init.1,.pump,p.init.2,rt,host⟩
  have run := Runtime.History.Run.startWith p rc mode made
  have aligned : Runtime.History.Aligned rt entry.actions := by
    have eq := run.aligned
    rw [List.flatMap_singleton] at eq
    exact eq
  have ledger : rt.host.route.activation = Activation.State.initial := by
    rw [aligned.ledger]
    change replay lim (Runtime.History.stepActions (Runtime.History.seed rc p.init.1)
      (HostInput.pump (ρ := ρ)) host.published) = _
    cases host.published <;> rfl
  refine ⟨g,d,rt,host,running,reports,run,aligned,ledger,?_,?_,?_⟩
  · rw [← aligned.sync,ledger]; rfl
  · have order := run.ordered
    rw [List.flatMap_singleton,List.flatMap_singleton] at order
    exact order
  · rw [reports]
    intro report mem r record token op
    simp only [Array.mem_singleton] at mem
    subst report
    exact Runtime.History.start_unprivileged (p := p) (mode := mode) (cfg := rc)
      (model := p.init.1) (initial := p.init.2) made record token op

/-- The first configured state of a real discovery prefix has empty
authority, including through the backend's extra time check. -/
theorem Discovery.first {calls : List (Call μ ρ)} (h : Discovery mode p cfg epoch calls s out)
    {rt : Runtime.State σ μ lim} (active : s.runtime = some rt) :
    Launched mode p cfg (calls.foldl Call.origin epoch) s out ∧
    s.ledger = some Activation.State.initial ∧ rt.host.clock.now = 0 ∧
    ∀ report ∈ out.outputs, ∀ r ∈ report.records, ∀ token op, r.request ≠ .privileged token op := by
  rcases h.arrival.1 with wait | launched
  · exact False.elim ((Option.eq_none_iff_forall_ne_some.mp wait.1.absent) _ active)
  obtain ⟨_,_,_,_,running,_,_,_,ledger,time,_,safe⟩ := launched.initialized
  cases Option.some.inj (active.symm.trans running.active)
  refine ⟨launched,?_,time,safe⟩
  rw [State.ledger,active,Option.map_some]
  rw [ledger,time]
  rfl

/-- A presentation rollback retains the exact replay of the committed
runtime. No continuation or clock hypothesis is necessary. -/
theorem Installed.aligned {rt : Runtime.State σ μ lim} {host : HostOutput μ ε}
    {actions : List Action} (installed : Installed s rt host t out)
    (prior : Runtime.History.Aligned rt actions) :
    ∃ next, t.runtime = some next ∧ Runtime.History.Aligned next actions ∧
      next.host.route.stream = rt.host.route.stream := by
  refine ⟨_,installed.active,?_,?_⟩
  · constructor <;> rw [restored_host]
    · exact prior.ledger
    · exact prior.sync
  · rw [restored_host]


/-! ## Configured callbacks and installation -/

variable {rt next : Runtime.State σ μ lim} {last host : HostOutput μ ε}
  {past : List Action} {b : Budget μ ρ}

/-- Exact ledger contribution for a selected callback. -/
def Budget.actions (rt : Runtime.State σ μ lim) (published : Bool) :
    Budget μ ρ → List Action
  | .input stage i => Runtime.History.stepActions (stage.prepare rt) i published
  | .pointer raw => History.actions rt raw published

/-- Validator output computed from the prior runtime, before any publication. -/
def Budget.events (rt : Runtime.State σ μ lim) : Budget μ ρ → List Event
  | .input _ i => Runtime.History.inputEvents rt i
  | .pointer raw => History.events rt raw

/-- Input to command processing, after any staged resize or confirmation. -/
def Budget.incoming (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) :
    Budget μ ρ → Host.Output μ lim
  | .input stage i => Runtime.receiveInput p (stage.prepare rt) i
  | .pointer raw => History.incoming rt raw

/-- The actual work used by the publisher. -/
def Budget.work (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) : Budget μ ρ → Runtime.Work σ μ ε lim
  | .input stage i => Runtime.update mode p (stage.prepare rt)
      (Runtime.receiveInput p (stage.prepare rt) i) last.retryCommands i
  | .pointer raw => Runtime.update mode p rt (History.incoming rt raw) last.retryCommands

/-- Replay the validator, then account for publication, scale and shutdown
with the actual pre-publication work. -/
def Budget.stream (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) (published : Bool) (b : Budget μ ρ) : Validator.State :=
  Runtime.publishedStream (b.incoming p rt) (b.work mode p rt last) published
    ((b.events rt).foldl Validator.State.advance rt.host.route.stream)

/-- All staged inputs start at the same history and time. -/
theorem Stage.aligned (stage : Stage μ) (prior : Runtime.History.Aligned rt past) :
    Runtime.History.Aligned (stage.prepare rt) past := by
  cases stage <;> exact ⟨prior.ledger,prior.sync⟩

/-- Both forms of runtime execution preserve exact activation replay. -/
theorem Budget.aligned (prior : Runtime.History.Aligned rt past)
    (ok : b.run mode p rt last = (next,host)) :
    Runtime.History.Aligned next (past ++ b.actions rt host.published) := by
  cases b with
  | input stage i =>
    exact (stage.aligned prior).step (mode := mode) (p := p)
      (i := i) (cs := last.retryCommands) ok
  | pointer raw =>
    exact aligned_group (mode := mode) (p := p) (raw := raw)
      (cs := last.retryCommands) prior ok

/-- Geometry and confirmation staging cannot insert or remove a validated
event. The producer starts its next budget at the post-publication stream. -/
theorem Budget.validated (ok : b.run mode p rt last = (next,host)) :
    host.events = b.events rt ∧
    Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
    next.host.route.stream = b.stream mode p rt last host.published := by
  cases b with
  | input stage i =>
    have eq := Runtime.History.step_actions mode p (stage.prepare rt) i last.retryCommands
    have valid := Runtime.step_stream mode p (stage.prepare rt) i last.retryCommands
    simp only [Budget.run] at ok
    rw [ok] at eq valid
    have same : Runtime.History.inputEvents (stage.prepare rt) i = Runtime.History.inputEvents rt i := by
      cases i <;> simp only [Runtime.History.inputEvents,(stage.preserved rt).2.1]
    have reported := eq.2.1.trans same
    dsimp only at valid
    rw [(stage.preserved rt).2.1] at valid
    refine ⟨reported,valid.1,?_⟩
    rw [valid.2,reported]
    rfl
  | pointer raw =>
    let input := History.incoming rt raw
    let w := Runtime.update mode p rt input last.retryCommands
    let post := Runtime.publish mode p input w
    have valid := incoming_exact rt raw
    simp only [Budget.run] at ok
    cases ok
    refine ⟨valid.1,valid.2.1,?_⟩
    change post.state.host.route.stream = Runtime.publishedStream input w post.published
      ((History.events rt raw).foldl Validator.State.advance rt.host.route.stream)
    rw [← valid.1,valid.2.1.state]
    exact Runtime.publish_stream mode p input w

/-- Every successful commit has a reported callback, an exact validator
transition, a replayed ledger and the original producer protocol after
rollback. The application sees the same event and receipt lists. -/
theorem Committed.advance (prior : Runtime.History.Aligned rt past)
    (committed : Committed mode p cfg epoch rt last b t out) :
    ∃ next host, Running mode p cfg epoch t next host ∧
      out.outputs = #[passed host] ∧ host = (b.run mode p rt last).2 ∧
      Runtime.History.Aligned next (past ++ b.actions rt host.published) ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      next.host.route.stream = b.stream mode p rt last host.published := by
  obtain ⟨staged,budget,host,running,ok,installed⟩ := committed.installed
  have valid := Budget.validated ok
  have sync := Budget.aligned prior ok
  refine ⟨_,host,installed.running running.configured running.config running.origin,
    installed.reports,by rw [ok],?_,valid.1,valid.2.1,?_⟩
  · constructor <;> rw [restored_host]
    · exact sync.ledger
    · exact sync.sync
  · rw [restored_host,valid.2.2]


/-- Actions before issue, excluding the optional publication sample. -/
def Budget.beforeIssue (rt : Runtime.State σ μ lim) : Budget μ ρ → List Action
  | .input stage i => Runtime.History.inputActions (stage.prepare rt) i
  | .pointer raw => .clock rt.host.clock.now :: (History.events rt raw).map Action.input

/-- Commands newly created in this budget, separate from older retries. -/
def Budget.created (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) :
    Budget μ ρ → List (Cmd μ ε)
  | .input stage i => Runtime.History.offered mode p (stage.prepare rt) i []
  | .pointer raw => History.offered mode p rt raw []

/-- Every decision, including a refusal, accounts for one offered command.
The rest are passed to the controller as the next exact suffix. -/
theorem Budget.partition (ok : b.run mode p rt last = (next,host)) :
    (Commands.commanded host.records).map Commands.Receipt.command ++ host.retryCommands =
      last.retryCommands ++ b.created mode p rt := by
  cases b with
  | input stage i =>
    have order := (Runtime.History.step_transcript mode p (stage.prepare rt) i last.retryCommands).1
    simp only [Budget.run] at ok
    rw [ok] at order
    exact order
  | pointer raw =>
    have order := (group_transcript mode p rt raw last.retryCommands).1
    simp only [Budget.run] at ok
    rw [ok] at order
    exact order

/-- Issuance uses the pre-publication replay for both callbacks. A matching
guarded command was among those offered, including any earlier retries. -/
theorem Budget.privileged (ok : b.run mode p rt last = (next,host))
    {r : Commands.Receipt μ ε} (mem : r ∈ host.records) {token : UserActivation}
    {op : Privileged} (req : r.request = .privileged token op) :
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    ((b.beforeIssue rt).foldl (advance lim) rt.host.route.activation).accepts lim token = true ∧
    Cmd.guarded token op ∈ last.retryCommands ++ b.created mode p rt := by
  cases b with
  | input stage i =>
    simp only [Budget.run] at ok
    cases ok
    rw [← (stage.preserved rt).1]
    exact Runtime.History.step_privileged mode p (stage.prepare rt) i last.retryCommands r mem req
  | pointer raw =>
    simp only [Budget.run] at ok
    cases ok
    exact group_privileged mode p rt raw last.retryCommands r mem req

/-- A privileged receipt in the report returned to the driver has an
actual issue-time mint and inclusive deadline in the extended history.
This does not authorize an arbitrarily delayed native operation. -/
theorem Committed.receipt (prior : Runtime.History.Aligned rt past)
    (committed : Committed mode p cfg epoch rt last b t out)
    {report : HostOutput μ ε} (shown : report ∈ out.outputs) {r : Commands.Receipt μ ε}
    (mem : r ∈ report.records) {token : UserActivation} {op : Privileged}
    (req : r.request = .privileged token op) :
    let trace := past ++ b.beforeIssue rt
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    Cmd.guarded token op ∈ last.retryCommands ++ b.created mode p rt ∧
    ∃ time, Mint lim trace token time ∧ time ≤ (replay lim trace).now ∧
      (replay lim trace).now ≤ time + lim.activationWindow := by
  obtain ⟨_,_,_,_,ok,installed⟩ := committed.installed
  rw [installed.reports,Array.mem_singleton] at shown
  subst report
  obtain ⟨cmd,check,accepts,offered⟩ := Budget.privileged ok mem req
  refine ⟨cmd,check,offered,(accepts_iff_mint _ _ _).mp ?_⟩
  rw [Activation.Trace.append,← prior.ledger]
  exact accepts


/-! ## Selection and reported validation -/

/-- Every successful external operation on a configured runtime is quiet
or supplies an actual committed callback, including descriptor completions
and the deferred clock input used by key repeat. -/
theorem Running.invoke {call : Call μ ρ} (h : Running mode p cfg epoch s rt last)
    (ok : call.invoke s = .ok (t,out)) : Selected mode p cfg epoch rt last t out := by
  cases call with
  | step input => exact h.step ok
  | keymap bytes => exact (h.keymap ok).2
  | served => exact (h.served ok).2
  | pasted result =>
    rcases h.paste ok with same | ⟨_,_,_,_,made⟩
    · exact .inl same
    · exact .inr ⟨_,made⟩
  | repeated now =>
    rcases h.repeatTurn ok with same | ⟨_,_,_,made,_⟩
    · exact .inl same
    · exact .inr ⟨_,made⟩

/-- The concrete repeat turn queues only neutral repeated presses and
text after the earlier pointer prefix, unless the clock turn shuts down. -/
theorem Running.repeat_queue {now : Instant} (h : Running mode p cfg epoch s rt last)
    (ok : Backend.repeated s now = .ok (t,out)) :
    (Running mode p cfg epoch t rt last ∧ out.outputs = #[]) ∨
    ∃ added, added ≠ [] ∧ (∀ e ∈ added, Repeated e) ∧
      let b := Budget.input .direct (HostInput.clock (μ := μ) (ρ := ρ) (now - epoch))
      Committed mode p cfg epoch rt last b t out ∧
      queue t = retained (b.run mode p rt last).1 (bufferedPointer s ++ added) := by
  rcases h.repeatTurn ok with same | ⟨u,made,nonempty,committed,queued⟩
  · exact .inl same
  obtain ⟨added,eq,all⟩ := session_repeat made
  change u.events = added at eq
  subst added
  exact .inr ⟨u.events,nonempty,all,committed,queued⟩

/-- Neither a key repeat nor its printable text can join a pointer group. -/
theorem Repeated.ungrouped {e : Event} (h : Repeated e) : grouped e = false := by
  obtain ⟨ordinary,kind⟩ := h
  unfold grouped
  rw [ordinary]
  cases raw : e.raw <;> try rfl
  all_goals rw [raw] at kind; contradiction

/-- A repeated event at the head is always delivered alone, preserving
the entire remaining queue for the next turn unless closing. -/
theorem Dequeued.repeated {stream : Validator.State} {e : Event} {tail rest : List Event}
    (picked : Dequeued lim stream (e :: tail) b rest) (rep : Repeated e) :
    b = .input .direct (.native e.raw) ∧ rest = tail := by
  cases picked with
  | pointer eq nonempty _ =>
    rw [eq,List.takeWhile_cons,rep.ungrouped] at nonempty
    simp at nonempty
  | single eq _ _ => cases eq; exact ⟨rfl,rfl⟩
  | cancel eq nonempty _ =>
    rw [← eq,List.takeWhile_cons,rep.1] at nonempty
    simp at nonempty

/-- The public pump takes exactly the selected queue prefix, reports its
actual validator events, and retains the post-publication stream for the
next callback. The application sees one report even for a refused command. -/
theorem Running.dispatch (h : Running mode p cfg epoch s rt last)
    (prior : Runtime.History.Aligned rt past) (due : Dispatchable s)
    (ok : Backend.step s .pump = .ok (t,out)) :
    ∃ b rest next host, Dequeued lim rt.host.route.stream (queue s) b rest ∧
      Committed mode p cfg epoch rt last b t out ∧
      queue t = retained (b.run mode p rt last).1 rest ∧
      Running mode p cfg epoch t next host ∧ out.outputs = #[passed host] ∧
      Runtime.History.Aligned next (past ++ b.actions rt host.published) ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      next.host.route.stream = b.stream mode p rt last host.published := by
  obtain ⟨staged,running,queueEq,delivery⟩ := h.pump_delivery due ok
  obtain ⟨selected,rest,picked,committed,left⟩ := running.delivery delivery
  rw [queueEq] at picked
  obtain ⟨next,host,live,shown,_,aligned,events,valid,stream⟩ := committed.advance prior
  exact ⟨selected,rest,next,host,picked,committed,left,live,shown,aligned,events,valid,stream⟩

/-- On actual pump delivery of a queued repeat the validator reports the
event, yet nothing can be minted. This does not exclude an earlier gesture
in the distinct pointer prefix. -/
theorem Running.repeat_dispatch {e : Event} {tail : List Event}
    (h : Running mode p cfg epoch s rt last) (due : Dispatchable s)
    (pending : queue s = e :: tail) (rep : Repeated e)
    (ok : Backend.step s .pump = .ok (t,out)) :
    let result := Runtime.stepWith mode p rt (.native e.raw) last.retryCommands
    let tick := rt.host.route.activation.tick lim rt.host.clock.now
    out.outputs = #[passed result.2] ∧ result.2.events = [e] ∧
      queue t = retained result.1 tail ∧ ∃ next, t.runtime = some next ∧
        next.host.route.activation = if result.2.published then tick.tick lim rt.host.clock.now else tick := by
  obtain ⟨_,running,eq,delivered⟩ := h.pump_delivery due ok
  obtain ⟨_,_,picked,committed,left⟩ := running.delivery delivered
  rw [eq,pending] at picked
  obtain ⟨rfl,rfl⟩ := picked.repeated rep
  obtain ⟨staged,next,host,_,ran,installed⟩ := committed.installed
  have neutral := repeat_actions mode p rt last.retryCommands rep
  change Runtime.stepWith mode p rt (.native e.raw) last.retryCommands = (next,host) at ran
  dsimp only [Budget.run,Stage.prepare] at left
  dsimp only
  rw [ran] at neutral left ⊢
  refine ⟨installed.reports,neutral.1,left,_,installed.active,?_⟩
  rw [restored_host]
  exact neutral.2


/-- Invert an activation action at any position of a selected budget.
Publication has no input positions. The occurrence is identified by its
exact report prefix, even when the event is duplicated. -/
theorem Budget.position (ok : b.run mode p rt last = (next,host))
    {pre post : List Action} {e : Event}
    (pos : b.actions rt host.published = pre ++ .input e :: post) :
    ∃ before after, host.events = before ++ e :: after ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      pre = .clock rt.host.clock.now :: before.map Action.input ∧
      post = after.map Action.input ++ if host.published then [.clock rt.host.clock.now] else [] := by
  have valid := validated ok
  cases b with
  | input stage i =>
    simp only [Budget.run] at ok
    cases ok
    obtain ⟨raw,before,after,rfl,_,_,report,head,tail⟩ :=
      Runtime.History.step_position mode p (stage.prepare rt) i last.retryCommands pos
    rw [(stage.preserved rt).2.2] at head
    simp only [Runtime.History.inputNow,(stage.preserved rt).2.2] at tail
    exact ⟨before,after,report,valid.1,valid.2.1,head,tail⟩
  | pointer raw =>
    simp only [Budget.run] at ok
    cases ok
    obtain ⟨before,after,_,_,report,head,tail⟩ :=
      group_position mode p rt raw last.retryCommands pos
    exact ⟨before,after,report,valid.1,valid.2.1,head,tail⟩

/-- Exactly the same event positions apply when a command refers to the
pre-publication ledger. An issue-time gesture is a reported input. -/
theorem Budget.before_position (ok : b.run mode p rt last = (next,host))
    {pre post : List Action} {e : Event}
    (pos : b.beforeIssue rt = pre ++ .input e :: post) :
    ∃ before after, host.events = before ++ e :: after ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      pre = .clock rt.host.clock.now :: before.map Action.input ∧ post = after.map Action.input := by
  have valid := validated ok
  cases b with
  | input stage i =>
    obtain ⟨raw,before,after,rfl,events,_,report,head,tail⟩ :=
      Runtime.History.input_position p (stage.prepare rt) i pos
    rw [(stage.preserved rt).2.2] at head
    rw [events,(stage.preserved rt).2.1] at report
    exact ⟨before,after,valid.1.trans report,valid.1,valid.2.1,head,tail⟩
  | pointer raw =>
    cases pre with
    | nil => cases pos
    | cons first rest =>
      simp only [Budget.beforeIssue,List.cons_append,List.cons.injEq] at pos
      obtain ⟨before,tail,all,left,right⟩ := List.map_eq_append_iff.mp pos.2
      obtain ⟨f,after,split,hit,last⟩ := List.map_eq_cons_iff.mp right
      cases hit
      exact ⟨before,after,valid.1.trans (by rw [Budget.events,all,split]),
        valid.1,valid.2.1,by rw [pos.1,left],last.symm⟩


/-- A synthetic head excludes both ordinary branches. Checking just an
initial release is insufficient, since all outstanding repairs must match. -/
theorem Dequeued.synthetic {stream : Validator.State} {e : Event} {tail rest : List Event}
    (picked : Dequeued lim stream (e :: tail) b rest) (synth : e.synthetic = true) :
    b = .pointer [] ∧ (e :: tail).takeWhile (·.synthetic) = Validator.repairs lim stream ∧
      e :: tail = Validator.repairs lim stream ++ rest := by
  cases picked with
  | pointer eq nonempty _ =>
    rw [eq,List.takeWhile_cons] at nonempty
    simp [grouped,synth] at nonempty
  | single eq _ ordinary =>
    cases eq
    rw [synth] at ordinary
    contradiction
  | cancel eq _ order => exact ⟨rfl,eq,order⟩

/-- A public pump that accepts cancellation reports the complete regenerated
repair sequence. No repair issues authority. A mismatched queue cannot
therefore be a successful cancellation. -/
theorem Running.cancel_dispatch {e : Event} {tail : List Event}
    (h : Running mode p cfg epoch s rt last) (due : Dispatchable s)
    (pending : queue s = e :: tail) (synth : e.synthetic = true)
    (ok : Backend.step s .pump = .ok (t,out)) :
    let repairs := Validator.repairs lim rt.host.route.stream
    let result := group mode p rt [] last.retryCommands
    let tick := rt.host.route.activation.tick lim rt.host.clock.now
    (queue s).takeWhile (·.synthetic) = repairs ∧ out.outputs = #[passed result.2] ∧
      result.2.events = repairs ∧
      ∃ rest next, queue s = repairs ++ rest ∧ queue t = retained result.1 rest ∧
        t.runtime = some next ∧ next.host.route.activation =
          if result.2.published then tick.tick lim rt.host.clock.now else tick := by
  obtain ⟨_,running,eq,delivered⟩ := h.pump_delivery due ok
  obtain ⟨_,rest,picked,committed,left⟩ := running.delivery delivered
  rw [eq,pending] at picked
  obtain ⟨rfl,repairs,order⟩ := picked.synthetic synth
  obtain ⟨staged,next,host,_,ran,installed⟩ := committed.installed
  have neutral := group_actions mode p rt [] last.retryCommands
  change group mode p rt [] last.retryCommands = (next,host) at ran
  dsimp only [Budget.run] at left
  dsimp only
  rw [ran] at neutral left ⊢
  rw [pending]
  refine ⟨repairs,installed.reports,neutral.2.1,rest,_,order,left,installed.active,?_⟩
  rw [restored_host,neutral.2.2,actions,List.foldl_append]
  change (if host.published then [Action.clock rt.host.clock.now] else []).foldl
    (advance lim) (issueLedger rt []) = _
  rw [cancellation_ledger]
  split <;> rfl

end LeanGtk.Wayland.Backend.History

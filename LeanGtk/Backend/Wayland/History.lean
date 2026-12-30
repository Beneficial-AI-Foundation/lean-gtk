import LeanGtk.App.NativeHistory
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
    events := routed.events,errors := routed.errors
    refused := routed.errors.filter (· == .secretRefused)}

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
  | denied (source : Registry.Handle "wl_data_source")

/-- Keep errors in the result. A rejected call has no successor or report. -/
def Call.invoke (s : State σ μ ε ρ lim) : Call μ ρ → Result (State σ μ ε ρ lim × Output μ ε)
  | .step input => Backend.step s input
  | .keymap bytes => Backend.keymap s bytes
  | .served => Backend.served s
  | .pasted result => Backend.pasted s result
  | .repeated time => Backend.repeated s time
  | .denied source => Backend.denied s source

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
  | denied source => exact wait.denied ok

/-- Actual finite prefixes from discovery until and including first
configuration. The sole guard before each call is absence of a runtime. -/
inductive Discovery (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (startTime : Instant) :
    List (Call μ ρ) → State σ μ ε ρ lim → Output μ ε → Prop where
  | start {s out : _} {asks : ε → Bool} {held : Bool} : Backend.start p cfg mode startTime asks held = .ok (s,out) →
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
  {saved : Kept lim}
  {past : List Action} {b : Budget μ ρ}

/-- Exact ledger contribution for a selected callback. -/
def Budget.actions (rt : Runtime.State σ μ lim) (published : Bool) :
    Budget μ ρ → List Action
  | .input stage i => Runtime.History.stepActions (stage.prepare rt) i published
  | .pointer _ raw => History.actions rt raw published

/-- Validator output computed from the prior runtime, before any publication. -/
def Budget.events (rt : Runtime.State σ μ lim) : Budget μ ρ → List Event
  | .input _ i => Runtime.History.inputEvents rt i
  | .pointer _ raw => History.events rt raw

/-- Input to command processing, after any staged resize or confirmation. -/
def Budget.incoming (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) :
    Budget μ ρ → Host.Output μ lim
  | .input stage i => Runtime.receiveInput p (stage.prepare rt) i
  | .pointer late raw => History.incoming (Runtime.Native.restrain late rt) raw

/-- The actual work used by the publisher. -/
def Budget.work (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) : Budget μ ρ → Runtime.Work σ μ ε lim
  | .input stage i => Runtime.update mode p (stage.prepare rt)
      (Runtime.receiveInput p (stage.prepare rt) i) last.retryCommands i
  | .pointer late raw => Runtime.update mode p (Runtime.Native.restrain late rt)
      (History.incoming (Runtime.Native.restrain late rt) raw) last.retryCommands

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
  | pointer late raw =>
    exact aligned_group (mode := mode) (p := p) (raw := raw)
      (rt := Runtime.Native.restrain late rt) (cs := last.retryCommands) ⟨prior.ledger,prior.sync⟩ ok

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
  | pointer late raw =>
    let before := Runtime.Native.restrain late rt
    let input := History.incoming before raw
    let w := Runtime.update mode p before input last.retryCommands
    let post := Runtime.publish mode p input w
    have valid := incoming_exact before raw
    simp only [Budget.run] at ok
    cases ok
    refine ⟨valid.1,valid.2.1,?_⟩
    change post.state.host.route.stream = Runtime.publishedStream input w post.published
      ((History.events rt raw).foldl Validator.State.advance rt.host.route.stream)
    change _ = Runtime.publishedStream input w post.published
      ((History.events before raw).foldl Validator.State.advance before.host.route.stream)
    rw [← valid.1,valid.2.1.state]
    exact Runtime.publish_stream mode p input w

/-- Every successful commit has a reported callback, an exact validator
transition, a replayed ledger and the original producer protocol after
rollback. The application sees the same event and receipt lists. -/
theorem Committed.advance (prior : Runtime.History.Aligned rt past)
    (committed : Committed mode p cfg epoch saved rt last b t out) :
    ∃ next host, Running mode p cfg epoch t next host ∧
      out.outputs = #[passed host] ∧ host = (b.run mode p rt last).2 ∧
      Runtime.History.Aligned next (past ++ b.actions rt host.published) ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      next.host.route.stream = b.stream mode p rt last host.published := by
  obtain ⟨staged,budget,host,running,⟨free,_⟩,ok,installed⟩ := committed.installed
  have valid := Budget.validated ok
  have sync := Budget.aligned prior ok
  refine ⟨_,host,installed.running running.configured running.config running.origin free,
    installed.reports,by rw [ok],?_,valid.1,valid.2.1,?_⟩
  · constructor <;> rw [restored_host]
    · exact sync.ledger
    · exact sync.sync
  · rw [restored_host,valid.2.2]


/-- Actions before issue, excluding the optional publication sample. -/
def Budget.beforeIssue (rt : Runtime.State σ μ lim) : Budget μ ρ → List Action
  | .input stage i => Runtime.History.inputActions (stage.prepare rt) i
  | .pointer _ raw => .clock rt.host.clock.now :: (History.events rt raw).map Action.input

/-- Commands newly created in this budget, separate from older retries. -/
def Budget.created (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) :
    Budget μ ρ → List (Cmd μ ε)
  | .input stage i => Runtime.History.offered mode p (stage.prepare rt) i []
  | .pointer late raw => History.offered mode p (Runtime.Native.restrain late rt) raw []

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
  | pointer late raw =>
    have order := (group_transcript mode p (Runtime.Native.restrain late rt) raw last.retryCommands).1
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
  | pointer late raw =>
    simp only [Budget.run] at ok
    cases ok
    exact group_privileged mode p (Runtime.Native.restrain late rt) raw last.retryCommands r mem req

/-- A privileged receipt in the report returned to the driver has an
actual issue-time mint and inclusive deadline in the extended history.
This does not authorize an arbitrarily delayed native operation. -/
theorem Committed.receipt (prior : Runtime.History.Aligned rt past)
    (committed : Committed mode p cfg epoch saved rt last b t out)
    {report : HostOutput μ ε} (shown : report ∈ out.outputs) {r : Commands.Receipt μ ε}
    (mem : r ∈ report.records) {token : UserActivation} {op : Privileged}
    (req : r.request = .privileged token op) :
    let trace := past ++ b.beforeIssue rt
    r.command = Cmd.guarded token op ∧ r.command.check = .ok () ∧
    Cmd.guarded token op ∈ last.retryCommands ++ b.created mode p rt ∧
    ∃ time, Mint lim trace token time ∧ time ≤ (replay lim trace).now ∧
      (replay lim trace).now ≤ time + lim.activationWindow := by
  obtain ⟨_,_,_,_,_,ok,installed⟩ := committed.installed
  rw [installed.reports,Array.mem_singleton] at shown
  subst report
  obtain ⟨cmd,check,accepts,offered⟩ := Budget.privileged ok mem req
  refine ⟨cmd,check,offered,(accepts_iff_mint _ _ _).mp ?_⟩
  rw [Activation.Trace.append,← prior.ledger]
  exact accepts


/-! ## Selection and reported validation -/

/-- The state that a call begins with. Only a call when nothing is left to read can let keys pass again. -/
def Call.rested (s : State σ μ ε ρ lim) : Call μ ρ → State σ μ ε ρ lim
  | .repeated now => s.quieted now
  | _ => s

/-- Every successful external operation on a configured runtime is quiet
or supplies an actual committed callback, including descriptor completions
and the deferred clock input used by key repeat. -/
theorem Running.invoke {call : Call μ ρ} (h : Running mode p cfg epoch s rt last)
    (ok : call.invoke s = .ok (t,out)) : Selected mode p cfg epoch (kept (call.rested s)) rt last t out := by
  cases call with
  | step input => exact h.step ok
  | keymap bytes => exact (h.keymap ok).2
  | served => exact (h.served ok).2
  | denied source => exact h.denied ok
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
    (Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = kept (s.quieted now)) ∨
    ∃ added, added ≠ [] ∧ (∀ e ∈ added, Repeated e) ∧
      let b := Budget.input .direct (HostInput.clock (μ := μ) (ρ := ρ) (now - epoch))
      Committed mode p cfg epoch (kept (s.quieted now)) rt last b t out ∧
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

/-- It is a press or a text. -/
private theorem Repeated.typed {e : Event} (h : Repeated e) :
    Authentication.Hold.typed e.raw = true ∧ ∀ k, e.raw = .key k → k.down = true := by
  obtain ⟨_,kind⟩ := h
  cases raw : e.raw <;> rw [raw] at kind <;> try contradiction
  · exact ⟨rfl,fun k eq => by cases eq; exact kind.1⟩
  · exact ⟨rfl,fun _ eq => by cases eq⟩

/-- A repeated event at the head is always taken alone, preserving
the entire remaining queue for the next turn unless closing. The program gets it, unless keys are kept away
after a question to the authentication service. -/
theorem Dequeued.repeated {keys : Authentication.Hold} {now : Instant} {stream : Validator.State} {e : Event} {tail rest : List Event}
    (picked : Dequeued lim keys now stream (e :: tail) b rest) (rep : Repeated e) :
    b = .input .direct (if (keys.event lim now e.raw).2 then .native e.raw else .pump) ∧ rest = tail := by
  cases picked with
  | pointer eq nonempty _ =>
    rw [eq,List.takeWhile_cons,rep.ungrouped] at nonempty
    simp at nonempty
  | single eq _ _ pass =>
    cases eq
    rw [pass,ite_eq_left rfl,Authentication.Hold.shown_pass rep.typed.1 rep.typed.2 pass]
    exact ⟨rfl,rfl⟩
  | kept eq _ _ stop => cases eq; rw [stop]; exact ⟨rfl,rfl⟩
  | cancel eq nonempty _ =>
    rw [← eq,List.takeWhile_cons,rep.1] at nonempty
    simp at nonempty

/-- The public pump takes exactly the selected queue prefix, reports its
actual validator events, and retains the post-publication stream for the
next callback. The application sees one report even for a refused command. -/
theorem Running.dispatch (h : Running mode p cfg epoch s rt last)
    (prior : Runtime.History.Aligned rt past) (due : Dispatchable s)
    (ok : Backend.step s .pump = .ok (t,out)) :
    ∃ b rest next host, Dequeued lim s.keys rt.host.clock.now rt.host.route.stream (queue s) b rest ∧
      Committed mode p cfg epoch (kept s) rt last b t out ∧
      queue t = retained (b.run mode p rt last).1 rest ∧
      Running mode p cfg epoch t next host ∧ out.outputs = #[passed host] ∧
      Runtime.History.Aligned next (past ++ b.actions rt host.published) ∧
      host.events = b.events rt ∧
      Validator.Valid lim rt.host.route.stream host.events (b.incoming p rt).state.route.stream ∧
      next.host.route.stream = b.stream mode p rt last host.published := by
  obtain ⟨staged,running,free,same,queueEq,hears,delivery⟩ := h.pump_delivery due ok
  obtain ⟨selected,rest,picked,committed,left⟩ := running.delivery free delivery
  rw [same] at committed
  rw [queueEq,hears] at picked
  obtain ⟨next,host,live,shown,_,aligned,events,valid,stream⟩ := committed.advance prior
  exact ⟨selected,rest,next,host,picked,committed,left,live,shown,aligned,events,valid,stream⟩

/-- On actual pump delivery of a queued repeat the validator reports the
event, yet nothing can be minted. This does not exclude an earlier gesture
in the distinct pointer prefix. Without a question to the authentication service every repeat passes
(`pass`, by `Authentication.Hold.unarmed`). -/
theorem Running.repeat_dispatch {e : Event} {tail : List Event}
    (h : Running mode p cfg epoch s rt last) (due : Dispatchable s)
    (pending : queue s = e :: tail) (rep : Repeated e) (pass : s.hears rt e.raw = true)
    (ok : Backend.step s .pump = .ok (t,out)) :
    let result := Runtime.stepWith mode p rt (.native e.raw) last.retryCommands
    let tick := rt.host.route.activation.tick lim rt.host.clock.now
    out.outputs = #[passed result.2] ∧ result.2.events = [e] ∧
      queue t = retained result.1 tail ∧ ∃ next, t.runtime = some next ∧
        next.host.route.activation = if result.2.published then tick.tick lim rt.host.clock.now else tick := by
  obtain ⟨_,running,free,_,eq,hears,delivered⟩ := h.pump_delivery due ok
  obtain ⟨_,_,picked,committed,left⟩ := running.delivery free delivered
  rw [eq,pending,hears] at picked
  obtain ⟨rfl,rfl⟩ := picked.repeated rep
  rw [show (s.keys.event lim rt.host.clock.now e.raw).2 = true from pass,ite_eq_left rfl] at committed left
  obtain ⟨staged,next,host,_,_,ran,installed⟩ := committed.installed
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
  | pointer late raw =>
    simp only [Budget.run] at ok
    cases ok
    obtain ⟨before,after,_,_,report,head,tail⟩ :=
      group_position mode p (Runtime.Native.restrain late rt) raw last.retryCommands pos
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
  | pointer late raw =>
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
theorem Dequeued.synthetic {keys : Authentication.Hold} {now : Instant} {stream : Validator.State} {e : Event} {tail rest : List Event}
    (picked : Dequeued lim keys now stream (e :: tail) b rest) (synth : e.synthetic = true) :
    b = .pointer false [] ∧ (e :: tail).takeWhile (·.synthetic) = Validator.repairs lim stream ∧
      e :: tail = Validator.repairs lim stream ++ rest := by
  cases picked with
  | pointer eq nonempty _ =>
    rw [eq,List.takeWhile_cons] at nonempty
    simp [grouped,synth] at nonempty
  | single eq _ ordinary | kept eq _ ordinary =>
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
  obtain ⟨_,running,free,_,eq,_,delivered⟩ := h.pump_delivery due ok
  obtain ⟨_,rest,picked,committed,left⟩ := running.delivery free delivered
  rw [eq,pending] at picked
  obtain ⟨rfl,repairs,order⟩ := picked.synthetic synth
  obtain ⟨staged,next,host,_,_,ran,installed⟩ := committed.installed
  have neutral := group_actions mode p rt [] last.retryCommands
  change group mode p rt [] last.retryCommands = (next,host) at ran
  change queue t = retained (group mode p rt [] last.retryCommands).1 rest at left
  dsimp only
  rw [ran] at neutral left ⊢
  rw [pending]
  refine ⟨repairs,installed.reports,neutral.2.1,rest,_,order,left,installed.active,?_⟩
  rw [restored_host,neutral.2.2,actions,List.foldl_append]
  change (if host.published then [Action.clock rt.host.clock.now] else []).foldl
    (advance lim) (issueLedger rt []) = _
  rw [cancellation_ledger]
  split <;> rfl


/-! ## Initialized execution

The public history includes every operation, even when no runtime budget
was needed. The proof list has one entry per reported budget. It keeps
the command suffix before the driver strips it from the public report.
-/

/-- Pure backend executions. Errors are terminal and have no successor. -/
inductive Execution (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) : List (Call μ ρ) → Result (State σ μ ε ρ lim × Output μ ε) → Prop where
  | start {result} {asks : ε → Bool} {held : Bool} : Backend.start p cfg mode startTime asks held = result →
      Execution p cfg mode startTime [] result
  | next {calls previous op result} :
      Execution p cfg mode startTime calls (.ok previous) → Call.invoke previous.1 op = result →
      Execution p cfg mode startTime (calls ++ [op]) result

/-- The runtime input and application report of an actual callback. -/
structure Entry (σ μ ε ρ : Type) (lim : Limits) where
  prior : Runtime.State σ μ lim
  commands : List (Cmd μ ε)
  budget : Budget μ ρ
  output : HostOutput μ ε

/-- The first budget uses the application's initializer and local time zero. -/
def firstEntry (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim) (host : HostOutput μ ε) :
    Entry σ μ ε ρ lim :=
  ⟨Runtime.History.seed rc p.init.1,p.init.2,.input .direct .pump,host⟩

/-- Input evidence and any publication sample added after command issue. -/
def Entry.actions (x : Entry σ μ ε ρ lim) : List Action :=
  x.budget.actions x.prior x.output.published

/-- Exactly the pre-publication input contribution. -/
def Entry.issue (x : Entry σ μ ε ρ lim) : List Action := x.budget.beforeIssue x.prior

/-- The ordered decisions, including refusals. Field tickets have no command. -/
def Entry.decided (x : Entry σ μ ε ρ lim) : List (Cmd μ ε) :=
  (Commands.commanded x.output.records).map Commands.Receipt.command

/-- Count new commands once, separately from outstanding retries. -/
def Entry.created (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (x : Entry σ μ ε ρ lim) :
    List (Cmd μ ε) := x.budget.created mode p x.prior

/-- A callback with this command suffix returns the given report. Only
the suffix field is read by either callback, including the initial pump. -/
def Entry.Actual (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (x : Entry σ μ ε ρ lim) : Prop :=
  ∃ result, x.budget.run mode p x.prior {retryCommands := x.commands} = (result,x.output)

/-- Replay and command accounting after discovery, independent of how many
quiet protocol turns occurred between reported callbacks. -/
structure Ready (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) (entries : List (Entry σ μ ε ρ lim)) : Prop where
  running : Running mode p cfg epoch s rt last
  aligned : Runtime.History.Aligned rt (entries.flatMap Entry.actions)
  actual : ∀ x ∈ entries, Entry.Actual mode p x
  ordered : entries.flatMap Entry.decided ++ last.retryCommands =
    p.init.2 ++ entries.flatMap (Entry.created mode p)

variable {calls : List (Call μ ρ)} {op : Call μ ρ} {startTime : Instant}
  {entries : List (Entry σ μ ε ρ lim)} {previous : State σ μ ε ρ lim × Output μ ε}

/-- The measured initializer contributes its own actual pump and cannot
import a preexisting ledger or an earlier publication. -/
theorem Launched.ready (h : Launched mode p cfg epoch s out) :
    ∃ rc rt host, Runtime.startWith mode p rc = (rt,host) ∧
      Ready mode p cfg epoch s rt host [firstEntry p rc host] ∧ out.outputs = #[passed host] := by
  obtain ⟨g,d,rt,host,init,running,_,shown,_⟩ := h.running
  let rc := initial cfg g d
  have run := Runtime.History.Run.startWith p rc mode init
  refine ⟨rc,rt,host,init,⟨running,?_,?_,?_⟩,shown⟩
  · rw [List.flatMap_singleton]
    have eq := run.aligned
    rw [List.flatMap_singleton] at eq
    exact eq
  · intro x mem
    cases List.mem_singleton.mp mem
    exact ⟨rt,init⟩
  · simp only [List.flatMap_singleton]
    have eq := run.ordered
    simp only [List.flatMap_singleton] at eq
    exact eq

/-- Each successful commit extends the two histories once. The prior
ledger, stream and exact command suffix come from the preceding producer. -/
theorem Ready.commit (h : Ready mode p cfg epoch s rt last entries)
    (made : Committed mode p cfg epoch saved rt last b t out) :
    ∃ next host, Ready mode p cfg epoch t next host
      (entries ++ [⟨rt,last.retryCommands,b,host⟩]) ∧ out.outputs = #[passed host] ∧
      host = (b.run mode p rt last).2 ∧
      next.host.route.stream = b.stream mode p rt last host.published := by
  obtain ⟨next,host,live,shown,eq,aligned,_,_,stream⟩ := made.advance h.aligned
  have call : b.run mode p rt last = ((b.run mode p rt last).1,host) := by rw [eq]
  refine ⟨next,host,⟨live,?_,?_,?_⟩,shown,eq,stream⟩
  · rw [List.flatMap_append,List.flatMap_singleton]
    exact aligned
  · intro x mem
    rcases List.mem_append.mp mem with old | added
    · exact h.actual x old
    cases List.mem_singleton.mp added
    refine ⟨(b.run mode p rt last).1,?_⟩
    cases b <;> exact call
  · simp only [List.flatMap_append,List.flatMap_singleton]
    rw [List.append_assoc]
    have order := Budget.partition call
    change entries.flatMap Entry.decided ++
      ((Commands.commanded host.records).map Commands.Receipt.command ++ host.retryCommands) = _
    rw [order,← List.append_assoc,h.ordered,List.append_assoc]
    rfl


/-- A checked projection of actual public calls. The first constructor
covers the entire discovery prefix. Quiet turns retain the last producer,
while one commit adds one callback and one corresponding public report. -/
inductive Recorded (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) : List (Call μ ρ) → (State σ μ ε ρ lim × Output μ ε) →
      Instant → Runtime.State σ μ lim → HostOutput μ ε → List (Entry σ μ ε ρ lim) → Prop where
  | launch {ops r rc runtime report} :
      Discovery mode p cfg startTime ops r.1 r.2 →
      Runtime.startWith mode p rc = (runtime,report) →
      Ready mode p cfg (ops.foldl Call.origin startTime) r.1 runtime report [firstEntry p rc report] →
      r.2.outputs = #[passed report] →
      Recorded p cfg mode startTime ops r (ops.foldl Call.origin startTime) runtime report
        [firstEntry p rc report]
  | quiet {ops prior origin runtime report log call r} :
      Recorded p cfg mode startTime ops prior origin runtime report log →
      Call.invoke prior.1 call = .ok r → Running mode p cfg origin r.1 runtime report →
      r.2.outputs = #[] ∧ kept r.1 = kept (call.rested prior.1) →
      Recorded p cfg mode startTime (ops ++ [call]) r origin runtime report log
  | commit {ops prior origin runtime report log call r selected result output} :
      Recorded p cfg mode startTime ops prior origin runtime report log →
      Call.invoke prior.1 call = .ok r →
      Committed mode p cfg origin (kept (call.rested prior.1)) runtime report selected r.1 r.2 →
      Ready mode p cfg origin r.1 result output
        (log ++ [⟨runtime,report.retryCommands,selected,output⟩]) →
      r.2.outputs = #[passed output] → output = (selected.run mode p runtime report).2 →
      result.host.route.stream = selected.stream mode p runtime report output.published →
      Recorded p cfg mode startTime (ops ++ [call]) r origin result output
        (log ++ [⟨runtime,report.retryCommands,selected,output⟩])

variable {r : State σ μ ε ρ lim × Output μ ε}

/-- The configured invariant holds after arbitrary quiet turns. -/
theorem Recorded.ready (run : Recorded p cfg mode startTime calls r epoch rt last entries) :
    Ready mode p cfg epoch r.1 rt last entries := by
  induction run with
  | launch _ _ ready _ => exact ready
  | quiet _ _ live _ ih => exact ⟨live,ih.aligned,ih.actual,ih.ordered⟩
  | commit _ _ _ ready _ _ _ _ => exact ready

/-- The public trace of a checked projection consists of actual successful
calls from the real initializer. -/
theorem Recorded.execution (run : Recorded p cfg mode startTime calls r epoch rt last entries) :
    Execution p cfg mode startTime calls (.ok r) := by
  induction run with
  | launch discovery _ _ _ =>
    suffices ∀ {ops s out}, Discovery mode p cfg startTime ops s out →
        Execution p cfg mode startTime ops (.ok (s,out)) from this discovery
    intro ops s out h
    induction h with
    | start ok => exact .start ok
    | call _ _ ok ih => exact .next ih ok
  | quiet _ ok _ _ ih => exact .next ih ok
  | commit _ ok _ _ _ _ _ ih => exact .next ih ok

/-- Once configured the origin is fixed at the maximum sample over
precisely the discovery prefix. -/
theorem Recorded.origin (run : Recorded p cfg mode startTime calls r epoch rt last entries) :
    startTime ≤ epoch ∧ ∃ discovery rest, calls = discovery ++ rest ∧
      epoch = discovery.foldl Call.origin startTime := by
  induction run with
  | launch discovery _ _ _ =>
    exact ⟨discovery.arrival.2,_,[],List.append_nil _ |>.symm,rfl⟩
  | quiet _ _ _ _ ih | commit _ _ _ _ _ _ _ ih =>
    obtain ⟨bound,pre,post,rfl,time⟩ := ih
    exact ⟨bound,pre,post ++ [_],List.append_assoc ..,time⟩

/-- Extend a committed history through any of the five public operations. -/
theorem Recorded.extend (run : Recorded p cfg mode startTime calls previous epoch rt last entries)
    (ok : op.invoke previous.1 = .ok r) :
    ∃ next host log, Recorded p cfg mode startTime (calls ++ [op]) r epoch next host log := by
  have prior := run.ready
  rcases prior.running.invoke ok with ⟨same,quiet⟩ | ⟨b,made⟩
  · exact ⟨_,_,_,.quiet run ok same quiet⟩
  obtain ⟨next,host,ready,shown,eq,stream⟩ := prior.commit made
  exact ⟨next,host,_,.commit run ok made ready shown eq stream⟩

/-- Every successful public execution either awaits configuration or has
a recorded, aligned history. No assumption about the final ledger occurs. -/
theorem Execution.record (run : Execution p cfg mode startTime calls (.ok r)) :
    (Discovery mode p cfg startTime calls r.1 r.2 ∧ r.1.runtime = none ∧ r.2.outputs = #[]) ∨
    ∃ epoch rt last entries, Recorded p cfg mode startTime calls r epoch rt last entries := by
  generalize heq : (Except.ok r : Result _) = result at run
  induction run generalizing r with
  | start ok =>
    cases heq
    have wait := waiting_start ok
    exact .inl ⟨.start ok,wait.1.absent,wait.2⟩
  | next _ ok ih =>
    cases heq
    rcases ih rfl with ⟨discovery,absent,_⟩ | ⟨epoch,_,_,_,recorded⟩
    · have d := discovery.call absent ok
      rcases d.arrival.1 with ⟨wait,quiet⟩ | launch
      · exact .inl ⟨d,wait.absent,quiet⟩
      obtain ⟨rc,rt,host,init,ready,shown⟩ := launch.ready
      exact .inr ⟨_,rt,host,_,.launch d init ready shown⟩
    · exact .inr ⟨epoch,recorded.extend ok⟩

/-- A terminal failure is either a failed startup or the next concrete
operation applied to a successful initialized prefix. -/
theorem Execution.failure {why : Error}
    (run : Execution p cfg mode startTime calls (.error why)) :
    (calls = [] ∧ ∃ asks held, Backend.start p cfg mode startTime asks held = .error why) ∨
    ∃ pre previous call, calls = pre ++ [call] ∧
      Execution p cfg mode startTime pre (.ok previous) ∧ Call.invoke previous.1 call = .error why := by
  cases run with
  | start ok => exact .inl ⟨rfl,_,_,ok⟩
  | next prior failed => exact .inr ⟨_,_,_,rfl,prior,failed⟩


variable {pre post : List (Entry σ μ ε ρ lim)} {entry : Entry σ μ ε ρ lim}
  {token : UserActivation} {time : Instant}

/-- Recover the actual successful operation prefix reporting this occurrence,
with its incoming ledger replay. Quiet protocol turns cannot supply a report. -/
theorem Recorded.position (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (here : pre ++ [entry] <+: entries) :
    Runtime.History.Aligned entry.prior (pre.flatMap Entry.actions) ∧
    ∃ ops previous next, ops <+: calls ∧
      Recorded p cfg mode startTime ops previous epoch next entry.output (pre ++ [entry]) ∧
      previous.2.outputs = #[passed entry.output] := by
  induction run with
  | @launch ops pair rc runtime report discovery init ready shown =>
    change pre ++ [entry] <+: [] ++ [firstEntry p rc report] at here
    rw [List.prefix_concat_iff,List.append_singleton_inj] at here
    rcases here with ⟨rfl,rfl⟩ | short
    · exact ⟨Runtime.History.Aligned.seed rc p.init.1,ops,pair,runtime,List.prefix_refl _,
        .launch discovery init ready shown,shown⟩
    · simp at short
  | quiet _ _ _ _ ih =>
    obtain ⟨aligned,ops,pair,next,bound,prior,shown⟩ := ih here
    exact ⟨aligned,ops,pair,next,bound.trans (List.prefix_append ..),prior,shown⟩
  | commit prior ok made ready shown eq stream ih =>
    rw [List.prefix_concat_iff,List.append_singleton_inj] at here
    rcases here with ⟨rfl,rfl⟩ | earlier
    · exact ⟨prior.ready.aligned,_,_,_,List.prefix_refl _,
        .commit prior ok made ready shown eq stream,shown⟩
    · obtain ⟨aligned,ops,pair,next,bound,witness,reported⟩ := ih earlier
      exact ⟨aligned,ops,pair,next,bound.trans (List.prefix_append ..),witness,reported⟩

/-- A public output, when present, is the final callback in the proof log.
The suffix is kept inside the backend and does not appear in this output. -/
theorem Recorded.latest (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    {report : HostOutput μ ε} (visible : report ∈ r.2.outputs) :
    ∃ before x, entries = before ++ [x] ∧ report = passed x.output ∧ x.output = last := by
  cases run with
  | launch _ _ _ shown =>
    rw [shown,Array.mem_singleton] at visible
    exact ⟨[],_,rfl,visible,rfl⟩
  | quiet _ _ _ shown => simp [shown.1] at visible
  | commit _ _ _ _ shown _ _ =>
    rw [shown,Array.mem_singleton] at visible
    exact ⟨_,_,rfl,visible,rfl⟩

/-- Exact entry and event index, with both the validator witness and the
replay position. The event in the public report is unchanged by redaction. -/
def Gesture (p : Program σ μ ε ρ) (entries : List (Entry σ μ ε ρ lim))
    (token : UserActivation) (time : Instant) : Prop :=
  ∃ before x after left e right, entries = before ++ x :: after ∧
    x.output.events = x.budget.events x.prior ∧
    Validator.Valid lim x.prior.host.route.stream x.output.events
      (x.budget.incoming p x.prior).state.route.stream ∧
    (passed x.output).events = left ++ e :: right ∧ Activation.genuine e = true ∧
    let earlier := before.flatMap Entry.actions ++ .clock x.prior.host.clock.now :: left.map Action.input
    (∃ later, entries.flatMap Entry.actions = earlier ++ .input e :: later) ∧
    ((replay lim earlier).observe e).2 = some token ∧ (replay lim earlier).now = time

/-- The reported position witnesses a mint even after its token has expired. -/
theorem Gesture.mint (h : Gesture p entries token time) :
    Mint lim (entries.flatMap Entry.actions) token time := by
  obtain ⟨_,_,_,_,e,_,_,_,_,_,g,⟨later,eq⟩,hit,stamp⟩ := h
  exact ⟨_,e,later,eq,g,hit,stamp⟩

/-- Invert a trace mint to the actual validated report at that entry.
The same argument handles grouped, repaired and single inputs. -/
theorem Recorded.gesture (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (mint : Mint lim (entries.flatMap Entry.actions) token time) :
    Gesture p entries token time := by
  obtain ⟨left,e,right,eq,g,hit,stamp⟩ := mint
  obtain ⟨before,x,after,front,back,split,localEq,head,_⟩ :=
    split_occurrence Entry.actions entries left right (.input e) eq
  obtain ⟨_,actual⟩ := run.ready.actual x (by rw [split]; simp)
  obtain ⟨batch,tail,report,events,valid,pos,_⟩ := Budget.position actual localEq
  rw [head,pos] at hit stamp eq
  exact ⟨before,x,after,batch,e,tail,split,events,valid,report,g,⟨right,eq⟩,hit,stamp⟩

/-- The runtime accepts exactly the validated gestures within the inclusive
window at the current scheduler time, for every initialized prefix. -/
theorem Recorded.accepts_iff (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (token : UserActivation) :
    rt.host.route.activation.accepts lim token = true ↔
      ∃ time, Gesture p entries token time ∧ time ≤ rt.host.clock.now ∧
        rt.host.clock.now ≤ time + lim.activationWindow := by
  have h := run.ready.aligned
  rw [← h.sync,h.ledger,accepts_iff_mint]
  exact ⟨fun ⟨t,m,live⟩ => ⟨t,run.gesture m,live⟩,
    fun ⟨t,w,live⟩ => ⟨t,w.mint,live⟩⟩

/-- The driver-facing ledger repeats the synchronized sample. It has
exactly the same acceptance decisions, including at the deadline. -/
theorem Recorded.ledger (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    {ledger : Activation.State} (found : r.1.ledger = some ledger) (token : UserActivation) :
    ledger.now = rt.host.clock.now ∧
    (ledger.accepts lim token = true ↔ ∃ time, Gesture p entries token time ∧
      time ≤ rt.host.clock.now ∧ rt.host.clock.now ≤ time + lim.activationWindow) := by
  rw [State.ledger,run.ready.running.active,Option.map_some] at found
  cases Option.some.inj found
  rw [← run.accepts_iff,← run.ready.aligned.sync]
  refine ⟨by simp [Activation.State.tick],?_⟩
  rw [Activation.State.accepts_iff,Activation.State.accepts_iff]
  constructor
  · rintro ⟨t,mem,lo,hi⟩
    exact ⟨t,Activation.State.tick_recorded _ _ _ mem,by simpa [Activation.State.tick] using lo,
      by simpa [Activation.State.tick] using hi⟩
  · rintro ⟨t,mem,lo,hi⟩
    exact ⟨t,List.mem_filter.mpr ⟨mem,by simp [hi]⟩,
      by simpa [Activation.State.tick] using lo,by simpa [Activation.State.tick] using hi⟩


/-- Publication can add only a sample of the already observed time. -/
theorem Entry.publication (x : Entry σ μ ε ρ lim)
    (prior : Runtime.History.Aligned x.prior past) :
    (∃ extra, x.actions = x.issue ++ extra) ∧
    (replay lim (past ++ x.actions)).now = (replay lim (past ++ x.issue)).now := by
  obtain ⟨before,cs,b,output⟩ := x
  change Runtime.History.Aligned before past at prior
  rw [Activation.Trace.append,Activation.Trace.append,← prior.ledger]
  cases b with
  | input stage i =>
    have sync := stage.aligned prior
    have now := Runtime.History.issue_now (stage.prepare before) i sync.sync
    unfold Runtime.History.issueLedger at now
    rw [(stage.preserved before).1] at now
    simp only [actions,issue,Budget.actions,Budget.beforeIssue,Runtime.History.stepActions]
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [List.foldl_append]
    split <;> simp only [List.foldl_cons,List.foldl_nil,advance,Activation.State.tick,now,Nat.max_self]
  | pointer late raw =>
    simp only [actions,issue,Budget.actions,Budget.beforeIssue,History.actions]
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [List.foldl_append]
    split <;> simp only [List.foldl_cons,List.foldl_nil,advance,Activation.State.tick,batch_time,
      prior.sync,Nat.max_self]

variable {receipt : Commands.Receipt μ ε} {request : Privileged}
  {before after : List (Commands.Receipt μ ε)} {report : HostOutput μ ε}

/-- At any earlier report, recover the precise issuing prefix rather than
using the current clock of a potentially expired trace. -/
theorem Recorded.issue_history (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (atEntry : entries = pre ++ entry :: post)
    (mem : receipt ∈ entry.output.records) (req : receipt.request = .privileged token request) :
    let issued := pre.flatMap Entry.actions ++ entry.issue
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    (replay lim issued).accepts lim token = true ∧
    ∃ time, Mint lim issued token time ∧ Gesture p (pre ++ [entry]) token time ∧
      time ≤ (replay lim issued).now ∧ (replay lim issued).now ≤ time + lim.activationWindow := by
  have here : pre ++ [entry] <+: entries := ⟨post,by rw [atEntry,List.append_assoc]; rfl⟩
  obtain ⟨aligned,_,_,_,_,prefixRun,_⟩ := run.position here
  obtain ⟨_,actual⟩ := run.ready.actual entry (by rw [atEntry]; simp)
  obtain ⟨cmd,checked,live,_⟩ := Budget.privileged actual mem req
  have accept : (replay lim (pre.flatMap Entry.actions ++ entry.issue)).accepts lim token = true := by
    rw [Activation.Trace.append,← aligned.ledger]
    exact live
  obtain ⟨time,mint,bounds⟩ := (accepts_iff_mint _ _ _).mp accept
  refine ⟨cmd,checked,accept,time,mint,prefixRun.gesture ?_,bounds⟩
  obtain ⟨extra,eq⟩ := (entry.publication aligned).1
  rw [List.flatMap_append,List.flatMap_singleton,eq,← List.append_assoc]
  exact mint.append extra

/-- The source command is at the exact decision index, counted across
all prior reports and all refusals. Equal commands are not collapsed. -/
theorem Recorded.receipt_position (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (atEntry : entries = pre ++ entry :: post)
    (position : entry.output.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request) :
    p.init.2 ++ entries.flatMap (Entry.created mode p) =
      (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
      Cmd.guarded token request ::
        ((Commands.commanded after).map Commands.Receipt.command ++
          post.flatMap Entry.decided ++ last.retryCommands) := by
  have cmd := (run.issue_history atEntry (receipt := receipt) (by rw [position]; simp) req).1
  have localEq : entry.decided = (Commands.commanded before).map Commands.Receipt.command ++
      Cmd.guarded token request :: (Commands.commanded after).map Commands.Receipt.command := by
    simp [Entry.decided,Commands.commanded,position,List.filter_append,req,Commands.Request.ticket?,cmd]
  rw [← run.ready.ordered,atEntry,List.flatMap_append,List.flatMap_cons,localEq]
  simp only [List.append_assoc,List.cons_append]

/-- A privileged request in the latest public report passed command checks
and is still usable at the sampled runtime clock, even after rollback. -/
theorem Recorded.privileged (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (visible : report ∈ r.2.outputs) (pos : report.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    rt.host.route.activation.accepts lim token = true ∧
    (∃ time, Gesture p entries token time ∧ time ≤ rt.host.clock.now ∧
      rt.host.clock.now ≤ time + lim.activationWindow) ∧
    ∃ earlier x, entries = earlier ++ [x] ∧ x.output = last ∧
      (replay lim (earlier.flatMap Entry.actions ++ x.issue)).accepts lim token = true ∧
      p.init.2 ++ entries.flatMap (Entry.created mode p) =
        (earlier.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token request ::
          ((Commands.commanded after).map Commands.Receipt.command ++ last.retryCommands) := by
  obtain ⟨earlier,x,split,rfl,output⟩ := run.latest visible
  have records : x.output.records = before ++ receipt :: after := pos
  obtain ⟨cmd,checked,live,time,_,gesture,lo,hi⟩ := run.issue_history split (receipt := receipt)
    (by rw [records]; simp) req
  have aligned := (run.position (pre := earlier) (entry := x) (by rw [split]; exact List.prefix_refl _)).1
  have now : rt.host.clock.now = (replay lim (earlier.flatMap Entry.actions ++ x.issue)).now := by
    rw [← run.ready.aligned.sync,run.ready.aligned.ledger,split,List.flatMap_append,
      List.flatMap_singleton,(x.publication aligned).2]
  rw [← split] at gesture
  have valid := And.intro (show time ≤ rt.host.clock.now by rw [now]; exact lo)
    (show rt.host.clock.now ≤ time + lim.activationWindow by rw [now]; exact hi)
  refine ⟨cmd,checked,(run.accepts_iff _).mpr ⟨time,gesture,valid⟩,⟨time,gesture,valid⟩,
    earlier,x,split,output,live,?_⟩
  simpa [List.append_assoc] using run.receipt_position split records req


/-- Every genuine observation in a gesture witness occurs in an actual
public report. The operation prefix and entry prefix are both retained. -/
theorem Recorded.mint_report (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (gesture : Gesture p entries token time) :
    ∃ ops pair next earlier x later left e right,
      ops <+: calls ∧ entries = earlier ++ x :: later ∧
      Recorded p cfg mode startTime ops pair epoch next x.output (earlier ++ [x]) ∧
      pair.2.outputs = #[passed x.output] ∧ (passed x.output).events = left ++ e :: right ∧
      Activation.genuine e = true ∧
      let prior := replay lim (earlier.flatMap Entry.actions ++
        .clock x.prior.host.clock.now :: left.map Action.input)
      (prior.observe e).2 = some token ∧ prior.now = time := by
  obtain ⟨earlier,x,later,left,e,right,split,_,_,pos,g,_,hit,stamp⟩ := gesture
  have here : earlier ++ [x] <+: entries := ⟨later,by rw [split,List.append_assoc]; rfl⟩
  obtain ⟨_,ops,pair,next,atCall,prior,visible⟩ := run.position here
  exact ⟨ops,pair,next,earlier,x,later,left,e,right,atCall,split,prior,visible,pos,g,hit,stamp⟩

/-- Startup and protocol-only discovery emit no privileged report.
Thereafter each visible privileged receipt has a checked source at its
exact command position and a live validated gesture in this same lifetime. -/
theorem Execution.privileged (run : Execution p cfg mode startTime calls (.ok r))
    (visible : report ∈ r.2.outputs) (pos : report.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    ∃ epoch rt last entries time earlier x,
      Recorded p cfg mode startTime calls r epoch rt last entries ∧
      entries = earlier ++ [x] ∧ x.output = last ∧
      (replay lim (earlier.flatMap Entry.actions ++ x.issue)).accepts lim token = true ∧
      rt.host.route.activation.accepts lim token = true ∧
      Gesture p entries token time ∧ time ≤ rt.host.clock.now ∧
      rt.host.clock.now ≤ time + lim.activationWindow ∧
      p.init.2 ++ entries.flatMap (Entry.created mode p) =
        (earlier.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token request ::
          ((Commands.commanded after).map Commands.Receipt.command ++ last.retryCommands) := by
  rcases run.record with ⟨_,_,none⟩ | ⟨epoch,rt,last,entries,recorded⟩
  · simp [none] at visible
  obtain ⟨cmd,checked,live,⟨time,g,lo,hi⟩,earlier,x,split,output,issue,order⟩ :=
    recorded.privileged visible pos req
  exact ⟨cmd,checked,epoch,rt,last,entries,time,earlier,x,recorded,split,output,issue,live,g,lo,hi,order⟩

private theorem issue_events (ok : b.run mode p rt last = (next,host))
    (has : host.events ≠ []) :
    b.beforeIssue rt = .clock rt.host.clock.now :: host.events.map Action.input := by
  rw [(Budget.validated ok).1] at has ⊢
  cases b with
  | pointer late raw => rfl
  | input stage i =>
    cases i <;> try exact False.elim (has rfl)
    simp only [Budget.beforeIssue,Runtime.History.inputActions,Budget.events,
      Runtime.History.inputEvents,(stage.preserved rt).2.1,(stage.preserved rt).2.2]

/-- Conversely every qualifying event in a reported callback really
mints a usable token, even if later events in that group also qualify.
The witness contains the exact pre-event state and serial number. -/
theorem Execution.genuine (run : Execution p cfg mode startTime calls (.ok r))
    (visible : report ∈ r.2.outputs) {front back : List Event} {e : Event}
    (pos : report.events = front ++ e :: back) (g : Activation.genuine e = true) :
    ∃ epoch rt last entries earlier x token,
      Recorded p cfg mode startTime calls r epoch rt last entries ∧
      entries = earlier ++ [x] ∧ x.output = last ∧
      Gesture p entries token rt.host.clock.now ∧
      rt.host.route.activation.accepts lim token = true ∧
      let start := x.prior.host.route.activation.tick lim x.prior.host.clock.now
      let prior := (front.map Action.input).foldl (advance lim) start
      (prior.observe e).2 = some token ∧ token.serial = prior.issued ∧
      x.prior.host.route.activation.issued ≤ token.serial ∧ token.serial < rt.host.route.activation.issued := by
  rcases run.record with ⟨_,_,none⟩ | ⟨epoch,rt,last,entries,recorded⟩
  · simp [none] at visible
  obtain ⟨earlier,x,split,rfl,output⟩ := recorded.latest visible
  have aligned := (recorded.position (pre := earlier) (entry := x)
    (by rw [split]; exact List.prefix_refl _)).1
  obtain ⟨_,ok⟩ := recorded.ready.actual x (by simp [split])
  have batch : x.output.events = front ++ e :: back := pos
  have prefixEq : x.issue = .clock x.prior.host.clock.now :: x.output.events.map Action.input :=
    issue_events ok (by simp [batch])
  obtain ⟨⟨extra,eq⟩,time⟩ := x.publication aligned
  let start := x.prior.host.route.activation.tick lim x.prior.host.clock.now
  let prior := (front.map Action.input).foldl (advance lim) start
  obtain ⟨_,token,hit,serial,_⟩ := prior.minted lim e g
  have now : rt.host.clock.now = start.now := by
    rw [← recorded.ready.aligned.sync,recorded.ready.aligned.ledger,split,List.flatMap_append,
      List.flatMap_singleton,time,prefixEq,Activation.Trace.append,← aligned.ledger,
      List.foldl_cons,batch_time]
    rfl
  have minted : Mint lim (entries.flatMap Entry.actions) token rt.host.clock.now := by
    refine ⟨earlier.flatMap Entry.actions ++ .clock x.prior.host.clock.now :: front.map Action.input,
      e,back.map Action.input ++ extra,?_,g,?_,?_⟩
    · simp only [split,List.flatMap_append,List.flatMap_singleton,eq,prefixEq,batch,List.map_append,
        List.map_cons,List.cons_append,List.append_assoc]
    · rw [Activation.Trace.append,← aligned.ledger,List.foldl_cons]
      exact hit
    · rw [Activation.Trace.append,← aligned.ledger,List.foldl_cons,batch_time,now]
      rfl
  have gesture := recorded.gesture minted
  refine ⟨epoch,rt,last,entries,earlier,x,token,recorded,split,output,gesture,
    (recorded.accepts_iff _).mpr ⟨_,gesture,Nat.le_refl _,Nat.le_add_right _ _⟩,hit,serial,?_,?_⟩
  · rw [serial]
    exact (fold_mono lim start (front.map Action.input)).2
  · rw [recorded.ready.aligned.ledger]
    exact minted.bounds.1


/-- Neither clock rollback nor rendering rollback can reuse an earlier
serial. This also covers prefixes between repeated attempts. -/
theorem Recorded.monotone (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    (earlier : pre <+: entries) :
    (replay lim (pre.flatMap Entry.actions)).now ≤ rt.host.clock.now ∧
      (replay lim (pre.flatMap Entry.actions)).issued ≤ rt.host.route.activation.issued := by
  rw [← run.ready.aligned.sync,run.ready.aligned.ledger]
  obtain ⟨tail,eq⟩ := earlier
  rw [← eq,List.flatMap_append]
  exact Activation.Trace.mono ..

/-- A driver-facing token is live up to and including the absolute
deadline measured from discovery. The later sample is a pure recheck,
which an external driver must actually perform to rely on this result. -/
theorem Recorded.recheck (run : Recorded p cfg mode startTime calls r epoch rt last entries)
    {ledger : Activation.State} (found : r.1.ledger = some ledger)
    (gesture : Gesture p entries token time) (sample : Instant) :
    (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
      epoch + rt.host.clock.now ≤ epoch + (time + lim.activationWindow) ∧
      sample ≤ epoch + (time + lim.activationWindow) := by
  rw [State.ledger,run.ready.running.active,Option.map_some] at found
  cases Option.some.inj found
  have m := (gesture.mint.append [.clock rt.host.clock.now]).append [.clock (sample - epoch)]
  have eq := m.accepts_iff
  rw [snoc,snoc,advance,advance,← run.ready.aligned.ledger] at eq
  rw [eq]
  simp only [Activation.State.tick,run.ready.aligned.sync,Nat.max_self]
  rw [Nat.max_le,Nat.add_le_add_iff_left,Nat.sub_le_iff_le_add,Nat.add_comm epoch]

/-- Without a separate observation of the native clock the verified
handoff here ends at the backend's sampled time. The operation, token,
command, and eligible gesture all belong to that exact returned report. -/
theorem Execution.handoff (run : Execution p cfg mode startTime calls (.ok r))
    (visible : report ∈ r.2.outputs) (mem : receipt ∈ report.records)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    ∃ epoch rt last entries ledger time,
      Recorded p cfg mode startTime calls r epoch rt last entries ∧
      r.1.ledger = some ledger ∧ ledger.accepts lim token = true ∧
      Gesture p entries token time ∧ time ≤ ledger.now ∧ ledger.now ≤ time + lim.activationWindow ∧
      ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
        sample ≤ epoch + (time + lim.activationWindow) := by
  obtain ⟨before,after,position⟩ := List.append_of_mem mem
  obtain ⟨cmd,checked,epoch,rt,last,entries,time,_,_,recorded,_,_,_,_,gesture,lo,hi,_⟩ :=
    run.privileged visible position req
  let ledger := rt.host.route.activation.tick lim rt.host.clock.now
  have found : r.1.ledger = some ledger := by rw [State.ledger,recorded.ready.running.active]; rfl
  have eq := recorded.ledger found token
  refine ⟨cmd,checked,epoch,rt,last,entries,ledger,time,recorded,found,
    eq.2.mpr ⟨time,gesture,lo,hi⟩,gesture,by rw [eq.1]; exact lo,by rw [eq.1]; exact hi,?_⟩
  intro sample
  rw [recorded.recheck found gesture,and_iff_right (Nat.add_le_add_left hi _)]

/-! ## What a program can make the window keep (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- After every successful call of a run, what a window in use keeps is within the limits. -/
theorem Execution.sound (run : Execution p cfg mode startTime calls (.ok r)) : r.1.Sound := by
  generalize heq : (Except.ok r : Result _) = result at run
  induction run generalizing r with
  | start ok => cases heq; exact start_sound ok
  | @next _ previous op _ _ ok ih =>
    cases heq
    have before := ih rfl
    cases op with
    | step input => exact step_sound ok before
    | keymap bytes => exact keymap_sound ok before
    | served => exact served_sound ok before
    | pasted result => exact pasted_sound ok before
    | repeated time => exact repeated_sound ok before
    | denied source => exact denied_sound ok before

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

/-- Every successful call of a run in which the program has started leaves the queue alone or moves it:
`Runtime.Native.Feed.Moves`. -/
theorem Execution.moves (run : Execution p cfg mode startTime calls (.ok previous))
    {rt : Runtime.State σ μ lim} (active : previous.1.runtime = some rt)
    (ok : op.invoke previous.1 = .ok r) :
    (r.2.outputs = #[] ∧ r.1.deferred = previous.1.deferred) ∨
    ∃ b : Budget μ ρ, b.feed.Moves mode p (b.prior rt) previous.1.deferred r.1.deferred := by
  rcases run.record with ⟨_,absent,_⟩ | ⟨epoch,now,last,_,recorded⟩
  · rw [absent] at active; cases active
  have prior := recorded.ready
  cases Option.some.inj (active.symm.trans prior.running.active)
  rcases prior.running.invoke ok with ⟨same,quiet⟩ | ⟨b,made⟩
  · exact .inl ⟨quiet.1,same.suffix.trans prior.running.suffix.symm⟩
  obtain ⟨_,next,host,_,_,call,installed⟩ := made.installed
  refine .inr ⟨b,?_⟩
  have h := Runtime.Native.Feed.run_progress mode p (b.prior rt) last.retryCommands b.feed
  rw [← b.run_feed,call] at h
  rw [State.deferred,State.deferred,prior.running.suffix,installed.suffix]
  exact h

end LeanGtk.Wayland.Backend.History

import LeanGtk.App.SingleHistory
import LeanGtk.Backend.Interface
import LeanGtk.Backend.X11.Session

/-! # X11 runtime bridge (Plan.md §3.3, §4.10)

Start once with a monotone nanosecond sample. Queue each display batch
exactly once, draining partial writes before replacing the driver's buffer.
Use pump while more is set. Otherwise feed display fragments up to readLimit
and clock samples at wakeAt or immediately before external input. Signal EOF
with a disconnected window input. A closed window input requests orderly
shutdown from the driver after launch. Malformed wire data is a terminal error.
The backend never reads a socket or executes an application effect.
-/

namespace LeanGtk.X11.Backend
open Bytes LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Driver-selected fonts and host policy. Geometry and byte order come
from the negotiated session, not an independently configured render target. -/
structure Config (μ : Type) (lim : Limits) where
  startup : Startup.Config
  fonts : LayoutFonts lim
  env : Env := {}
  background : Rgba := .ofRgb 255 255 255
  host : Host.Config μ lim := {}
  /-- Finite interaction feedback, subject to system and local motion preferences. -/
  controlMotion : Bool := true
  /-- Maximum decoder, encoder, upload and runtime transitions in one turn. -/
  quantum : Nat := 64
  /-- Stable driver-selected identity, independent of changing scene titles. -/
  applicationName : String := "LeanGtk"

/-- A single program and connection. The selected ordinary or local mode
is captured once by the two pure runtime transitions. -/
structure State (σ μ ε ρ : Type) (lim : Limits) where
  cfg : Config μ lim
  session : Option (Session.State lim) := none
  runtime : Option (Runtime.State σ μ lim) := none
  now : Instant := 0
  epoch : Instant := 0
  private launch : Runtime.Config μ lim → Runtime.State σ μ lim × HostOutput μ ε
  private advance : Runtime.State σ μ lim → HostInput μ ρ → List (Cmd μ ε) →
    Runtime.State σ μ lim × HostOutput μ ε
  private reader : Reader := Reader.ofBytes .empty "X11"
  private inspect : Bool := false
  private inputs : List (HostInput μ ρ) := []
  private commands : List (Cmd μ ε) := []
  private retry : List (Host.Pending μ) := []
  private uploads : Array PresentOp := #[]
  private uploading : Bool := false
  private stopped : Bool := false
  private exitCode : Option UInt32 := none


/-- The size of the unread fragment. Useful for transport diagnostics. -/
def State.buffered (s : State σ μ ε ρ lim) : Nat := s.reader.remaining

private def State.disconnected (s : State σ μ ε ρ lim) : State σ μ ε ρ lim :=
  {s with stopped := true, inspect := false, reader := Reader.ofBytes .empty "X11"
          uploads := #[], exitCode := if s.runtime.isNone then some 1 else s.exitCode
          session := s.session.map fun wire => {wire with client := wire.client.close}}

private def State.offer (s : State σ μ ε ρ lim) (xs : List (HostInput μ ρ)) :
    Result (State σ μ ε ρ lim) := do
  lim.check .eventQueue (s.inputs.length + xs.length)
  return {s with inputs := s.inputs ++ xs}

private def State.accept (s : State σ μ ε ρ lim) (e : HostInput μ ρ) :
    Result (State σ μ ε ρ lim) := do
  match e with
  | .pump => return s
  | .native (.window .disconnected) => return s.disconnected
  | .native (.window .closed) =>
    if s.runtime.isNone || s.stopped || s.exitCode.isSome then
      throw (.invalidArgument "X11 shutdown requires a running window")
    s.offer [e]
  | .scale _ => throw (.invalidArgument "X11 scale must agree with the display session")
  | .native _ | .retry _ => throw (.invalidArgument "X11 input requires validated display bytes")
  | .display bytes =>
    if s.stopped then throw (.protocol "X11" "read after disconnect")
    if bytes.isEmpty then return s
    let reader ← Client.append lim s.reader bytes
    return {s with reader,inspect := true}
  | .clock time =>
    let now := max s.now time
    let next := {s with now}
    if s.runtime.isNone || s.exitCode.isSome || s.stopped then return next
    next.offer [.clock (now - s.epoch)]
  | _ =>
    if s.exitCode.isSome || s.stopped then throw (.invalidArgument "X11 runtime stopped")
    s.offer [e]

private def State.tail (s : State σ μ ε ρ lim) (session : Session.State lim) (r : Reader) :
    State σ μ ε ρ lim :=
  {s with session := some session, inspect := !r.atEnd
          reader := if r.atEnd then Reader.ofBytes .empty "X11" else r}

private def State.incomplete (s : State σ μ ε ρ lim) (n : Nat) :
    Result (State σ μ ε ρ lim) := do
  if n == 0 then throw (.protocol "X11" "empty read demand")
  lim.check .displayReply (s.buffered + n)
  return {s with inspect := false}

private def State.read (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) := do
  let some wire := s.session | do
    match ← Startup.connect lim s.cfg.startup s.reader with
    | .need n => s.incomplete n
    | .ready session rest => return s.tail session rest
  match ← wire.receive s.reader with
  | .need n => s.incomplete n
  | .ready next msg events rest =>
    let after := s.tail next rest
    if next.client.closed then
      match msg with
      | .response d =>
        if let .error err := d.response then
          throw (.protocol "X11" s!"server error at sequence {err.sequence}, opcode {err.major}")
      | _ => pure ()
      return after.disconnected
    after.offer (events.map HostInput.native)

private def State.config (s : State σ μ ε ρ lim) (wire : Session.State lim) :
    Result (Runtime.Config μ lim) := do
  let raster ← wire.raster
  return { context := {fonts := s.cfg.fonts, env := s.cfg.env, scale := wire.scale,
                       constraints := .tight wire.logicalSize}
           target := {raster with background := s.cfg.background}, host := s.cfg.host,
           controlMotion := s.cfg.controlMotion }

/-- A host command suffix is a retry argument on every subsequent runtime
step. It is not, by itself, an instruction to busy-poll a full task queue. -/
private def State.continue? (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) :
    Option (HostInput μ ρ) :=
  Runtime.continuation rt {retry := s.retry,retryCommands := s.commands}

private def State.commit (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) : Result (State σ μ ε ρ lim) := do
  let next := {s with runtime := some rt,commands := out.retryCommands,retry := out.retry,
                      exitCode := out.exit}
  if s.stopped then return next
  let some wire := s.session | throw (.protocol "X11" "no established session")
  if out.exit.isSome then
    return {next with session := some (← wire.close), inputs := []}
  if !out.published then return next
  -- Finish any title writes before admitting the whole native frame. This
  -- lets an upload use the full queue budget even when the title changed.
  return {next with session := some (← wire.setTitle rt.title), uploads := out.present}

private inductive Work where
  | write | read | launch | upload | runtime | idle
  deriving DecidableEq

private def State.work (s : State σ μ ε ρ lim) : Work := Id.run do
  let input := if s.inspect then Work.read else Work.idle
  let some wire := s.session | return input
  if !s.stopped then
    if wire.writable then return .write
    -- The original operation remains queued while waiting for a barrier.
    -- Keep reading, including events preceding that reply, in wire order.
    if wire.pending != 0 then return input
    if s.exitCode.isSome || !wire.ready then return input
    if s.runtime.isNone then return .launch
    if !s.uploads.isEmpty then return .upload
  let some rt := s.runtime | return input
  if s.exitCode.isSome then return input
  if (s.continue? rt).isSome || !s.inputs.isEmpty || (s.stopped && !rt.closed) then
    return .runtime
  return input

private def State.nextInput (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) :
    State σ μ ε ρ lim × HostInput μ ρ :=
  match s.continue? rt with
  | some e => (s,e)
  | none =>
    match s.inputs with
    | e :: rest => ({s with inputs := rest},e)
    | [] => (s,.native (.window .disconnected))

-- Only native application channels escape the bridge. The backend handles
-- transport, continuations and shutdown, including the final X11 round trip.
private def external (o : HostOutput μ ε) : HostOutput μ ε :=
  {o with display := .empty,present := #[],retryCommands := [],retry := [],
          wakeAt := none,exit := none}

private def State.output (s : State σ μ ε ρ lim) (bytes : ByteArray)
    (outputs : Array (HostOutput μ ε)) : Output μ ε :=
  let more := s.work != .idle
  let wake := do
    guard (!more && !s.stopped && s.exitCode.isNone)
    let wire ← s.session
    guard (wire.pending == 0)
    let rt ← s.runtime
    let time ← (Runtime.schedule rt s.retry).wakeAt
    return s.epoch + time
  {display := bytes,outputs,more,wakeAt := wake
   readLimit := if more || s.stopped then 0 else lim.displayReply - s.buffered
   exit := if s.stopped && !more then s.exitCode else none}

/-- A bounded turn. Preserve partial reads and unissued commands. Display
packets are returned whole and their combined size is at most displayReply.
Supply pump while more is true, before accepting further external inputs. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let mut s ← state.accept input
  let mut bytes := ByteArray.empty
  let mut outputs := #[]
  let mut uploaded := 0
  for _ in [:min lim.eventQueue state.cfg.quantum] do
    match s.work with
    | .idle => break
    | .read => s ← s.read
    | .write =>
      let some wire := s.session | throw (.protocol "X11" "missing write session")
      let some w ← wire.poll | throw (.protocol "X11" "inconsistent write readiness")
      lim.check .displayReply w.bytes.size
      if bytes.size + w.bytes.size > lim.displayReply then break
      bytes := bytes ++ w.bytes
      let complete := s.uploading && w.state.pending == 0
      if complete then uploaded := uploaded + 1
      s := {s with session := some w.state, uploading := s.uploading && !complete}
    | .upload =>
      let some wire := s.session | throw (.protocol "X11" "missing presentation session")
      let next ← wire.present s.uploads
      s := {s with session := some next,uploads := #[],uploading := next.pending != 0}
    | .launch =>
      let some wire := s.session | throw (.protocol "X11" "missing launch session")
      let (rt,out) := s.launch (← s.config wire)
      s ← State.commit {s with epoch := s.now} rt out
      outputs := outputs.push (external out)
    | .runtime =>
      let some rt := s.runtime | throw (.protocol "X11" "missing runtime")
      let (next,e) := s.nextInput rt
      let (rt,out) := s.advance rt e s.commands
      s ← next.commit rt out
      outputs := outputs.push (external out)
  return (s,{s.output bytes outputs with uploaded})

/-- Create the setup packet. The program starts exactly once when the session
maps its window. Host time is absolute monotone nanoseconds. Runtime time
starts at zero at the most recent clock sample before the first publication. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if cfg.quantum == 0 || lim.eventQueue == 0 || lim.msgsPerFrame == 0 then
    throw (.invalidArgument "X11 bridge needs positive turn and message budgets")
  let bytes ← Startup.begin lim cfg.startup authName authData
  let state : State σ μ ε ρ lim := {
    cfg,now,launch := Runtime.startWith mode p,advance := fun s e cmds => Runtime.stepWith mode p s e cmds }
  return (state,state.output bytes #[])

/-- Backend-neutral transition interface over the same pure X11 state. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

/-! ## Single-runtime history

Keep full reports in the proof. The host only sees the exact projection
made by the bridge, with its internal retry fields removed. -/

open Runtime.History

/-- A runtime report as observed by the driver. -/
def reported (entry : Entry σ μ ε ρ lim) : HostOutput μ ε := external entry.output

theorem reported_records (entry : Entry σ μ ε ρ lim) :
    (reported entry).records = entry.output.records := rfl

variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {s t : State σ μ ε ρ lim} {out : Output μ ε} {i : HostInput μ ρ}
  {reports : List (HostOutput μ ε)} {host : Host.Config μ lim}

/-- The runtime bindings and the full producer state. The transport may
change while this projection stays fixed. -/
private def State.producer (s : State σ μ ε ρ lim) :=
  (s.launch,s.advance,s.runtime,s.retry,s.commands,s.cfg.host)

/-- Initialization installs the two callbacks. Discovery has no runtime
reports. From launch onward the bridge retains exactly the command and
message suffix of its last budget. `host` has the options that the driver gave, and the application
started with them. -/
def Consistent (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (host : Host.Config μ lim)
    (s : State σ μ ε ρ lim) (reports : List (HostOutput μ ε)) : Prop :=
  s.launch = Runtime.startWith mode p ∧ s.advance = (fun rt e cmds => Runtime.stepWith mode p rt e cmds) ∧
    s.cfg.host = host ∧ ((s.runtime = none ∧ reports = []) ∨
      ∃ cfg rt last entries, cfg.host = host ∧ s.runtime = some rt ∧
        Run p cfg mode p.init.1 p.init.2 rt last entries ∧ entries.map reported = reports ∧
        s.retry = last.retry ∧ s.commands = last.retryCommands)

private theorem Consistent.same (h : Consistent p mode host s reports)
    (eq : t.producer = s.producer) : Consistent p mode host t reports := by
  simp only [State.producer,Prod.mk.injEq] at eq
  rcases eq with ⟨launch,advance,rt,retry,commands,given⟩
  unfold Consistent
  rw [launch,advance,rt,retry,commands,given]
  exact h

theorem Consistent.history (h : Consistent p mode host s reports) :
    (s.runtime = none ∧ reports = []) ∨
      ∃ cfg rt last entries, cfg.host = host ∧ s.runtime = some rt ∧
        Run p cfg mode p.init.1 p.init.2 rt last entries ∧ entries.map reported = reports := by
  rcases h.2.2.2 with off | ⟨cfg,rt,last,entries,given,stored,run,seen,_⟩
  · exact .inl off
  exact .inr ⟨cfg,rt,last,entries,given,stored,run,seen⟩

private theorem accept_producer (ok : s.accept i = .ok t) : t.producer = s.producer := by
  simp only [State.accept,State.offer,bind,Except.bind,pure,Except.pure,throw,
    throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem read_producer (ok : s.read = .ok t) : t.producer = s.producer := by
  simp only [State.read,State.offer,State.incomplete,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem commit_producer {rt : Runtime.State σ μ lim} {o : HostOutput μ ε}
    (ok : s.commit rt o = .ok t) :
    t.producer = (s.launch,s.advance,some rt,o.retry,o.retryCommands,s.cfg.host) := by
  simp only [State.commit,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem launch_empty (h : s.work = .launch) : s.runtime = none := by
  simp only [State.work,Id.run,pure] at h
  repeat' split at h
  all_goals first | contradiction | simp_all


private theorem committed {rt : Runtime.State σ μ lim} {o : HostOutput μ ε}
    {cfg : Runtime.Config μ lim} {entries : List (Entry σ μ ε ρ lim)}
    (bound : Consistent p mode host s reports)
    (eq : t.producer = (s.launch,s.advance,some rt,o.retry,o.retryCommands,s.cfg.host))
    (run : Run p cfg mode p.init.1 p.init.2 rt o entries) (given : cfg.host = host) :
    Consistent p mode host t (entries.map reported) := by
  simp only [State.producer,Prod.mk.injEq] at eq
  rcases eq with ⟨launch,advance,stored,retry,commands,same⟩
  exact ⟨launch.trans bound.1,advance.trans bound.2.1,same.trans bound.2.2.1,
    .inr ⟨cfg,rt,o,entries,given,stored,run,rfl,retry,commands⟩⟩

private theorem config_host {wire : Session.State lim} {cfg : Runtime.Config μ lim}
    (ok : s.config wire = .ok cfg) : cfg.host = s.cfg.host := by
  simp only [State.config,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rfl

private theorem launched {cfg : Runtime.Config μ lim} {wire : Session.State lim}
    (h : Consistent p mode host s reports) (config : s.config wire = .ok cfg)
    (work : s.work = .launch)
    (ok : State.commit {s with epoch := s.now} (s.launch cfg).1 (s.launch cfg).2 = .ok t) :
    Consistent p mode host t (reports ++ [external (s.launch cfg).2]) := by
  have empty := launch_empty work
  rcases h.2.2.2 with ⟨_,rfl⟩ | ⟨_,_,_,_,_,some,_⟩
  · have call : Runtime.startWith mode p cfg = ((s.launch cfg).1,(s.launch cfg).2) := by
      rw [h.1]
    exact committed h (commit_producer (s := {s with epoch := s.now}) ok) (Run.startWith p cfg mode call)
      ((config_host config).trans h.2.2.1)
  · rw [empty] at some
    contradiction

private theorem delivery {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
    (retry : s.retry = last.retry) (commands : s.commands = last.retryCommands) :
    (s.nextInput rt).1.producer = s.producer ∧
    (Runtime.continuation (ρ := ρ) rt last = none ∨
      Runtime.continuation rt last = some (s.nextInput rt).2) := by
  have same : s.continue? rt = Runtime.continuation rt last := by
    unfold State.continue?
    rw [retry,commands]
    rfl
  unfold State.nextInput
  rw [same]
  cases Runtime.continuation (ρ := ρ) rt last with
  | some => exact ⟨rfl,.inr rfl⟩
  | none => cases s.inputs <;> exact ⟨rfl,.inl rfl⟩

private theorem advanced {rt : Runtime.State σ μ lim} (h : Consistent p mode host s reports)
    (stored : s.runtime = some rt)
    (ok : (s.nextInput rt).1.commit (s.advance rt (s.nextInput rt).2 s.commands).1
      (s.advance rt (s.nextInput rt).2 s.commands).2 = .ok t) :
    Consistent p mode host t (reports ++ [external (s.advance rt (s.nextInput rt).2 s.commands).2]) := by
  rcases h.2.2.2 with ⟨off,_⟩ | ⟨cfg,prior,last,entries,given,found,run,rfl,retry,commands⟩
  · rw [off] at stored
    contradiction
  cases Option.some.inj (found.symm.trans stored)
  obtain ⟨same,selected⟩ := delivery (rt := rt) retry commands
  have call : Runtime.stepWith mode p rt (s.nextInput rt).2 last.retryCommands =
      s.advance rt (s.nextInput rt).2 s.commands := by rw [h.2.1,commands]
  have eq := commit_producer ok
  simp only [State.producer,Prod.mk.injEq] at same
  rw [same.1,same.2.1,same.2.2.2.2.2] at eq
  have result := committed h eq (run.step selected call) given
  rw [List.map_append,List.map_singleton] at result
  exact result


private theorem loop_keeps {α β : Type} (P : β → Prop) (f : α → β → Result (ForInStep β))
    (keep : ∀ a b r, P b → f a b = .ok r → P r.value) (xs : List α) (b c : β) (h : P b)
    (ok : forIn xs b f = .ok c) : P c := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil,pure,Except.pure] at ok; cases ok; exact h
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r e
    have k := keep _ _ _ h e
    cases r with
    | done b => cases ok; exact k
    | yield b => exact ih _ k ok

theorem start_consistent {cfg : Config μ lim} {name data : ByteArray} {now : Instant}
    (ok : start p cfg name data mode now = .ok (s,out)) :
    Consistent p mode cfg.host s out.outputs.toList := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩)

/-- A turn may finish before launch, or contain more than one runtime
budget. The full history survives either outcome in execution order. -/
theorem Consistent.step (h : Consistent p mode host s reports)
    (ok : Backend.step s i = .ok (t,out)) :
    Consistent p mode host t (reports ++ out.outputs.toList) := by
  simp only [Backend.step,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i a accepted
  split at ok <;> try contradiction
  rename_i last loop
  have k := loop_keeps (fun b : State σ μ ε ρ lim × ByteArray × Array (HostOutput μ ε) × Nat =>
      Consistent p mode host b.1 (reports ++ b.2.2.1.toList)) _ (by
    intro x b r inv call
    split at call
    all_goals
      repeat' split at call
      all_goals first
        | contradiction
        | (cases call; exact inv)
        | (rename_i e; have same := inv.same (read_producer e); cases call; exact same)
        | (cases call; exact inv.same rfl)
        | (rename_i e; have next := launched inv (by assumption) (by assumption) e; cases call
           simpa only [ForInStep.value,Array.toList_push,List.append_assoc] using next)
        | (rename_i stored _ _ e; have next := advanced inv stored e; cases call
           simpa only [ForInStep.value,Array.toList_push,List.append_assoc] using next)
    ) _ _ _ (by simpa using h.same (accept_producer accepted)) loop
  cases ok
  exact k

end LeanGtk.X11.Backend

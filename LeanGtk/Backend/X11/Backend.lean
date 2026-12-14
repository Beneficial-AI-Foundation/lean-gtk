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

end LeanGtk.X11.Backend

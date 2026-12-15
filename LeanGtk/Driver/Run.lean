import LeanGtk.Driver.Posix
import LeanGtk.Driver.Fonts
import LeanGtk.Backend.X11.Portal

/-! # Shared-model X11 host and optional scoped desktop bus (Plan.md §3.4, §4.10–11) -/
namespace LeanGtk.Driver
open Posix

variable {β σ μ ε ρ : Type}

private def serviceTurn (s : Loop.State β σ μ ε ρ) (bus : Socket) (r : Ready)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    IO (Loop.State β σ μ ε ρ) := do
  let t ← now
  let next ← try
    match s.work x out r t with
    | .error e => pure (s.failed e)
    | .ok .idle => pure s
    | .ok (.step (.application u)) =>
      let entropy ← if u.needsToken then IO.getRandomBytes 16 else pure .empty
      pure (s.serviceStep (.application {u with entropy}) t)
    | .ok (.step i) => pure (s.serviceStep i t)
    | .ok (.write bytes offset) =>
      pure (s.serviceStep (.written (← bus.writeChecked bytes offset (s.permit x out))) t)
    | .ok (.read n) =>
      match ← bus.read n with
      | none => pure s
      | some b => pure (s.serviceStep (if b.isEmpty then .eof else .read b) t)
  catch e => pure (s.failed (.protocol "D-Bus" e.toString))
  if next.service.isNone then
    try bus.close catch e =>
      if next.stats.busError.isNone then
        return {next with stats.busError := some (.protocol "D-Bus" e.toString)}
  return next

private def exchange (s : Loop.State β σ μ ε ρ) (socket : Socket) (bus : Option Socket)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) (jobs : Bool) :
    IO (Loop.State β σ μ ε ρ) := do
  let p := s.plan x out jobs (← now)
  let (r,s) ← match bus.filter (fun _ => p.bus) with
    | some b => do
      let (display,service) ← if p.retryWrite then
          pure (← socket.poll p.writing p.timeoutMs,Ready.decode 2)
        else socket.pollPair b p.writing p.busWriting p.timeoutMs
      pure (display,← serviceTurn s b service x out)
    | none => do
      if p.readLimit == 0 && !p.writing && p.timeoutMs == some 0 then return s
      pure (← socket.poll p.writing p.timeoutMs,s)
  if r.readable || r.hangup || r.error then
    if p.writing && p.readLimit == 0 && !r.writable then throw (.userError "display input budget")
    if p.readLimit > 0 then
      if let some b ← socket.read p.readLimit then
        if p.writing && b.isEmpty then throw (.userError "display closed during upload")
        return {s with lost := b.isEmpty,buf := s.buf ++ b}
  return s

private def drive (p : Program σ μ ε ρ) (cfg : Config) (effect : ε → IO (Option ρ))
    (mode : Runtime.Mode μ) (socket : Socket) (backend : X11.Backend.Config μ .default)
    (name token : ByteArray) (bus : Option Socket) (service : Option (Loop.Service β σ μ ε)) :
    IO Stats := do
  let mut result ← checked (X11.Multi.start p backend name token mode (← now))
  let jobs ← IO.mkRef ([] : List ((WindowRoster.Owner × TaskId) × _root_.Task μ))
  let mut state : Loop.State β σ μ ε ρ := {service}
  try
    repeat
      let (st,out) := result
      let n ← if state.off < out.display.size then socket.write out.display state.off else pure 0
      state ← checked (state.sent out n cfg.stopAfter (← now) st.critical)
      if state.off < out.display.size then
        state ← exchange state socket bus st out false
        continue
      let mut replies := state.replies
      for o in out.outputs do
        if let some e := o.errors[0]? then throw (.userError e.toMessage)
        for (owner,r) in o.records do
          match r.request with
          | .app i e =>
            let reply ← effect e
            replies := replies ++ [reply.elim (.acknowledge owner i) (.effectDone owner i)]
          | .task i task => jobs.modify (· ++ [((owner,i),_root_.Task.spawn task.run)])
          | _ => pure ()
        for i in o.cancelTasks do
          if let some task := (← jobs.get).lookup i then IO.cancel task
          jobs.modify (·.eraseP (·.1 == i))
      if let some code := out.exit then return {state.stats with code}
      if state.checkJobs st out then
        for (key,task) in ← jobs.get do
          if ← IO.hasFinished task then
            jobs.modify (·.eraseP (·.1 == key))
            replies := replies ++ [.taskDone key.1 key.2 task.get]
            break
      state ← exchange {state with replies} socket bus st out (!(← jobs.get).isEmpty)
      let (next,input) := state.next st out (← now)
      state := next
      result ← checked (X11.Multi.step st input)
  finally
    for (_,task) in ← jobs.get do IO.cancel task

private def host (p : Program σ μ ε ρ) (cfg : Config) (effect : ε → IO (Option ρ))
    (mode : Runtime.Mode μ) (bus : Option (Loop.Grant σ μ ε)) : IO Stats := do
  let address ← match cfg.display with
    | some d => pure d
    | none => pure ((← IO.getEnv "DISPLAY").getD "")
  let (number,screen) ← checked (X11.Startup.display address)
  let (name,token) ← credentials number cfg.authority
  let startup := {screen,size := cfg.size,scale := cfg.scale,xsettings := true,title := "" : X11.Startup.Config}
  let backend := {startup,fonts := ← startupFonts cfg.fontDirectory,background := cfg.background,
                  host.interval := cfg.interval,applicationName := cfg.applicationName : X11.Backend.Config μ .default}
  withSocket number fun socket => do
    let some b := bus | return ← drive (β := Unit) p cfg effect mode socket backend name token none none
    withBus b.config.address fun peer uid => do
      let initial ← checked (Loop.start b.config uid (← now) b.hooks)
      drive p cfg effect mode socket backend name token (some peer) (some initial)

/-- Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked.
This entry point only opens the display connection. -/
def run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  host p cfg effect mode none

/-- Explicitly grant a second Unix connection and trusted pure service
callbacks alongside the display. Check Stats.busError on return. -/
def runWithBus {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (bus : Bus σ μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  host p cfg effect mode (some {Model := bus.Model,config := Loop.snapshots bus.config})

/-- Grant OpenURI and notification access on a dedicated local bus.
Completion messages target only the originating window generation. -/
def runWithPortals (p : Program σ μ ε ρ) (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats :=
  host p cfg effect mode (some (Loop.portals σ μ ε address complete))

end LeanGtk.Driver

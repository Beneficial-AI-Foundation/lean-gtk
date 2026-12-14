import LeanGtk.Driver.Display
import LeanGtk.Driver.Posix
import LeanGtk.Driver.Assets
import LeanGtk.Backend.X11.Multi
/-! # Shared-model X11 host (Plan.md §3.4, §4.10–11) -/
namespace LeanGtk.Driver
open Posix
/-- Local startup grants. Durations are ns. Stop after the first upload plus
the requested duration. Empty authority explicitly selects anonymous setup. -/
structure Config where
  display : Option String := none
  authority : Option String := none
  size : Size := ⟨640,480⟩
  background : Rgba := .ofRgb 255 255 255
  interval : Duration := 16666667
  stopAfter : Option Duration := none
  applicationName : String := "LeanGtk"
/-- Complete nonempty frames flushed to the socket, with monotone ns samples.
These are client submissions, independent of server scanout. -/
structure Stats where
  code : UInt32 := 0
  frames : Nat := 0
  first : Instant := 0
  last : Instant := 0
  deriving Repr
/-- Nanoseconds spanning frames minus one intervals. -/
def Stats.elapsed (s : Stats) := s.last - s.first

private def fonts : Result (LayoutFonts .default) := do
  let body ← Face.parse .default FontAsset.interRegular.bytes
  let strong ← Face.parse .default FontAsset.interSemiBold.bytes
  let mono ← Face.parse .default FontAsset.jetBrainsMono.bytes
  return {face := fun
    | .title | .headline => {primary := strong}
    | .monospaced => {primary := mono}
    | _ => {primary := body}}

-- Keep reading a bounded fragment under write pressure to avoid mutual blockage.
private def flush (socket : Socket) (bytes buf : ByteArray) (budget : Nat) : IO ByteArray := do
  let mut off := 0
  let mut acc := buf
  while off < bytes.size do
    let n ← socket.write bytes off
    off := off + n
    if n != 0 then continue
    let r ← socket.poll true (some 10000)
    if r.readable then
      if let some b ← socket.read (budget - acc.size) then
        if b.isEmpty then throw (.userError "display closed during upload")
        acc := acc ++ b
    else if !r.interrupted && !r.writable then throw (.userError "display write stalled")
  return acc

/-- Run to final server acknowledgement or EOF. Application effects are
interpreted in command order. Tasks run in the background and may be revoked. -/
def run {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Config := {})
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats := do
  let address ← match cfg.display with
    | some d => pure d
    | none => pure ((← IO.getEnv "DISPLAY").getD "")
  let (number,screen) ← checked (X11.Startup.display address)
  let (name,token) ← credentials number cfg.authority
  let startup := {screen,size := cfg.size,title := "" : X11.Startup.Config}
  let backend := {startup,fonts := ← checked fonts,background := cfg.background,
                  host.interval := cfg.interval,applicationName := cfg.applicationName : X11.Backend.Config μ .default}
  withSocket number fun socket => do
    let mut result ← checked (X11.Multi.start p backend name token mode (← now))
    let jobs ← IO.mkRef ([] : List ((WindowRoster.Owner × TaskId) × _root_.Task μ))
    let mut replies : List (X11.Multi.Input μ ρ) := []
    let mut staged : Option (X11.Multi.Input μ ρ) := none
    let mut buf := ByteArray.empty
    let mut stats : Stats := {}
    let mut stop := none
    let mut lost := false
    let mut preferDisplay := true
    try
      repeat
        let (st,out) := result
        buf ← flush socket out.display buf (Limits.default.displayReply - st.buffered)
        if out.uploaded > 0 then
          let t ← now
          if stats.frames == 0 then
            stats := {stats with first := t}
            stop := cfg.stopAfter.map (t + ·)
          stats := {stats with last := t,frames := stats.frames + out.uploaded}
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
        if let some code := out.exit then return {stats with code := if lost then 1 else code}
        let mut input := X11.Multi.Input.pump
        if !out.more then
          let t ← now
          let closing := st.closing
          if closing then stop := none
          if stop.any (· ≤ t) then
            stop := none
            input := .quit
          else if let some next := staged then
            staged := none
            if !closing || next matches .display _ then input := next
          else
            if !closing then
              for (key,task) in ← jobs.get do
                if ← IO.hasFinished task then
                  jobs.modify (·.eraseP (·.1 == key))
                  replies := replies ++ [.taskDone key.1 key.2 task.get]
                  break
            let checkTask := if (← jobs.get).isEmpty then none else some (t + 2000000)
            let wake := [stop,out.wakeAt,checkTask].reduceOption.min?
            let ms := wake.map fun d => min 0x7fffffff ((d - t + 999999) / 1000000)
            if buf.isEmpty then
              let r ← socket.poll false (if replies.isEmpty || closing then ms else some 0)
              if r.readable || r.hangup || r.error then
                if let some b ← socket.read out.readLimit then
                  lost := b.isEmpty
                  buf := b
            input := .clock (← now)
            if lost then input := .disconnected
            else if !buf.isEmpty && (closing || replies.isEmpty || preferDisplay) then
              preferDisplay := false
              staged := some (.display buf)
              buf := .empty
            else if !closing then
              preferDisplay := true
              staged := replies.head?
              replies := replies.drop 1
        result ← checked (X11.Multi.step st input)
    finally
      for (_,task) in ← jobs.get do IO.cancel task
end LeanGtk.Driver

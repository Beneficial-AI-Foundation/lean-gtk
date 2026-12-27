import LeanGtk.Driver.Run
import LeanGtk.View.Primitives

/-! # Late answers on a real server (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6)

Run only by `scripts/x11-late-effect.sh`, on a private Xvfb. A thread answers an effect 200 ms after
the handler said `.later`. Modes:

* `busy`: frames all the time, and clicks by the script. Both go on while the effect waits.
* `quiet`: nothing else happens. The thread of the loop must not run once while the effect waits.
* `portals ADDRESS`: as `quiet`, beside a bus that takes the connection and never answers.
* `close`: the program quits while the effect waits.

Whether the loop ran is read from Linux: how often its thread gave up the processor to wait.
-/

namespace Tests.Driver.LateLive
open LeanGtk LeanGtk.Driver

private inductive Msg where
  | ask | frame | input | got (n : Nat) | fin

private inductive Ask where
  | ask
  | got (value frames inputs : Nat)
  | done

private structure Model where
  asked : Bool := false
  frames : Nat := 0
  inputs : Nat := 0

private def program (mode : String) : Program Model Msg Ask Nat where
  init := ({},if mode == "busy" then [] else [.after 500000000 .ask])
  update msg m := match msg with
    | .ask => ({m with asked := true},.app .ask ::
        if mode == "close" then [.after 100000000 .fin] else [])
    -- The first click shows that the script is ready.
    | .input => if mode == "busy" && !m.asked then ({m with asked := true,frames := 0},[.app .ask])
      else ({m with inputs := m.inputs+1},[])
    | .frame => ({m with frames := m.frames+1},[])
    | .got n => (m,[.app (.got n m.frames m.inputs),.after 100000000 .fin])
    | .fin => (m,[.app .done,.quit])
  onEffect _ reply := some (.got reply)
  subscriptions _ := .activated (fun _ _ => .input) ::
    if mode == "busy" then [.frames fun _ => .frame] else []
  scene m := Window "Late" (Text (toString m.frames))

private def check (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (.userError s!"FAIL {what}")
  IO.println s!"  ok {what}"

/-- How often this thread has waited for something. -/
private def pauses (thread : System.FilePath) : IO Nat := do
  for line in (← IO.FS.readFile (thread / "status")).splitOn "\n" do
    if let some n := line.dropPrefix? "voluntary_ctxt_switches:" then
      return n.trimAscii.toString.toNat!
  throw (.userError "no count of context switches")

/-- What the answering thread saw. -/
private structure Seen where
  answered : Nat
  first : Result Unit
  second : Result Unit
  unknown : Result Unit
  /-- Waits of the loop's thread while nothing was answered, and after the answers. -/
  before : Nat
  after : Nat

private def answer (late : Late Nat) (id : EffectId) (thread : System.FilePath) (long : Bool) :
    IO Seen := do
  IO.sleep 20
  let a ← pauses thread
  IO.sleep 170
  let b ← pauses thread
  IO.sleep 10
  let answered ← Posix.now
  let first ← late.answer id (some 42)
  let second ← late.answer id (some 43)
  let unknown ← late.answer 1000000 (some 44)
  -- In `close` the thread of the loop may be gone.
  let mut after := 0
  if long then
    IO.sleep 50
    after := (← pauses thread) - b
  return ⟨answered,first,second,unknown,b - a,after⟩

/-- Connect to `$DISPLAY`, which must be the private display that the script made. -/
def run (mode : String) (bus : Option String) : IO Unit := do
  let some name ← IO.getEnv "DISPLAY" | throw (.userError "DISPLAY")
  if (← IO.getEnv "LGTK_XVFB") != some s!"{name}:{(← IO.getEnv "XAUTHORITY").getD ""}" then
    throw (.userError "not a private display, use scripts/x11-late-effect.sh")
  let late : Late Nat ← Late.new
  let worker ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Seen)))
  let told ← IO.mkRef (#[] : Array (Nat × Nat × Nat × Nat))
  let ended ← IO.mkRef false
  let effects : LateEffects Ask Nat := ⟨late,fun id e => do
    match e with
    | .ask =>
      let thread ← IO.FS.realPath "/proc/thread-self"
      worker.set (some (← IO.asTask (answer late id thread (mode != "close")) .dedicated))
      return .later
    | .got value frames inputs =>
      let t ← Posix.now
      told.modify (·.push (value,frames,inputs,t))
      return .now none
    | .done => ended.set true; return .now none⟩
  let cfg : Config := {size := ⟨160,80⟩,stopAfter := some 8000000000}
  let stats ← match bus with
    | none => Driver.run (program mode) cfg (late := some effects)
    | some text =>
      let address ← checked (DBus.Address.parse .default text)
      Driver.runWithPortals (program mode) address (fun _ => none) cfg (late := some effects)
  let some task ← worker.get | throw (.userError "the effect was never asked for")
  let seen ← IO.ofExcept (← IO.wait task)
  let told ← told.get
  check "the program reached its end" (stats.code == 0 && (← ended.get) && stats.frames > 0)
  if mode == "close" then
    check "answers after the end are refused by the queue"
      (told.isEmpty && !seen.first.isOk && !seen.second.isOk && stats.refused == 0)
  else
    let #[(value,frames,inputs,t)] := told | throw (.userError s!"FAIL {told.size} messages")
    IO.println s!"  {(t - seen.answered) / 1000} us from the answer to the program, {
      frames} frames and {inputs} inputs meanwhile, {seen.before} pauses of the loop in 170 ms"
    check "the first answer arrived, once" (value == 42 && seen.first.isOk)
    check "the second answer and the unknown id were refused and counted" (seen.second.isOk &&
      seen.unknown.isOk && stats.refused == 2 && stats.refusal matches some (.notFound _))
    if mode == "busy" then
      check "frames and input went on" (frames ≥ 3 && inputs ≥ 1)
      -- A loop that looks every 2 ms, as it does for tasks, would pause about 85 times.
      -- `Tests/X11/LateLoop.lean` compares the waits exactly.
      check "only they woke the loop" (seen.before ≤ 3 * frames + 6 * inputs + 10)
    else
      check "the loop slept until the answer" (seen.before == 0 && seen.after > 0)
  check "nothing is taken after the end" !(← late.answer 0 none).isOk
  let again ← try
      discard (Driver.run (program mode) cfg (late := some effects)); pure false
    catch _ => pure true
  check "a second run is refused" again

end Tests.Driver.LateLive

/-- `busy`, `quiet`, `close` or `portals ADDRESS`. -/
def main (args : List String) : IO Unit :=
  Tests.Driver.LateLive.run (args.headD "quiet") args[1]?

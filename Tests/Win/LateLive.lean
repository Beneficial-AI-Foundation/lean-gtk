import LeanGtk.Driver.Run
import LeanGtk.View.Primitives

/-! # Late answers in a real Win32 window (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6)

Run only by `scripts/test-win.sh`, as `tests --win-late MODE`. A thread answers an effect
200 ms after the handler said `.later`. Modes:

* `busy`: frames all the time, and clicks that the script posts to the window. Both go on while the
  effect waits.
* `quiet`: nothing else happens. No wait of the loop may end without a record while the effect waits.
* `plain`: as `quiet`, through `Driver.run`, without a count.
* `close`: through `Driver.run`, and the program quits while the effect waits.

The first two run the loop of `Driver.Win.run` on `Driver.Win.operations`, with a counter in `next`.
-/

namespace Tests.Win.LateLive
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
  init := ({}, if mode == "busy" then [] else [.after 500000000 .ask])
  update msg m := match msg with
    | .ask => ({ m with asked := true }, .app .ask ::
        if mode == "close" then [.after 100000000 .fin] else [])
    -- The first click shows that the script is ready.
    | .input => if mode == "busy" && !m.asked then ({ m with asked := true, frames := 0 }, [.app .ask])
      else ({ m with inputs := m.inputs + 1 }, [])
    | .frame => ({ m with frames := m.frames + 1 }, [])
    | .got n => (m, [.app (.got n m.frames m.inputs), .after 100000000 .fin])
    | .fin => (m, [.app .done, .quit])
  onEffect _ reply := some (.got reply)
  subscriptions _ := .activated (fun _ _ => .input) ::
    if mode == "busy" then [.frames fun _ => .frame] else []
  scene m := Window "Late" (Text (toString m.frames))

private def check (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (.userError s!"FAIL {what}")
  IO.println s!"  ok {what}"

/-- Waits that have ended: with a record, and without one. A look without waiting does not count. -/
private structure Count where
  records : Nat := 0
  empty : Nat := 0

/-- What the answering thread saw. -/
private structure Seen where
  answered : Nat
  first : Result Unit
  second : Result Unit
  unknown : Result Unit
  /-- Waits that ended in 170 ms without an answer, and in the time after the answers. -/
  before : Count
  after : Count

private def answer (late : Late Nat) (id : EffectId) (count : IO.Ref Count) : IO Seen := do
  let since := fun (a b : Count) => (⟨b.records - a.records, b.empty - a.empty⟩ : Count)
  IO.sleep 20
  let a ← count.get
  IO.sleep 170
  let b ← count.get
  IO.sleep 10
  let answered ← Posix.now
  let first ← late.answer id (some 42)
  let second ← late.answer id (some 43)
  let unknown ← late.answer 1000000 (some 44)
  IO.sleep 50
  return ⟨answered, first, second, unknown, since a b, since b (← count.get)⟩

/-- What the checks need of `Win.Loop.Stats` and of `Driver.Stats`. -/
private structure Ended where
  code : UInt32
  frames : Nat
  refused : Nat
  refusal : Option Error

/-- One mode. Needs Windows and a desktop. -/
def run (mode : String) : IO Unit := do
  unless ["busy", "quiet", "plain", "close"].contains mode do throw (.userError "unknown mode")
  let counted := mode == "busy" || mode == "quiet"
  let late : Late Nat ← Late.new
  let count ← IO.mkRef ({} : Count)
  let worker ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Seen)))
  let told ← IO.mkRef (#[] : Array (Nat × Nat × Nat × Nat))
  let ended ← IO.mkRef false
  let effects : LateEffects Ask Nat := ⟨late, fun id e => do
    match e with
    | .ask =>
      worker.set (some (← IO.asTask (answer late id count) .dedicated))
      return .later
    | .got value frames inputs =>
      let t ← Posix.now
      told.modify (·.push (value, frames, inputs, t))
      return .now none
    | .done => ended.set true; return .now none⟩
  let missing := fun (_ : Ask) => (throw (.userError "the ordinary handler was called") : IO (Option Nat))
  let cfg : Config := { size := ⟨160, 80⟩, stopAfter := some 8000000000 }
  let again := Driver.run (program mode) cfg missing (late := some effects)
  let stats : Ended ← if counted then do
      let ops := Driver.Win.operations missing (late := some effects)
      let ops := { ops with next := fun ns => do
        let record ← ops.next ns
        if ns != 0 then count.modify fun c =>
          if record.isSome then { c with records := c.records + 1 } else { c with empty := c.empty + 1 }
        return record }
      let window : LeanGtk.Win.Loop.Config Msg .default :=
        { backend := { fonts := ← startupFonts none }, size := cfg.size, stopAfter := cfg.stopAfter }
      let s ← Late.within Driver.Win.wake (some effects) do
        drive (← checked (LeanGtk.Win.Loop.start (program mode) window))
          (fun s => LeanGtk.Win.Loop.perform ops s >>= checked) (LeanGtk.Win.Loop.cleanup ops)
      pure ⟨s.code, s.frames, s.refused, s.refusal⟩
    else do
      let s ← again
      pure ⟨s.code, s.frames, s.refused, s.refusal⟩
  let some task ← worker.get | throw (.userError "the effect was never asked for")
  let seen ← IO.ofExcept (← IO.wait task)
  let told ← told.get
  check "the program reached its end" (stats.code == 0 && (← ended.get) && stats.frames > 0)
  if mode == "close" then
    check "answers after the end are refused by the queue"
      (told.isEmpty && !seen.first.isOk && !seen.second.isOk && stats.refused == 0)
  else
    let #[(value, frames, inputs, t)] := told | throw (.userError s!"FAIL {told.size} messages")
    IO.println s!"  {(t - seen.answered) / 1000} us from the answer to the program, {
      frames} frames and {inputs} inputs meanwhile"
    check "the first answer arrived, once" (value == 42 && seen.first.isOk)
    check "the second answer and the unknown id were refused and counted" (seen.second.isOk &&
      seen.unknown.isOk && stats.refused == 2 && stats.refusal matches some (.notFound _))
    if counted then
      IO.println s!"  waits that ended in 170 ms: {seen.before.records} with a record, {
        seen.before.empty} without; after the answers {seen.after.empty} without"
    if mode == "busy" then
      check "frames and input went on" (frames ≥ 3 && inputs ≥ 1)
      -- A loop that looks every 2 ms, as it does for tasks, would end about 85 waits.
      check "only the frames ended waits" (seen.before.empty ≤ 3 * frames + 10)
    if mode == "quiet" then
      check "the loop slept until the answer" (seen.before.empty == 0 && seen.after.empty > 0)
  check "nothing is taken after the end" !(← late.answer 0 none).isOk
  let refused ← try discard again; pure false catch _ => pure true
  check "a second run is refused" refused

end Tests.Win.LateLive

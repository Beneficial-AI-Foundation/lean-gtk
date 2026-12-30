import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Late answers in a real AppKit window (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6)

Run by `scripts/macos-smoke.sh`. A thread answers an effect 200 ms after the handler said `.later`:

* `busy`: frames all the time, and clicks. Both go on while the effect waits.
* `quiet`: nothing else happens. No wait of the loop may end without a record while the effect waits.
* `plain`: as `quiet`, through `Driver.Mac.run`, without a count.
* `close`: through `Driver.Mac.run`, and the program quits while the effect waits.

The first two run the loop of `Driver.Mac.run` on `Driver.Mac.operations`, with a counter in `next`. AppKit may
tell something of its own at any time, for example that the window lost the focus. Such a wait ends with a
record, so it is counted apart and its tag is printed.

A test may not send input of the system without a permission that a CI machine need not have. So the clicks
are records that the counter puts in place of a wait. They go through the whole loop, but not through AppKit.
-/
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
  init := ({},[.after 500000000 .ask])
  update msg m := match msg with
    | .ask => ({m with asked := true},.app .ask ::
        if mode == "close" then [.after 100000000 .fin] else [])
    | .input => ({m with inputs := m.inputs+1},[])
    | .frame => ({m with frames := m.frames + if m.asked then 1 else 0},[])
    | .got n => (m,[.app (.got n m.frames m.inputs),.after 100000000 .fin])
    | .fin => (m,[.app .done,.quit])
  onEffect _ reply := some (.got reply)
  subscriptions _ := .activated (fun _ _ => .input) ::
    if mode == "busy" then [.frames fun _ => .frame] else []
  scene m := Window "LeanGtk late" (Text (toString m.frames))

private def check (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (.userError s!"FAIL {what}")
  IO.println s!"  ok {what}"

/-- A press or a release of the main button at the point (8,8), without a time. -/
private def button (tag : UInt8) : ByteArray :=
  ⟨((Array.replicate 128 (0 : UInt8)).set! 0 tag).set! 17 2 |>.set! 21 2 |>.set! 40 2⟩

/-- Waits that have ended: the tags of those with a record, and the number of those without one. A look
without waiting does not count, and neither does a click of this test. -/
private structure Count where
  records : List UInt8 := []
  empty : Nat := 0

private def Count.since (b a : Count) : Count := ⟨b.records.drop a.records.length,b.empty-a.empty⟩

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
  IO.sleep 20
  let a ← count.get
  IO.sleep 170
  let b ← count.get
  IO.sleep 10
  let answered ← IO.monoNanosNow
  let first ← late.answer id (some 42)
  let second ← late.answer id (some 43)
  let unknown ← late.answer 1000000 (some 44)
  IO.sleep 50
  return ⟨answered,first,second,unknown,b.since a,(← count.get).since b⟩

private def run (fonts : LayoutFonts .default) (mode : String) : IO Unit := do
  IO.println s!"macos-smoke: a late answer, {mode}"
  let counted := mode == "busy" || mode == "quiet"
  let late : Late Nat ← Late.new
  let count ← IO.mkRef ({} : Count)
  let clicks ← IO.mkRef ([] : List (Nat × ByteArray))
  let worker ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Seen)))
  let told ← IO.mkRef (#[] : Array (Nat × Nat × Nat × Nat))
  let ended ← IO.mkRef false
  let effects : LateEffects Ask Nat := ⟨late,fun id e => do
    match e with
    | .ask =>
      if mode == "busy" then
        let t ← IO.monoNanosNow
        clicks.set ([40,80,120].flatMap fun ms => [(t+ms*1000000,button 11),(t+ms*1000000,button 12)])
      worker.set (some (← IO.asTask (answer late id count) .dedicated))
      return .later
    | .got value frames inputs =>
      let t ← IO.monoNanosNow
      told.modify (·.push (value,frames,inputs,t))
      return .now none
    | .done => ended.set true; return .now none⟩
  let missing := fun (_ : Ask) => (throw (.userError "the ordinary handler was called") : IO (Option Nat))
  let cfg : Mac.Loop.Config Msg .default :=
    {backend := {fonts},size := ⟨160,80⟩,stopAfter := some 8000000000}
  let again := Driver.Mac.run (program mode) cfg missing (late := some effects)
  let stats ← if counted then do
      let ops := Driver.Mac.operations missing (late := some effects)
      let ops := {ops with next := fun ms => do
        if let (t,click) :: rest := ← clicks.get then
          if t ≤ (← IO.monoNanosNow) then
            clicks.set rest
            return some click
        let record ← ops.next ms
        if ms != 0 then count.modify fun c => match record with
          | some b => {c with records := c.records ++ [b[0]?.getD 0]}
          | none => {c with empty := c.empty+1}
        return record}
      Late.within Driver.Mac.wake (some effects) do
        drive (← checked (Mac.Loop.start (program mode) cfg))
          (fun s => Mac.Loop.perform ops s >>= checked) (Mac.Loop.cleanup ops)
    else again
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
      frames} frames and {inputs} inputs meanwhile"
    check "the first answer arrived, once" (value == 42 && seen.first.isOk)
    check "the second answer and the unknown id were refused and counted" (seen.second.isOk &&
      seen.unknown.isOk && stats.refused == 2 && stats.refusal matches some (.notFound _))
    if counted then
      IO.println s!"  waits that ended in 170 ms: {seen.before.empty} without a record, {
        seen.before.records.length} with one of AppKit, tags {seen.before.records}; after the answers {
        seen.after.empty} without"
    if mode == "busy" then
      -- Each press and each release is an action of the user.
      check "frames and input went on" (frames ≥ 3 && inputs == 6)
      -- A loop that looks every 2 ms, as it does for tasks, would end about 85 waits.
      check "only the frames ended waits" (seen.before.empty ≤ 3*frames+10)
    if mode == "quiet" then
      check "the loop slept until the answer" (seen.before.empty == 0 && seen.after.empty > 0)
  check "nothing is taken after the end" !(← late.answer 0 none).isOk
  let refused ← try discard again; pure false catch _ => pure true
  check "a second run is refused" refused

/-- All modes, each in a window of its own. -/
def main : IO UInt32 := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  for mode in ["quiet","busy","plain","close"] do run (.single face) mode
  return 0

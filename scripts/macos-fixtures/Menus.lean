import LeanGtk.Driver.Mac
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # Choices in the menu bar while the program draws (Plan.md §4.1 S-7, §4.11 C-1; docs/menu-choice-plan.md §5.5)

Run by `scripts/test-macos-driver.sh`. The effect handler chooses rows of the menu bar and then answers. The answer
is a message and so a frame, and the record of the choice waits in the queue of the shim behind that frame. On macOS
the choice goes through the installed menu of AppKit (`MenuChoice.m`), on every system also through a stand-in
(`MenuChoiceFake.c`), which checks this program and the Lean side, and nothing of AppKit.

**What the order rests on.** After a record of the window the loop gives an answer that waits before it reads the next
record; after an answer it reads a record first (`State.preferReply`). So a round starts with the message of a
choice. A round that ends with its answer is followed by one with two choices of "Go" that is not counted, and so
is the start. The program does not trust this: each choice notes whether a frame came before it, and the check "the
race was there" fails if that is rare.

**A hang** ends in one of three ways: a round without an end closes its window after five seconds and its checks
fail; a choice that does not return ends the program after 30 seconds; and the script has a limit of its own.
-/
open LeanGtk LeanGtk.Driver

@[extern "lgtk_menu_lean_real"] private opaque realMenu : IO Bool
/-- Choose the row with this title. The answer is 0 or an error number (`MenuChoice.h`). -/
@[extern "lgtk_menu_lean_choose"] private opaque chooseRow (title : @& String) : IO UInt32
/-- What the system says about the menu bar. -/
@[extern "lgtk_menu_lean_state"] private opaque barState : IO String

/-- What the frame between a choice and its reading does to the rows. -/
private inductive Kind where
  | same | flag | disable | rename | two | five
  deriving DecidableEq

private inductive Row where
  | go | other | victim
  deriving DecidableEq, Repr

/-- A choice that reached the program. Frames are counted by the pictures that the program made. -/
private structure Arrival where
  round : Nat
  row : Row
  /-- The picture that was shown at the choice. -/
  chosen : Nat
  /-- The picture that was shown when the message came. -/
  read : Nat
  /-- The picture for which the menu of the message was built. -/
  menu : Nat
  deriving Repr

private def Arrival.late (a : Arrival) : Bool := a.read > a.chosen

private structure Model where
  /-- Pictures so far. Every one shows its number. -/
  drawn : Nat := 0
  /-- Changes of the flag in `Kind.five`. -/
  changes : Nat := 0
  /-- Rounds that ended and count. -/
  ended : Nat := 0
  /-- This round only brings the loop into step. -/
  warm : Bool := true
  answered : Bool := false
  /-- Choices of this round whose message must still come. -/
  left : Nat := 2
  chosen : Nat := 0
  arrivals : Array Arrival := #[]
  /-- Seconds without an event. -/
  quiet : Nat := 0
  stuck : Bool := false
  over : Bool := false

private inductive Msg where
  | chose (row : Row) (menu : Nat)
  | answered
  | enough
  | second
  | stored

private inductive Ask where
  | round (ended : Nat) (warm : Bool)
  | report (m : Model)

/-- The rows to choose in a round, in order. -/
private def Kind.titles (k : Kind) (ended : Nat) (warm : Bool) : List String :=
  if warm then ["Go","Go"] else match k with
    | .same | .flag => ["Go"]
    | .disable | .rename => ["Victim","Go"]
    | .two => ["Other","Go"]
    -- Each "Go" changes the rows once, and the victim is read after the fifth. The next round shows that it was read.
    | .five => if ended == 0 then ["Go","Go","Go","Go","Go","Victim"] else ["Go"]

private def commands (k : Kind) (m : Model) : List (MenuCommands.Command Model Msg) :=
  let flag := match k with
    | .flag => m.drawn % 2 == 0
    | .five => m.changes % 2 == 0
    | _ => true
  let row := fun (key title : String) (r : Row) (on : Bool) =>
    ({group := "Rows",key,title,message := .chose r m.drawn,enabled := fun _ => on} : MenuCommands.Command Model Msg)
  [row "flag" "Flag" .other flag,row "other" "Other" .other true,
    row "victim" (if k == .rename && m.answered then "Renamed" else "Victim") .victim !(k == .disable && m.answered),
    row "go" "Go" .go true]

/-- Start the next round if this one is over. -/
private def next (k : Kind) (m : Model) (byAnswer : Bool) : Model × List (Cmd Msg Ask) :=
  if m.over || !m.answered || m.left > 0 then (m,[]) else
    let ended := if m.warm then m.ended else m.ended+1
    let left := (k.titles ended byAnswer).countP (· != "Victim")
    ({m with ended,left,warm := byAnswer,answered := false,chosen := m.drawn},[.app (.round ended byAnswer)])

private def program (k : Kind) : Program Model Msg Ask Msg where
  init := ({},[.app (.round 0 true)])
  subscriptions _ := [.every 1000000000 .second]
  onEffect _ msg := some msg
  scene m := Window "LeanGtk menus" (Text s!"picture {m.drawn}")
  update msg m := match msg with
    | .answered => next k {m with answered := true,drawn := m.drawn+1,quiet := 0} true
    | .chose row menu =>
      let a : Arrival := ⟨m.ended+1,row,m.chosen,m.drawn,menu⟩
      next k {m with
        arrivals := if m.warm then m.arrivals else m.arrivals.push a
        left := if row == .victim then m.left else m.left-1
        changes := if row == .go then m.changes+1 else m.changes
        drawn := m.drawn+1,quiet := 0} false
    | .second =>
      if m.over then (m,[]) else
      if m.quiet < 5 then ({m with quiet := m.quiet+1},[]) else
        let m := {m with stuck := true,over := true}
        (m,[.app (.report m)])
    | .enough => ({m with over := true},[.app (.report m)])
    | .stored => (m,[.quit])

/-- What a window left behind. -/
private structure Outcome where
  model : Model := {}
  stats : Mac.Loop.Stats := {}
  /-- Why it ended too early, if it did. -/
  fault : Option String := none
  /-- Milliseconds of all rounds that count. -/
  time : Nat := 0

private def line (text : String) : IO Unit := do
  IO.println text
  (← IO.getStdout).flush

/-- When the last choice was made or a window was opened, and for what. -/
private abbrev Beat := IO.Ref (Nat × String)

private def beat (b : Beat) (what : String) : IO Unit := do b.set (← IO.monoMsNow,what)

/-- End the program if a choice does not return. -/
private def watch (b : Beat) (over : IO.Ref Bool) : IO Unit := do
  while !(← over.get) do
    let (since,what) ← b.get
    if (← IO.monoMsNow) > since + 30000 then
      line s!"  FAIL the program hangs: expected an end within 30 s, came nothing since {what}"
      IO.Process.forceExit 1
    IO.sleep 100

/-- One window. The stand-in gets 200 rounds. On a real menu AppKit sleeps between choices, so there it is as many
as fit in 20 seconds, and at least 30. -/
private def run (fonts : LayoutFonts .default) (real : Bool) (b : Beat) (name : String) (k : Kind) : IO Outcome := do
  let out ← IO.mkRef ({} : Outcome)
  let start ← IO.mkRef (none : Option Nat)
  let handler := fun (ask : Ask) => do
    match ask with
    | .round ended warm =>
      let now ← IO.monoMsNow
      beat b s!"round {ended+1} of \"{name}\""
      if !warm && (← start.get).isNone then start.set (some now)
      let time := now - (← start.get).getD now
      out.modify ({· with time})
      let enough := if k == .five then ended ≥ 2 else if real then ended ≥ 30 && time ≥ 20000 else ended ≥ 200
      if enough then return some Msg.enough
      for title in k.titles ended warm do
        let code ← chooseRow title
        unless code == 0 do
          throw (.userError s!"the choice of \"{title}\" in round {ended+1} ended with error {code}; {← barState}")
      return some Msg.answered
    | .report model =>
      let fault ← if model.stuck then
          some <$> do return s!"no event for 5 s in round {model.ended+1}; {← barState}"
        else pure none
      out.modify ({· with model,fault})
      return some Msg.stored
  beat b s!"the window of \"{name}\""
  try
    let stats ← Driver.Mac.run (program k)
      {backend := {fonts},size := ⟨240,64⟩,layerSurfaces := false} handler
      (services := {menu := some fun m => MenuCommands.build m (commands k m)})
    out.modify ({· with stats})
  catch e => out.modify ({· with fault := some e.toString})
  let o ← out.get
  let each := if o.model.ended == 0 then "" else s!", {o.time * 1000 / o.model.ended} us each"
  line s!"  \"{name}\": {o.model.ended} rounds in {o.time} ms{each}"
  return o

/-- Print the line of a check and count it if it failed. -/
private def check (failed : IO.Ref Nat) (o : Outcome) (what : String) (ok : Bool) (expected came : String) :
    IO Unit := do
  if ok && o.fault.isNone then line s!"  ok {what}: {came}" else
    failed.modify (·+1)
    line s!"  FAIL {what}\n    expected: {expected}\n    came: {came}\n    the run: {
      o.fault.getD "came to its end"}\n    {repr o.stats}\n    last choices: {
      repr (o.model.arrivals.toList.drop (o.model.arrivals.size - 4))}"

private def Outcome.count (o : Outcome) (p : Arrival → Bool) : Nat := o.model.arrivals.countP p

/-- Rounds that ended, and one that did not. -/
private def Outcome.rounds (o : Outcome) : Nat :=
  o.model.ended + if o.model.stuck then 1 else 0

/-- Whether enough rounds had a frame between the choice and its message. -/
private def Outcome.raced (o : Outcome) : Bool :=
  o.rounds > 0 && 2 * o.count (fun a => a.row == .go && a.late) ≥ o.rounds

private def Outcome.refusals (o : Outcome) (n : Nat) : Bool :=
  o.stats.refused == n && o.stats.refusal == if n == 0 then none else some (.notFound "row of a menu choice")

def main : IO UInt32 := do
  let real ← realMenu
  line s!"macos menu: {if real then "the menu bar of AppKit, as many rounds as fit in 20 s and at least 30"
    else "a stand-in for AppKit, 200 rounds"}"
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let failed ← IO.mkRef 0
  let over ← IO.mkRef false
  let b : Beat ← IO.mkRef (← IO.monoMsNow,"the start")
  let guard ← IO.asTask (prio := .dedicated) (watch b over)
  let run := run (.single face) real b
  let check := check failed
  let least := if real then 30 else 200

  let o ← run "the same rows" .same
  let n := o.rounds
  let all := o.count fun _ => true
  check o "rounds with the same rows" (n ≥ least && all == n && o.refusals 0)
    s!"at least {least} rounds, a message for each choice, 0 refused"
    s!"{all} of {n} choices arrived, {o.stats.refused} refused"
  let late := o.count (·.late)
  check o "the race was there" o.raced "a frame between the choice and its message in at least half of the rounds"
    s!"in {late} of {n} rounds a frame came between the choice and its message"
  let now := o.count fun a => a.late && a.menu == a.read
  check o "the message of now" (late > 0 && now == late)
    "every choice that waited for a frame has the frame count of the newer menu"
    s!"{now} of {late} choices that waited have the frame count of the newer menu"

  let o ← run "another row changes its flag with every frame" .flag
  let n := o.rounds
  let all := o.count fun _ => true
  check o "another row changes its flag with every frame" (n ≥ least && all == n && o.refusals 0 && o.raced)
    s!"at least {least} rounds, half of them with a frame in between, a message for each choice, 0 refused"
    s!"{all} of {n} choices arrived, {o.count (·.late)} after a frame, {o.stats.refused} refused"

  for (name,kind) in [("the frame in between disables the chosen row",Kind.disable),
      ("the frame in between renames the chosen row",.rename)] do
    let o ← run name kind
    let n := o.rounds
    let go := o.count (·.row == .go)
    -- A choice that was read before the frame rightly arrives, and then nothing is to be refused.
    let early := o.count fun a => a.row == .victim && !a.late
    let wrong := o.count fun a => a.row == .victim && a.late
    check o name (n ≥ least && go == n && wrong == 0 && 2 * early ≤ n && o.refusals (n - early))
      s!"at least {least} rounds, no message after the frame, and one refusal for each of the {n - early} rounds with a frame in between"
      s!"{wrong} messages after the frame, {early} before it, {o.stats.refused} refused in {n} rounds, {
        go} of {n} choices of the row beside it arrived"

  let o ← run "two choices in one round" .two
  let n := o.rounds
  let order := (List.range n).flatMap fun i => [(i+1,Row.other),(i+1,Row.go)]
  let came := o.model.arrivals.toList.map fun a => (a.round,a.row)
  check o "two choices in one round" (n ≥ least && came == order && o.refusals 0 && o.raced)
    s!"at least {least} rounds, half of them with a frame in between, both messages in order, 0 refused"
    s!"{came.length} of {2*n} choices arrived, {if came == order then "in order" else "not in order"}, {
      o.count (·.late)} after a frame, {o.stats.refused} refused"

  let o ← run "five changes of the rows before the reading" .five
  let go := o.count fun a => a.row == .go && a.round == 1
  let victim := o.count (·.row == .victim)
  check o "five changes of the rows before the reading"
    (o.model.ended == 2 && go == 5 && victim == 0 && o.refusals 1)
    "5 choices that change the rows arrive, the last one after 4 changes; the one behind them gives no message; 1 refused"
    s!"{go} choices changed the rows, {victim} messages of the one behind them, {o.stats.refused} refused"

  over.set true
  IO.ofExcept (← IO.wait guard)
  let bad ← failed.get
  if bad > 0 then
    line s!"macos menu: {bad} of 8 checks FAILED"
    return 1
  return 0

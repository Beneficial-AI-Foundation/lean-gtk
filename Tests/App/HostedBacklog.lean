import LeanGtk.App.Embed
import LeanGtk.Backend.Headless
import Tests.Kit.Backlog

/-! # What a program can pile up in a host that a caller drives (Plan.md §4.1 S-7, review/PLAN.md §7b)

The shared script against `Embed.Session`, `Headless` and `Headless.Multi`. They are pure, so a refused call leaves
the caller with the value from before, and the tests go on from there. -/

namespace Tests.App.HostedBacklog
open LeanGtk Tests.Kit.Backlog

variable {lim : Limits}

private abbrev Config (lim : Limits) := Runtime.Config Msg lim

private def press (down : Bool) : RawEvent := .key {physical := 1,logical := .character 'a',down}

/-- A host with the latest value of one of the three, and the jobs that it was asked to run. -/
private structure Desk (S : Type) where
  inner : S
  time : Nat := 0
  jobs : List (TaskId × Nat) := []
  exit : Option UInt32 := none

private def job (id : TaskId) (work : LeanGtk.Task Msg) : Option (TaskId × Nat) :=
  match work.run () with
  | .done n => some (id,n)
  | _ => none

private def Desk.find {S : Type} (d : Desk S) (n : Nat) : Except String (TaskId × Desk S) :=
  match d.jobs.find? (·.2 == n) with
  | some (id,_) => .ok (id,d)
  | none => .error s!"job {n}"

/-! ## An embedded session -/

private abbrev Embedded (lim : Limits) := Desk (Embed.Session Model Msg Nat Nat lim)

private def Desk.take (d : Embedded lim) (s : Embed.Session Model Msg Nat Nat lim) (b : Embed.Batch Msg Nat) :
    Embedded lim :=
  {d with
    inner := s,exit := d.exit <|> b.exit
    jobs := d.jobs ++ b.ops.filterMap fun
      | .task id work => job id work
      | _ => none}

private def Desk.step (d : Embedded lim) (i : Embed.Input Msg Nat) : Except String (Embedded lim) := do
  let (s,b) ← (d.inner.step i).mapError (·.toMessage)
  return d.take s b

/-- All continuations. -/
private def Desk.drain (d : Embedded lim) : Except String (Embedded lim) := do
  let mut d := d
  for _ in [:1000] do
    if !d.inner.more then return d
    d ← d.step .resume
  throw "no end"

private def Desk.submit (d : Embedded lim) (input : Embed.Input Msg Nat) : Except String (Embedded lim) := do
  (← d.step input).drain

private def embedded (cfg : Config lim) : Rig (Embedded lim) where
  start script := do
    let (s,b) ← (Embed.startChecked (program script) cfg {}).mapError (·.toMessage)
    (({inner := s} : Embedded lim).take s b).drain
  press d := do (← d.submit (.native (press true))).submit (.native (press false))
  finish n d := do
    let (id,d) ← d.find n
    d.submit (.taskDone id (.done n))
  pass ns d := {d with time := d.time+ns}.submit (.clock (d.time+ns))
  lose d := d.submit (.native (.window .closed))
  view d :=
    {waiting := d.inner.deferred.length,live := d.inner.state.host.route.activation.size
     jobs := d.jobs.map (·.2),done := d.inner.state.model.done,exit := d.exit}

private def refused {α : Type} (r : Result α) (value bound : Nat) : Bool :=
  match r with
  | .error (.limitExceeded .commands v b) => v == value && b == bound
  | _ => false

/-- The start commands, and a session after a refusal. Mutations: no check in `startChecked` or in `Session.step`,
and a `step` that hands out the refused session. -/
private def starts (cfg : Config lim) : Except String Unit := do
  let p := program {lines := [[.jobs 300 1],[.jobs 400 1]]}
  let commands := fun (n : Nat) => (Order.jobs 100 (12+n)).commands Msg.done (fun _ => Msg.text)
  -- Twelve jobs run and the others wait. The turn has all of them.
  for n in [9,10] do
    unless (Embed.startChecked p cfg {} (List.replicate n (.announce ""))).isOk do throw s!"{n} at the start"
  unless refused (Embed.startChecked p cfg {} (List.replicate 11 (.announce ""))) 11 10 do throw "11 at the start"
  -- The plain start takes everything, and then no step is kept before the end.
  let (s,b) := Embed.start p cfg {} (commands 11)
  unless b.ops.length == 12 && s.deferred.length == 11 do throw "the plain start"
  unless refused (s.step (.clock 1)) 11 10 do throw "a step after it"
  let (near,_) := Embed.start p cfg {} (commands 10)
  unless (near.step (.clock 1)).isOk do throw "a step after a start at the limit"
  -- The host still has the session from before a refusal, with the gesture not counted.
  unless refused (near.step (.native (press true))) 11 10 do throw "a gesture at the limit"
  let (after,b) ← (near.step (.taskDone 0 (.done 100))).mapError (·.toMessage)
  unless after.deferred.length == 9 && b.ops.length == 1 && after.state.model.gestures == 0 do
    throw "the end of a job after a refusal"
  let (full,_) ← (after.step (.native (press true))).mapError (·.toMessage)
  unless full.deferred.length == 10 && full.state.model.gestures == 1 do throw "the gesture after that"

/-! ## Without a display -/

private def Desk.after {S : Type} (d : Desk S) (inner : S)
    (outputs : List (List (Commands.Receipt Msg Nat) × Option UInt32)) : Desk S :=
  {d with
    inner,exit := outputs.foldl (fun old x => old <|> x.2) d.exit
    jobs := d.jobs ++ outputs.flatMap fun x => x.1.filterMap fun r => match r.request with
      | .task id work => job id work
      | _ => none}

private abbrev One (lim : Limits) := Script × Headless.Machine Model Msg Nat lim

private def Desk.one (d : Desk (One lim)) (r : Result (Headless.Machine Model Msg Nat lim)) :
    Except String (Desk (One lim)) := do
  let m ← r.mapError (·.toMessage)
  return d.after (d.inner.1,m) (m.steps.toList.map fun s => (s.output.records,s.output.exit))

private def Desk.send (d : Desk (One lim)) (i : HostInput Msg Nat) : Except String (Desk (One lim)) :=
  d.one (Headless.send (program d.inner.1) d.inner.2 i)

private def single (cfg : Config lim) : Rig (Desk (One lim)) where
  start script := do
    let m ← (Headless.start (program script) cfg).mapError (·.toMessage)
    ({inner := (script,m)} : Desk (One lim)).one (.ok m)
  press d := do (← d.send (.native (press true))).send (.native (press false))
  finish n d := do
    let (id,d) ← d.find n
    d.send (.taskDone id (.done n))
  pass ns d := {d with time := d.time+ns}.send (.clock (d.time+ns))
  lose d := d.send (.native (.window .closed))
  view d :=
    {waiting := d.inner.2.pending.length,live := d.inner.2.state.host.route.activation.size
     jobs := d.jobs.map (·.2),done := d.inner.2.state.model.done,exit := d.exit}

private abbrev Many (lim : Limits) := Script × Headless.Multi.Round Model Msg Nat Nat lim

private def Desk.many (d : Desk (Many lim)) (r : Result (Headless.Multi.Round Model Msg Nat Nat lim)) :
    Except String (Desk (Many lim)) := do
  let r ← r.mapError (·.toMessage)
  return d.after (d.inner.1,r) (r.steps.toList.map fun s => (s.output.records.toList.map (·.2),s.output.exit))

/-- An input for the only window. After the end there is none. -/
private def Desk.sendTo (d : Desk (Many lim)) (i : WindowRoster.Owner → Windows.Input Msg Nat) :
    Except String (Desk (Many lim)) := do
  if d.exit.isSome then return d
  let some o := d.inner.2.machine.state.roster.owner? .main | throw "no window"
  d.many (Headless.Multi.send (program d.inner.1) d.inner.2 (i o))

private def several (cfg : Config lim) : Rig (Desk (Many lim)) where
  start script := do
    let r ← (Headless.Multi.start (program script) cfg).mapError (·.toMessage)
    ({inner := (script,r)} : Desk (Many lim)).many (.ok r)
  press d := do (← d.sendTo (.native · (press true))).sendTo (.native · (press false))
  finish n d := do
    let (id,d) ← d.find n
    d.sendTo (.taskDone · id (.done n))
  pass ns d := {d with time := d.time+ns}.sendTo fun _ => .clock (d.time+ns)
  lose d := d.sendTo (.native · (.window .disconnected))
  denies := true
  view d :=
    {waiting := d.inner.2.machine.waiting.length,live := d.inner.2.machine.activations
     jobs := d.jobs.map (·.2),done := d.inner.2.machine.state.model.done,exit := d.exit}

/-! ## The number of failures with this font -/

private def base : Limits := {Limits.default with msgsPerFrame := 1,paragraphBytes := 1024}

private def config (lim : Limits) (bytes : ByteArray) : Option (Config lim) := do
  let face ← (Face.parse lim bytes).toOption
  return {context := {fonts := .single face,constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}

/-- The checks of the embedding. -/
def embed (bytes : ByteArray) : IO Nat := do
  let (some cfg,some few,some narrow) :=
      (config (limits base) bytes,config (limits base 4) bytes,config (Kit.Backlog.narrow base) bytes)
    | return ← expect "font" false
  let bad ← Tests.Kit.Backlog.checks (embedded cfg) (embedded few) (embedded narrow) base.activationWindow
  let result := starts cfg
  if let .error why := result then IO.eprintln s!"starts: {why}"
  return bad + (← expect "what a program can pile up: embedded start and refusal" result.isOk)

/-- The checks of the hosts without a display. -/
def headless (bytes : ByteArray) : IO Nat := do
  let (some cfg,some few,some narrow) :=
      (config (limits base) bytes,config (limits base 4) bytes,config (Kit.Backlog.narrow base) bytes)
    | return ← expect "font" false
  let a ← Tests.Kit.Backlog.checks (single cfg) (single few) (single narrow) base.activationWindow
  let b ← Tests.Kit.Backlog.checks (several cfg) (several few) (several narrow) base.activationWindow
  return a+b

end Tests.App.HostedBacklog

import LeanGtk.App.Host
import Tests.Kit.Suite
import LeanGtk.View.Primitives
import LeanGtk.A11y.Actions

/-! # Host input integration and retry (Plan.md §3.3, §4.6 H-8, §4.7 V-2/V-9) -/

namespace Tests.App.Host

open LeanGtk

private def lim : Limits :=
  { Limits.default with secureDelay := 50, eventQueue := 2, msgsPerFrame := 1 }
private abbrev Win := LeanGtk.Host.State Nat lim
private abbrev Tree := LaidOut Nat lim
private abbrev Config := LeanGtk.Host.Config Nat lim

private def program (subs : List (LeanGtk.Sub Nat) := []) : Program Nat Nat String Nat where
  init := (0,[])
  update msg n := (msg+n,[])
  scene _ := Window "" (pure ())
  subscriptions _ := subs
  onEffect id reply := some (id + reply)

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def window (cover : Bool) : Tree :=
  let button : Node Nat := { kind := .button, handlers.onTap := some 42 }
  let layer : Node Nat := { kind := .custom "cover", props.disabled := true }
  let root := build (Node.group #[button,layer])
  let children := root.children.mapIdx fun i r => placed r (if i == 0 || cover then 0 else 10)
  { placed root 0 with children, box.size := ⟨20,10⟩ }

private def secure : Bool :=
  let cfg : Config :=
    { routing := { secure := fun id => id.kind == .button
                   permit := fun _ _ _ _ _ => true } }
  let step := LeanGtk.Host.input (program []) 0 cfg
  let fire := fun (s : Win) (a : PointerAction) (x : Len) =>
    step s (.native (.pointer { action := a, position := ⟨x,2⟩ }))
  let click := fun s => fire (fire s (.down 1) 3).state (.up 1) 3
  let init := (LeanGtk.Host.present cfg [] {} (window false)).state
  let inside := (fire init .enter 3).state
  let sample := fun s t => (step s (.clock t)).state
  let short := click (sample inside 49)
  let boundary := click (sample inside 50)
  let away := fire (sample inside 45) .move 15
  let back := fire away.state .move 3
  let blocked := LeanGtk.Host.present cfg [] (sample inside 60) (window true)
  let restored := LeanGtk.Host.present cfg [] (sample blocked.state 70) (window false)
  short.take.1.isEmpty && boundary.take.1 == [42] &&
    (click (sample back.state 50)).take.1.isEmpty && (click (sample back.state 95)).take.1 == [42] &&
    (click (sample restored.state 119)).take.1.isEmpty &&
    (click (sample restored.state 120)).take.1 == [42]

private def overflow : Bool :=
  let subs : List (LeanGtk.Sub Nat) := [.rawKeys (fun _ => 1), .activated (fun _ t => t.serial+2),
    .rawKeys (fun _ => 3), .rawKeys (fun _ => 4)]
  let step := LeanGtk.Host.input (program subs) 0 ({} : Config)
  let raw := RawEvent.key { physical := 1, logical := .space, down := true }
  let first := step {} (.native raw)
  let (a,x) := first.take
  let (b,y) := (step x.state (.retry x.retry)).take
  let (c,z) := (step y.state (.retry y.retry)).take
  let (d,last) := (step z.state .pump).take
  first.retry.map (·.message) == [3,4] && !x.settled && !y.settled && !z.settled &&
    a ++ b ++ c ++ d == [1,2,3,4] && last.settled &&
    last.state.route.activation.issued == 1 && first.events.length == 1 && y.events.isEmpty

private def timers : Bool :=
  let cfg : Config := { interval := 10, frameCap := 4 }
  let start : List (LeanGtk.Sub Nat) := [.every 7 1,.frames (fun f => 100 + f.delta)]
  let subs : List (LeanGtk.Sub Nat) := [.every 7 2,.frames (fun f => 100 + f.delta)]
  let sample := fun s t => LeanGtk.Host.clock cfg subs s t
  let s := (LeanGtk.Host.present cfg start {} (window false)).state
  let early := (LeanGtk.Host.clock cfg start s 5).state
  let refreshed := (LeanGtk.Host.present cfg subs early (window false)).state
  let (tick,a) := (sample refreshed 7).take
  let (frame,b) := (sample a.state 10).take
  let (late,c) := (sample b.state 30).take
  let (delta,d) := c.take
  let idle := (LeanGtk.Host.present cfg [] d.state (window false)).state
  let blocked := LeanGtk.Host.present cfg [.every 0 0,.every 1 1,.every 2 2] idle (window false)
  (LeanGtk.Host.plan cfg subs refreshed false false).wakeAt == some 7 &&
    tick == [2] && frame == [100] && late == [2] && delta == [104] &&
    (sample d.state 29).take.1.isEmpty && d.state.commands.timers.deadline == some 37 &&
    LeanGtk.Host.plan cfg [] idle false false == ⟨false,none⟩ &&
    blocked.blockedSlots == [2] && !blocked.errors.isEmpty

private def responses : Bool := Id.run do
  let cfg : Config := {}
  let step := LeanGtk.Host.input (program []) 0 cfg
  let root := window false
  let s := (LeanGtk.Host.present cfg [] {} root).state
  let some button := root.locate [0] | return false
  let some owner := Lifecycle.owner? s.route.session button.id | return false
  let batch : List (Cmd Nat String) :=
    [.task ⟨fun _ => 1⟩, .task ⟨fun _ => 2⟩, .app "test", .app "ack", .after 5 7]
  let issued := Commands.run s.route.activation s.route.session s.commands batch (some owner)
  let active := {s with commands := issued.state}
  let done := step active (.taskDone 0 1)
  let removed := LeanGtk.Host.present cfg [] done.state (placed (build (.group #[])) 0)
  let again := LeanGtk.Host.present cfg [] removed.state root
  let (dropped,repaired) := again.take
  let stale := step repaired.state (.taskDone 1 2)
  let ack := step stale.state (.acknowledge 1)
  let silent := step ack.state (.effectDone 1 88)
  let (reply,out) := (step silent.state (.effectDone 0 77)).take
  let duplicate := step out.state (.effectDone 0 99)
  return done.take.1 == [1] && removed.cancelTasks == [1] &&
    dropped.isEmpty && stale.take.1.isEmpty && silent.take.1.isEmpty &&
    reply == [77] && duplicate.take.1.isEmpty &&
    (step duplicate.state (.clock 5)).take.1 == [7]

private def animated : Tree :=
  let a : View Nat := Button "Short" (withAnimation (.linear 30) (7 : Nat))
  let b : View Nat := Button "Long" (withAnimation (.linear 90) (7 : Nat))
  let root := build (Node.group #[a.one,b.one])
  let children := root.children.mapIdx fun i r => placed r (if i == 0 then 0 else 10)
  {placed root 0 with children,box.size := ⟨20,10⟩}

private def pointer (action : PointerAction) (x : Len := 3) : RawEvent :=
  .pointer {action,position := ⟨x,3⟩}

private def taps : Bool := Id.run do
  let root := animated
  let some t := root.children[1]? | return false
  let cfg : Config := {}
  let s := (LeanGtk.Host.present cfg [] {} root).state
  let click := fun x => [pointer (.down 1) x,pointer (.up 1) x]
  let key := fun logical down => RawEvent.key {physical := 12,logical,down}
  let routing := LeanGtk.Host.routing cfg []
  let accepted := Route.batch routing s.route 0
    ([pointer .enter] ++ click 3 ++ [pointer .move 13] ++ click 13 ++
      [key .enter true,key .enter false,key .space true,key .space false])
  let denied := Route.batch routing s.route 0
    [pointer .enter,pointer (.down 1),pointer .move 13,pointer (.up 1) 13]
  let secured := {routing with secure := fun _ => true}
  let blocked := Route.batch secured s.route 0 ([pointer .enter] ++ click 3)
  let shortcut := {routing with shortcuts := Shortcut.build [{chord := {key := .enter},message := 7}]}
  let plain := Route.native shortcut accepted.state 1 (key .enter true)
  let .ok (.message 7,some a) := A11y.performTransaction root t.id .activate | return false
  return accepted.emissions == [(7,some (.linear 30)),(7,some (.linear 90)),
      (7,some (.linear 90)),(7,some (.linear 90))] &&
    denied.emissions.isEmpty && blocked.emissions.isEmpty && plain.emissions == [(7,none)] &&
    a == .linear 90 && !(A11y.performTransaction root t.id .activate {secure := fun _ => true}).isOk

private def transactions : Bool :=
  let cfg : Config := {}
  let native := fun (s : Win) e => LeanGtk.Host.native cfg [] s e
  let s := (LeanGtk.Host.present cfg [] {} animated).state
  let inside := (native s (pointer .enter)).state
  let down := (native inside (pointer (.down 1))).state
  let full := LeanGtk.Host.enqueueTransactions down [(7,none),(7,some (.linear 90))]
  let up := native full.state (pointer (.up 1))
  let first := LeanGtk.Host.drain up.state
  let retried := LeanGtk.Host.input (program []) 0 cfg first.state (.retry up.retry)
  let second := LeanGtk.Host.drain retried.state
  let third := LeanGtk.Host.drain second.state
  up.retry.length == 1 && retried.retry.isEmpty && retried.events.isEmpty &&
    third.state.queue.items.isEmpty &&
    first.transactions ++ second.transactions ++ third.transactions ==
      [(7,none),(7,some (.linear 90)),(7,some (.linear 30))]

/-- Check exact dwell boundaries, FIFO overflow, timers, frame cadence and late replies. -/
def suite : Suite where
  name := "app.host"
  run := do
    let a ← expect "secure press, transient move and stationary occlusion" secure
    let b ← expect "bounded retry without reissuing activation" overflow
    let c ← expect "periodic slots, frame pacing, deadline and idle" timers
    let d ← expect "command receipts, stale completion and one-shot timer" responses
    let e ← expect "tap transactions, keyboard, shortcuts, denial and assistive activation" taps
    let f ← expect "equal messages keep distinct requests through queue and retry" transactions
    return a + b + c + d + e + f

end Tests.App.Host

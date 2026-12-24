import LeanGtk.App.Windows
import LeanGtk.View.Primitives
import LeanGtk.Proofs.Correctness.WindowRuntime
import Tests.Kit.Suite

/-! # Turns of the window runtime (Plan.md §4.7 V-5/V-9/V-10, §4.11 C-1)

The statements in `Spec/Correctness/WindowRuntime.lean` have hypotheses: a window with a turn, an
input that a turn does not settle, positive limits, a free clipboard slot. The first checks are real
programs in which they hold. The last one is the smallest known example in which the two runtimes
differ. -/

namespace Tests.App.WindowRuntime
open LeanGtk LeanGtk.Windows

private def lim : Limits := {Limits.default with eventQueue := 4,msgsPerFrame := 1}
private abbrev App := Program (List Nat) Nat Nat Nat
private abbrev M := Machine (List Nat) Nat Nat Nat lim
private def a : WindowRoster.Owner := ⟨.main,1⟩

private def key : RawEvent := .key {physical := 1,logical := .tab,down := true}

/-- It keeps every message that it gets, in order. One key gives five messages. -/
private def log : App where
  init := ([],[.app 100])
  update i ms := (ms ++ [i],[.app i])
  scene _ := Window "Log" (Text "x")
  subscriptions _ := [1,2,3,4,5].map fun i => .rawKeys fun _ => i

-- One key, with every turn that it takes.
private def turns (p : App) (m : M) (input : Windows.Input Nat Nat) :
    Option (M × List (M × Windows.Output Nat Nat)) := do
  let (first,out) ← (Windows.step p m input).toOption
  let mut m := first
  let mut all := [(first,out)]
  for _ in [:20] do
    if !m.busy then return (m,all)
    let (next,out) := Windows.resume p m
    m := next
    all := all ++ [(next,out)]
  none

private def commands (xs : List (M × Windows.Output Nat Nat)) : List Nat :=
  xs.flatMap fun x => x.2.effects.map (·.2.2)

/-- A burst that needs several turns: the hypotheses of the budget and progress statements hold. -/
private def burst (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let .ok (boot,first) := Windows.start log cfg | return false
  let some (last,all) := turns log boot (.native a key) | return false
  let some (one,_) := all.head? | return false
  let some (o,e,_) := one.turn? | return false
  let loads := all.map fun x => x.1.load log
  return first.effects.map (·.2.2) == [100] && o == a && continues e && one.busy &&
    -- The first four messages fit the queue. One was processed, so three wait there and one behind.
    loads == [4,3,2,1,0] && all.map (·.2.processed.length) == [1,1,1,1,1] &&
    all.dropLast.all (fun x => x.2.records.isEmpty && x.2.frames.isEmpty) &&
    all.map (fun x => x.2.frames.size) == [0,0,0,0,1] &&
    last.state.model == [1,2,3,4,5] && commands all == [1,2,3] &&
    -- Four effects may be open. The other two commands wait, in order.
    last.waiting.map (fun x => match x.2 with | .app i => i | _ => 0) == [4,5]

/-- The turn of a window and the step of the single-window runtime take the same messages. -/
private def same (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let .ok (boot,_) := Windows.start log cfg | return false
  let some w := boot.state.windows[a]? | return false
  let .ok (next,out) := Windows.step log boot (.native a key) | return false
  let one := Runtime.stepWith .ordinary log (boot.single w) (.native key)
  return out.processed.map Prod.snd == one.2.processed && out.processed == [(a,1)] &&
    next.state.model == one.1.model && out.events.map Prod.snd == one.2.events

/-- With the clipboard slot of the X11 driver: a copy with a live activation takes the slot, a
second one waits for it, and a copy with an old activation is denied through its receipt. -/
private def slot (cfg : Runtime.Config UserActivation lim) : Bool := Id.run do
  let copy : Program (Option UserActivation) UserActivation Empty Unit := {
    init := (none,[])
    update := fun t old => match old with
      | none => (some t,[.clipboardWrite t "a",.clipboardWrite t "b"])
      | some first => (old,[.clipboardWrite first "c"])
    scene := fun _ => Window "Copy" (Text "x")
    subscriptions := fun _ => [.activated fun _ t => t] }
  let .ok (boot,_) := Windows.start copy cfg .ordinary true | return false
  let .ok (m,out) := Windows.step copy boot (.native a key) | return false
  let some (_,r) := m.clipboard | return false
  let .privileged _ (.clipboardWrite "a") := r.request | return false
  let .ok free := m.completeClipboard a none | return false
  let .ok (m2,out2) := Windows.step copy free .pump | return false
  let some (_,r2) := m2.clipboard | return false
  let .privileged _ (.clipboardWrite "b") := r2.request | return false
  let .ok free2 := m2.completeClipboard a none | return false
  let .ok (late,_) := Windows.step copy free2 (.clock (2*lim.activationWindow)) | return false
  let .ok (m3,out3) := Windows.step copy late (.native a (.key {physical := 2,logical := .tab,down := true}))
    | return false
  let #[(_,r3)] := out3.records | return false
  let .denied _ := r3.request | return false
  return boot.clipboard.isNone && out.records.isEmpty && m.waiting.length == 1 &&
    out2.records.isEmpty && m2.waiting.isEmpty && m3.clipboard.isNone && out3.failures.isEmpty

/-- The one known difference in the order of messages. A periodic message is due at 5 and a delayed
one at 7. If one clock input at 10 finds both due, the single-window runtime delivers them by time,
and the window runtime delivers the delayed one first, because it belongs to the window and the
period belongs to the application. -/
private def clockOrder (cfg : Runtime.Config Nat lim) : Bool := Id.run do
  let p : App := {
    init := ([],[.after 7 2]),update := fun i ms => (ms ++ [i],[])
    scene := fun _ => Window "Clock" (Text "x"),subscriptions := fun _ => [.every 5 1] }
  let .ok (boot,_) := Windows.start p cfg | return false
  let some (last,_) := turns p boot (.clock 10) | return false
  let (s,_) := Runtime.startWith .ordinary p cfg
  let mut (s,out) := Runtime.stepWith .ordinary p s (.clock 10)
  for _ in [:5] do
    let some more := Runtime.continuation (ρ := Nat) s out | break
    (s,out) := Runtime.stepWith .ordinary p s more
  return last.state.model == [2,1] && s.model == [1,2]

/-- Every machine that `start` returns is one of the runs that `window_runtime_run` speaks about. -/
example (cfg : Runtime.Config Nat lim) (m : M) (out : Windows.Output Nat Nat)
    (ok : Windows.start log cfg = .ok (m,out)) :
    m.state.model = (folded .ordinary log log.init.1 out.processed).model :=
  (LeanGtk.Proofs.window_runtime_run _ _ _ _ _ _ log m _ _ _ (.start ok)).1

/-- Real programs for the hypotheses of the window runtime's statements. -/
def suite : Suite where
  name := "app.windowRuntime"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "window font" false
    let context : Snapshot.Context lim := {fonts := .single face,constraints := .tight ⟨80,40⟩}
    let target : Presentation.Target := {w := 80,h := 40}
    let x ← expect "a burst takes one message each turn, in order, and draws once" (burst {context,target})
    let y ← expect "one turn is one step of the single-window runtime" (same {context,target})
    let z ← expect "the clipboard slot takes accepted copies one by one" (slot {context,target})
    let w ← expect "delayed messages come before periodic ones of the same clock input" (clockOrder {context,target})
    return x+y+z+w

end Tests.App.WindowRuntime

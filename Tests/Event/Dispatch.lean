import LeanGtk.Event.Grab
import Tests.Kit.Suite

/-! # Dispatch, validated gestures and lifetime repair (Plan.md §4.6 H-2, H-4) -/

namespace Tests.Event.Dispatch

open LeanGtk

private abbrev Ctx := Grab.Context Nat .default
private abbrev Tree := LaidOut Nat .default

private def leaf (id : Nat) (kind : NodeKind := .button) : Node Nat :=
  { kind, handlers := { onTap := some id, onHover := some fun b =>
      if b then 10 + id else 20 + id } }

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def context (prior : Lifecycle.Session Nat := Lifecycle.empty) (first : Nat := 1)
    (kind : NodeKind := .button) : Ctx :=
  let root := build (Node.group #[leaf first kind,leaf 2])
  let children := root.children.mapIdx fun i r => placed r (if i == 0 then 0 else 10)
  { session := (Lifecycle.step prior (some root)).1
    root := { placed root 0 with children, box.size := ⟨20,10⟩ } }

private def raw (a : PointerAction) (x : Len := 2) : RawEvent :=
  .pointer { action := a, position := ⟨x,5⟩ }

private def phases (ctx : Ctx) : Bool := Id.run do
  let some t := hitTest ctx.root ⟨2,5⟩ | return false
  let handler : EventDispatch.Handler Nat .default := fun _ _ s =>
    let a := if s.phase == .capture then 10 else 20
    { message := some (a + s.node.source.handlers.onTap.getD 0) }
  let stop : EventDispatch.Handler Nat .default := fun id e s =>
    { handler id e s with consumed := s.node.id == id }
  let calls := EventDispatch.run t (.hover true) handler
  let short := EventDispatch.run t (.hover true) stop
  let bad := { t with ancestors := [t.node] }
  let key : KeyEvent := { physical := 36, logical := .enter, down := true }
  let node := { t.node with source.handlers.onChange := some String.length }
  let changed := EventDispatch.run { t with node } (.changed "Ada")
  return EventDispatch.widget t key == some (some 1) &&
    (EventDispatch.widget t {key with «repeat» := true}).isNone &&
    (EventDispatch.widget t {key with modifiers.alt := true}).isNone &&
    EventDispatch.messages changed == [3] && EventDispatch.messages calls == [10,11,21,20] &&
    EventDispatch.messages short == [10,11] &&
    (EventDispatch.run bad (.hover true) handler).isEmpty

private def gestures (ctx : Ctx) : Bool := Id.run do
  let (v,down) := Grab.raw ctx {} none 0 (raw (.down 1))
  let (_,dup) := Grab.raw ctx v down.state 1 (raw (.down 1))
  let (_,up) := Grab.raw ctx v down.state 2 (raw (.up 1))
  let (_,late) := Grab.raw ctx v down.state 300000000 (raw (.up 1))
  let (_,lost) := Grab.raw ctx v down.state 3 (.window (.focus false))
  let (_,move) := Grab.raw ctx v down.state 1 (raw .move 16)
  let (_,away) := Grab.raw ctx v move.state 2 (raw (.up 1) 16)
  let (_,back) := Grab.raw ctx v move.state 2 (raw (.up 1))
  let (_,chord) := Grab.raw ctx v down.state 1 (raw (.down 2) 16)
  let [a] := down.deliveries | return false
  let [m] := move.deliveries | return false
  let [c] := chord.deliveries | return false
  let [u] := away.deliveries | return false
  let [canceled] := lost.deliveries | return false
  return a.recipient.owner == m.recipient.owner && a.recipient.owner == c.recipient.owner &&
    a.recipient.owner == u.recipient.owner && a.recipient.owner == canceled.recipient.owner &&
    dup.deliveries.isEmpty && chord.state.isSome && up.messages == [1] && up.state.isNone &&
    late.messages == [1] && away.messages.isEmpty && away.state.isNone && back.messages == [1] &&
    canceled.signal == .cancel 1 && lost.messages.isEmpty && lost.state.isNone &&
    down.close.state.isNone && down.close.deliveries.map (·.signal) == [a.signal,.cancel 1]

/-- A view that is no control has the tap gesture, with its limits of 250 ms and 8 pixels. -/
private def limits (ctx : Ctx) : Bool := Id.run do
  let taps := fun (time : Nat) (far stop : Len) =>
    let (v,down) := Grab.raw ctx {} none 0 (raw (.down 1) 0)
    let (v,move) := Grab.raw ctx v down.state 1 (raw .move far)
    (Grab.raw ctx v move.state time (raw (.up 1) stop)).2.messages == [1]
  return taps 250000000 8 8 && !taps 250000001 0 0 && !taps 2 9 9 && !taps 2 9 0

private def repairs (ctx : Ctx) : Bool := Id.run do
  let (v,b) := Grab.raw ctx {} none 0 (raw (.down 1))
  let some held := b.state | return false
  let lost := (Lifecycle.step ctx.session none).1
  let removed := { ctx with session := lost, root.children := #[] }
  let changed := context ctx.session 8
  let (_,up) := Grab.raw changed v b.state 2 (raw (.up 1))
  let check := fun (next : Ctx) =>
    let out := Grab.repair next b.state
    out.state.isNone && out.deliveries.map (·.signal) == [.cancel 1] &&
      out.deliveries.map (·.recipient.owner) == [held.recipient.owner] &&
      (Grab.repair next out.state).deliveries.isEmpty
  return up.messages == [8] && check removed && check (context lost) &&
    check {ctx with root.style.hidden := true} && check {ctx with root.style.disabled := true} &&
    check {ctx with root.clip := some .empty}

private def hover (ctx : Ctx) : Bool :=
  let a := Grab.hoverAt ctx none ⟨1,1⟩
  let b := Grab.hoverAt ctx none ⟨11,1⟩
  let change := fun x y => (Grab.hoverChange x y).flatMap fun d =>
    EventDispatch.messages (d.calls (μ := Nat) (lim := .default))
  change none a == [11] && change a a == [] && change a b == [21,12] && change b none == [22]

/-- Check both phases, explicit consumption, input repairs, identity and gestures. -/
def suite : Suite where
  name := "event.dispatch"
  run := do
    let ctx : Ctx := context
    let a ← expect "capture, bubble and stop" (phases ctx)
    let b ← expect "paired release, chords, late and returning clicks, reset" (gestures ctx)
    let l ← expect "limits of a tap on a view" (limits (context (kind := .image)))
    let c ← expect "lifetime loss, disabled ancestor and current handlers" (repairs ctx)
    let d ← expect "hover transitions" (hover ctx)
    return a + b + l + c + d

end Tests.Event.Dispatch

import LeanGtk.App.ScrollMotion
import Tests.Kit.Suite

/-! # Scroll staging against the validated route (Plan.md §4.5 L-10, §4.8 A-5) -/

namespace Tests.App.ScrollMotion
open LeanGtk LeanGtk.ScrollMotion

private abbrev Tree := LaidOut Nat .default
private abbrev Win := Route.State Nat .default

private def empty : State := {}

private def view (pos : Len := 0) (content : Len := 900) (reduce : Bool := false)
    (consume : Bool := false) : Tree :=
  let node : Node Nat :=
    {kind := .scrollView, initialState := .int pos.units
     handlers.onAdjust := if consume then some (fun _ => some 9) else none}
  let box : Box := {size := ⟨100,100⟩,clip := true
                    children := #[⟨⟨0,-pos⟩,{size := ⟨70,content⟩}⟩]}
  {source := build node, env := ({} : Env).set .reduceMotion reduce, style := {}, box
   origin := ⟨0,0⟩,clip := some ⟨0,0,100,100⟩,paragraph := none,textOrigin := ⟨0,0⟩,children := #[]}

private def install (t : Tree) (s : Win := .empty) : Win :=
  (Route.present {} s 0 t).state

private def pointer (action : PointerAction) (x y : Len) : RawEvent :=
  .pointer {action,position := ⟨x,y⟩}

private def entered (t : Tree) : Win :=
  (Route.native {} (install t) 0 (pointer .enter 10 10)).state

private def wheel : RawEvent := .scroll {position := ⟨10,10⟩,delta := ⟨0,60⟩}

private def realWheel : Bool := Id.run do
  let t := view
  let before := entered t
  let event := Route.native {} before 1 wheel
  let after := event.state
  let motion := empty.update before after event.events [] 0
  let some owner := Lifecycle.owner? after.session t.id | return false
  let tree := motion.applyTo after.session t.source
  let retry := motion.state.update after after [] [] 0
  let published := install (view 60) after
  let armed := retry.state.repair published 0
  let tick := armed.state.update published published [] [] 100000000
  let endFrame := tick.state.update published published [] [] 200000000
  let done := endFrame.state.repair (install (view 108) after) 200000000
  return after.scrollTo == some (t.id,60) && tree.state == .int (60 : Len).units &&
    motion.dirty && motion.errors.isEmpty && motion.writes == [(owner,60)] &&
    retry.state.deadlines 0 == [some 200000000] && !armed.dirty &&
    tick.writes == [(owner,96)] && endFrame.writes == [(owner,108)] &&
    endFrame.dirty && done.state.tracks.isEmpty && !done.dirty

private def ignored : Bool :=
  let before := entered (view (consume := true))
  let out := Route.native {} before 1 wheel
  let motion := empty.update before out.state out.events [] 0
  let stale := {before with scrollTo := some ((view).id,50)}
  let ignored := empty.update stale stale out.events [] 0
  let fake := empty.update before stale [⟨wheel,true⟩] [] 0
  out.messages == [9] && out.state.scrollTo.isNone && !motion.dirty &&
    motion.writes.isEmpty && ignored.writes.isEmpty && fake.writes.isEmpty

private def programmatic : Bool := Id.run do
  let t := view
  let s := entered t
  let some o := Lifecycle.owner? s.session t.id | return false
  let seek : Request := ⟨t.id,500,some (.linear 100)⟩
  let request := empty.update s s [] [⟨t.id,100,none⟩,seek] 0
  let middle := request.state.update s s [] [] 50
  let reduced := middle.state.update s s [] [] 50 true
  let localPref := middle.state.repair (install (view 300 900 true) s) 50
  let small := middle.state.repair (install (view 50 150) s) 50
  let direct := middle.state.update s s [] [⟨t.id,1000,none⟩] 50
  let missing := empty.update s s [] [{seek with id.kind := .button}] 0
  return request.writes == [(o,100)] && middle.writes == [(o,300)] &&
    reduced.writes == [(o,500)] && reduced.state.deadlines 50 == [none] &&
    localPref.writes == [(o,500)] && localPref.state.tracks.isEmpty && localPref.dirty &&
    small.writes == [(o,50)] && small.state.tracks.isEmpty &&
    direct.writes == [(o,800)] && direct.state.deadlines 50 == [none] &&
    !missing.errors.isEmpty && missing.writes.isEmpty

private def interrupted : Bool := Id.run do
  let t := view
  let s := entered t
  let some o := Lifecycle.owner? s.session t.id | return false
  let motion := empty.update s s [] [⟨t.id,500,some (.linear 100)⟩] 0
  let down := Route.native {} s 1 (pointer (.down 1) 98 2)
  let held := motion.state.update s down.state down.events [] 10
  let drag := Route.native {} down.state 2 (pointer .move 98 99)
  let toEnd := held.state.update down.state drag.state drag.events [] 11
  let rejected := toEnd.state.update drag.state drag.state [] [⟨t.id,0,none⟩] 11
  return down.state.barDrag == some o && held.state.deadlines 10 == [none] &&
    held.writes == [(o,0)] && toEnd.writes == [(o,800)] &&
    rejected.writes == [(o,800)] && !rejected.errors.isEmpty

private def lifetime : Bool := Id.run do
  let t := view
  let s := install t
  let some old := Lifecycle.owner? s.session t.id | return false
  let staged := empty.update s s [] [⟨t.id,200,none⟩,⟨t.id,500,some (.linear 100)⟩] 0
  let removed := install {t with source := build (.group #[])} s
  let again := install t removed
  let some fresh := Lifecycle.owner? again.session t.id | return false
  let repaired := staged.state.repair again 40
  return fresh != old && (staged.applyTo again.session t.source).state == t.source.state &&
    repaired.writes.isEmpty && repaired.state.tracks.isEmpty

/-- `n` scroll views beside each other, each on its way. The records after the first step, after one more step
and after a repair. -/
private def many (lim : Limits) (n : Nat) : List Nat := Id.run do
  let source : Node Nat := .group (Array.replicate n {kind := .scrollView,initialState := .int 0})
  let r := build source
  let part (r : Retained Nat) (children : Array (LaidOut Nat lim)) : LaidOut Nat lim :=
    {source := r, env := {}, style := {}
     box := {size := ⟨100,100⟩,clip := true,children := #[⟨⟨0,0⟩,{size := ⟨70,900⟩}⟩]}
     origin := ⟨0,0⟩, clip := some ⟨0,0,100,100⟩, paragraph := none, textOrigin := ⟨0,0⟩, children := children}
  let tree := part r (r.children.map (part · #[]))
  let s : Route.State Nat lim := (Route.present {} .empty 0 tree).state
  let seeks := r.children.toList.map fun (c : Retained Nat) => (⟨c.id,500,some (.linear 100)⟩ : Request)
  let first := empty.update s s [] seeks 0
  let next := first.state.update s s [] [] 50
  let last := next.state.repair s 50
  return [first,next,last].map (·.state.tracks.length)

/-- A view of 40 nodes may have 39 moving scroll views, and none is lost. With a limit below the number of
views, which no accepted view has, only so many stay. Mutations: a smaller cut, and none. -/
private def crowded : Bool :=
  many {Limits.default with nodes := 40} 39 == [39,39,39] && many {Limits.default with nodes := 7} 39 == [7,7,7]

/-- Cover validated routing, backpressure, independent commands and lifecycle. -/
def suite : Suite where
  name := "app.scrollMotion"
  run := do
    let a ← expect "validated wheel, retry, kinetic tail and final commit" realWheel
    let b ← expect "consumed, unchanged and synthetic inputs" ignored
    let c ← expect "ordered commands, resize and both motion preferences" programmatic
    let d ← expect "scrollbar capture interrupts and owns scrolling" interrupted
    let e ← expect "no writes or motion across births" lifetime
    let f ← expect "as many scroll views as a view can have, and more" crowded
    return a+b+c+d+e+f

end Tests.App.ScrollMotion

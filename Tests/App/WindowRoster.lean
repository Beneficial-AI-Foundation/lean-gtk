import LeanGtk.App.WindowRoster
import LeanGtk.Event.Focus
import LeanGtk.Tree.Lifecycle
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Window lifetime and post-update projection checks (Plan.md §4.6 H-5, §4.7 V-2/V-5) -/

namespace Tests.App.WindowRoster
open LeanGtk LeanGtk.WindowRoster

private def app : Program Nat Nat Nat Nat where
  init := (0,[.app 42])
  update m _ := (m,[.app m])
  subscriptions n := [.windowEvents (fun _ => n)]
  onEffect i n := some (i+n)
  scene n :=
    let main := Window "Workspace" (Button "Main" 0)
    match n with
    | 0 => main.addWindow (.number 7) "Edit" (Button "A" 1)
    | 1 =>
      let first : Scene Nat := {
        key := .number 7, title := "Moved", content := Button "B" 2, options := {fullScreen := true}}
      first.addWindow .main "Workspace" (Button "Main" 0)
    | 2 => main.addWindow (.named "7") "Edit" (Button "Replacement" 7)
    | 3 => main.addWindow .main "Duplicate" (Button "Invalid" 3)
    | _ => main

private def reordered : Bool := Id.run do
  let .ok a := prepare empty app 0 | return false
  let [root,editor] := a.added | return false
  let .ok b := prepare a.state app 1 | return false
  let [first,second] := b.slots | return false
  let .ok c := prepare b.state app 2 | return false
  let [replacement] := c.added | return false
  let .ok d := prepare c.state app 0 | return false
  let [reborn] := d.added | return false
  return root.key == .main && editor.key == .number 7 && first.owner == editor &&
    second.owner == root && first.window.title == "Moved" && first.window.options.fullScreen &&
    b.added.isEmpty && b.removed.isEmpty && c.removed == [editor] &&
    replacement.key == .named "7" && d.removed == [replacement] &&
    reborn.key == editor.key && reborn.birth > editor.birth &&
    d.state.owners == [root,reborn] && (d.state.project? editor app).isNone

private def projected : Bool := Id.run do
  let .ok d := prepare empty app 0 | return false
  let some o := d.state.owner? (.number 7) | return false
  let some p := d.state.project? o app | return false
  let (next,[.app 1]) := p.update 1 0 | return false
  let [.windowEvents f] := p.subscriptions next | return false
  let target := p.scene next
  let some remove := target.content.one.handlers.onTap | return false
  let (model,[.app 2]) := p.update remove next | return false
  let .ok none := d.state.select o app model | return false
  let gone := p.scene model
  let .error (.invalidArgument _) := d.state.select o app 3 | return false
  return p.onEffect 7 9 == some 16 && f .expose == 1 &&
    target.title == "Moved" && target.key == o.key && target.additional.isEmpty &&
    target.options.fullScreen && model == 2 && gone.key == o.key && gone.title == "" &&
    gone.content.nodes.isEmpty && gone.additional.isEmpty &&
    (p.scene 3).content.nodes.isEmpty && !(prepare d.state app 3).isOk &&
    !(prepare d.state app 0 {} {Limits.default with children := 1}).isOk

private def closing : Bool := Id.run do
  let .ok a := prepare empty app 0 | return false
  let [root,o] := a.added | return false
  let .ok b := prepare a.state app 1 {close := [o,root,o],reopen := [o.key]} | return false
  let .ok c := prepare b.state app 0 | return false
  let .ok d := prepare c.state app 0 {reopen := [root.key]} | return false
  let [newRoot] := d.added | return false
  let .ok e := prepare d.state app 4 | return false
  let .ok f := prepare e.state app 0 {close := [o,root]} | return false
  let [newEdit] := f.added | return false
  let .ok g := prepare f.state app 0 {close := [o,root]} | return false
  return b.removed == [root,o] && b.slots.isEmpty && c.slots.isEmpty &&
    c.removed.isEmpty && newRoot.key == root.key && newRoot.birth > root.birth &&
    d.state.owners == [newRoot] && newEdit.key == o.key && newEdit.birth > o.birth &&
    g.state.owners == [newRoot,newEdit] && g.removed.isEmpty && g.added.isEmpty

private def isolated : Bool := Id.run do
  let .ok a := prepare empty app 0 | return false
  let [root,o] := a.added | return false
  let [main,edit] := a.slots | return false
  let t := build edit.window.content.one
  let scope := Focus.Scope.ofEntries [⟨t.id,true,true,true⟩]
  let focus := scope.request t.id
  let (session,_) := Lifecycle.step Lifecycle.empty (some t)
  let some node := Lifecycle.owner? session t.id | return false
  let ticket : Lifecycle.Ticket := ⟨1,node⟩
  let states : Std.HashMap Owner Focus.State := Std.HashMap.ofList [(root,none),(o,focus)]
  let .ok b := prepare a.state app 1 | return false
  let [(_,some first),(_,some second)] := b.attach states | return false
  let .ok c := prepare b.state app 2 | return false
  let .ok d := prepare c.state app 0 | return false
  let [(_,some third),(fresh,none)] := d.attach states | return false
  let (newSession,_) := Lifecycle.step Lifecycle.empty (some (build fresh.window.content.one))
  -- Both sessions can issue the same node ticket. Gate on the window first.
  return (build main.window.content.one).id == t.id && first == some t.id &&
    second.isNone && third.isNone && b.state.deliver o focus == some focus &&
    (d.state.deliver o focus).isNone && Lifecycle.deliver newSession ticket 7 == some 7 &&
    (d.state.deliver o ticket).isNone && d.state.live fresh.owner

/-- Reorder, removal during update, suppression, reopening and independent focus. -/
def suite : Suite where
  name := "app.windowRoster"
  run := do
    let a ← expect "survivors keep their owners as the primary changes" reordered
    let b ← expect "post-update projection cannot show a sibling or invalid scene" projected
    let c ← expect "last close, suppression, explicit reopen and stale close" closing
    let d ← expect "reused window and node keys reject stale focus and task results" isolated
    return a+b+c+d

end Tests.App.WindowRoster

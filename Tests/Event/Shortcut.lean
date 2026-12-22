import LeanGtk.Event.Shortcut
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Shortcut lookup and key ownership (Plan.md §4.6 H-7) -/

namespace Tests.Event.Shortcut

open LeanGtk LeanGtk.Shortcut Tests.Kit

private def pane : Scope := .subtree {path := IdPath.root.child 0,kind := .group}

private def save : Chord := {key := .character 's',control := true}

private def key : KeyEvent :=
  {physical := 12,logical := .character 'S',down := true,
   modifiers := {control := true,capsLock := true,numLock := true}}

private def bindings : List (LeanGtk.Shortcut.Binding Nat) :=
  [{chord := save,message := 1,allowRepeat := true},
   {chord := save,message := 2,scope := pane,enabled := false},
   {chord := {save with key := .character 'S'},message := 3,scope := pane},
   {chord := save,message := 4,scope := pane}]

private def table := LeanGtk.Shortcut.build bindings

private def resolution : Bool :=
  let msg := fun scopes k => (resolve table scopes k).map (·.message)
  table.conflicts == [⟨pane,save⟩] &&
  msg [pane,.window] key == some 3 && msg [.window,pane] key == some 1 &&
  msg [pane,.window] {key with «repeat» := true} == some 1 &&
  msg [pane] {key with «repeat» := true} == none &&
  msg [pane,.window] {key with down := false} == none &&
  msg [pane,.window] {key with modifiers := {control := true,shift := true}} == none &&
  msg [] key == none

private def priority : Bool :=
  let decline : Handler Nat := fun _ => none
  let accept : Handler Nat := fun _ => some (some 99)
  let ime : Handler Nat := fun _ => some none
  let scopes := [pane,.window]
  route table scopes ime accept key == some ⟨.text,none⟩ &&
  route table scopes accept accept key == some ⟨.text,some 99⟩ &&
  route table scopes decline accept key == some ⟨.shortcut pane,some 3⟩ &&
  route table [] decline accept key == some ⟨.widget,some 99⟩ &&
  route table [] decline decline key == none &&
  routeEvent table scopes accept accept {raw := .key key,synthetic := true} == none &&
  routeEvent table scopes accept accept {raw := .text (.commit "s")} == none

private def conflictCount (n : Nat) : Bool :=
  let rows : List (LeanGtk.Shortcut.Binding Nat) :=
    (List.range n).map fun i => {chord := save,message := i,enabled := false}
  let t := LeanGtk.Shortcut.build rows
  t.conflicts == (if n ≥ 2 then [⟨.window,save⟩] else []) &&
    (resolve t [.window] key).isNone

/-- Check scope precedence, conflicting and disabled declarations, repeats and text capture. -/
def suite : Suite where
  name := "event.shortcut"
  run := do
    let mut failures := 0
    failures := failures + (← expect "canonical conflicts and scope precedence" resolution)
    failures := failures + (← expect "text, shortcut and widget priority" priority)
    failures := failures + (← expect "disabled duplicates also conflict" ((List.range 32).all conflictCount))
    return failures

end Tests.Event.Shortcut

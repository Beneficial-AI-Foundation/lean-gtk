import LeanGtk.Event.Focus
import Tests.Kit.Suite

/-! # Keyboard traversal of presented windows and scopes (Plan.md §4.6 H-5) -/

namespace Tests.Event.Focus

open LeanGtk LeanGtk.Focus

private def button : Node Nat := { kind := .button, props.text := "OK" }

private def row (props : NodeProps := {}) : Node Nat :=
  { kind := .hstack, props, children := #[button, {kind := .textField, props.text := "Name"}] }

private def window : Node Nat :=
  { kind := .vstack
    children := #[button, row { disabled := true }, row { hidden := true },
      row { opacity := 0 }, row {}, {kind := .text, props.text := "Static"}] }

private def presented (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let .ok t := (build window).toLayout fonts | return false
  let .ok out := t.place .unbounded | return false
  let some a := out.root.locate [0] | return false
  let some disabled := out.root.locate [1] | return false
  let some inner := out.root.locate [4] | return false
  let some b := inner.locate [0] | return false
  let some c := inner.locate [1] | return false
  let .ok clipped := t.place .unbounded ⟨0,0⟩ (some a.frame) | return false
  let all := Scope.ofTree out.root
  let sub := Scope.ofTree inner
  return all.order == [a.id,b.id,c.id] && sub.order == [b.id,c.id] &&
    (Scope.ofTree disabled).order.isEmpty && (Scope.ofTree clipped.root).order == [a.id] &&
    (Scope.ofTree inner (·.kind == .textField)).order == [c.id] &&
    all.tabNext none == some a.id && all.tabPrev none == some c.id &&
    all.tabNext (some c.id) == some a.id && all.tabPrev (some a.id) == some c.id &&
    all.tabSteps 3 (some b.id) == some b.id && sub.tabNext (some c.id) == some b.id &&
    sub.repair (some a.id) == none && sub.repair (some c.id) == some c.id &&
    sub.request a.id == none && sub.tabPrev (some a.id) == some c.id

private def replacement : Bool :=
  let id := (build button).id
  let stop : Entry := ⟨id,true,true,true⟩
  let initial := Scope.ofEntries [stop, stop]
  let x := initial.request id
  let removed := Scope.ofEntries []
  let disabled := Scope.ofEntries [{ stop with enabled := false }]
  x == some id && initial.order == [id] && initial.tabNext x == x && initial.tabPrev x == x &&
    removed.repair x == none && removed.tabNext x == none && removed.tabPrev none == none &&
    disabled.repair x == none && disabled.request id == none

/-- Check scope membership against actual layout, with stale and duplicate owners. -/
def suite : Suite where
  name := "event.focus"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "focus font" false
    let a ← expect "presented focus, subtree, clips and traversal" (presented (.single face))
    let b ← expect "removal, disabling, empty scope and single owner" replacement
    return a + b

end Tests.Event.Focus

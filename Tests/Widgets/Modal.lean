import LeanGtk.Widgets.Alert
import LeanGtk.App.Host
import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Modal routing and secure confirmations (Plan.md §4.6 H-5, H-8) -/

namespace Tests.Widgets.Modal
open LeanGtk

private abbrev Tree := LaidOut Nat .default
private abbrev Cfg := Route.Config Nat .default SecureAction.State

private def place (fonts : LayoutFonts .default) : Result Tree := do
  let window : Size := ⟨480,320⟩
  let v := ConfirmationDialog window (Button "Base" 1) "delete" "Delete?" "This removes a note."
    {title := "Delete",message := 3,destructive := true} 2
  let t ← (build v.one).toLayout fonts
  return (← t.place (.tight window)).root

private def routing (root : Tree) : Cfg :=
  Host.routing {routing := {focusable := Sheet.focusable root,secure := fun id => id.kind == .image}} []

private def keys (root : Tree) : Bool := Id.run do
  let cfg := routing root
  let some base := (Focus.nodes root).find? (·.source.handlers.onTap == some 1) | return false
  let some cancel := (Focus.nodes root).find? (·.source.handlers.onTap == some 2) | return false
  let some confirm := (Focus.nodes root).find? (·.source.handlers.onTap == some 3) | return false
  let prior : Route.State Nat .default SecureAction.State :=
    {Route.State.initial {} with focus := some base.id}
  let s := (Route.present cfg prior 0 root).state
  let plain := Focus.Scope.ofTree root
  if !base.style.disabled || plain.order != s.scope.order || s.focus.isSome ||
      (s.scope.order.contains base.id) || !(s.scope.order.contains confirm.id) ||
      !(s.scope.order.contains cancel.id) then return false
  let direct := (Route.requestFocus cfg s cancel.id).state
  let refused := (Route.requestFocus cfg direct base.id).state
  let key := fun logical down => RawEvent.key {logical,down,physical := 12}
  let tab := Route.batch cfg refused 1 [key .tab true,key .tab false]
  let enter := Route.batch cfg tab.state 2 [key .enter true,key .enter false]
  let back := (Route.requestFocus cfg enter.state cancel.id).state
  let accepted := Route.batch cfg back 3 [key .enter true,key .enter false]
  let cycled := ModalScope.run s.scope (some base.id)
    [.request cancel.id,.next,.request base.id,.prev]
  return refused.focus == some cancel.id && tab.state.focus == some confirm.id &&
    enter.messages.isEmpty && accepted.messages == [2] && cycled == some cancel.id &&
    ModalScope.restore s.scope (some base.id) == s.scope.order.head? &&
    (ModalScope.panel (none : Option Tree)).order.isEmpty

private def secure (root : Tree) : Bool := Id.run do
  let cfg := routing root
  let some t := (Focus.nodes root).find? (·.source.handlers.onTap == some 3) | return false
  let p : Point := ⟨t.visibleFrame.x0 + 2,t.visibleFrame.y0 + 2⟩
  let some hit := hitTest root p | return false
  if hit.id != t.id || !cfg.secure t.id || A11y.supports t {} .activate then return false
  let s := (Route.present cfg (.initial {}) 0 root).state
  let pointer := fun action => RawEvent.pointer {action,position := p}
  let entered := Route.native cfg s 0 (pointer .enter)
  let delay := Limits.default.secureDelay
  let early := Route.native cfg entered.state (delay - 1) (pointer (.down 1))
  let released := Route.native cfg early.state delay (pointer (.up 1))
  let accepted := Route.batch cfg released.state delay [pointer (.down 1),pointer (.up 1)]
  return early.messages.isEmpty && released.messages.isEmpty && accepted.messages == [3]

/-- Check actual presented control geometry, routing and the host classifier. -/
def suite : Suite where
  name := "widgets.modal"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "modal font" false
    let .ok root := place (LayoutFonts.single face) | return ← expect "modal layout" false
    let a ← expect "repair, denied focus, Tab, Enter and restoration" (keys root)
    let b ← expect "default button requires dwell despite unrelated custom policy" (secure root)
    return a+b

end Tests.Widgets.Modal

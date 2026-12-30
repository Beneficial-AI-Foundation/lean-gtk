import LeanGtk.View.Animation
import LeanGtk.View.Transition
import LeanGtk.Widgets.Alert
import LeanGtk.App.Hello
import LeanGtk.App.Host
import LeanGtk.App.Login
import LeanGtk.App.NesShell
import LeanGtk.App.PdfShell
import LeanGtk.App.SoundBoard
import LeanGtk.Driver.Assets
import Tests.Apps.Gallery
import Tests.Kit.Suite
import Tests.Scenes.Editor
import Tests.Scenes.Notes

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

/-! ## Protected buttons on the screen -/

private def config {μ : Type} (fonts : LayoutFonts .default) (size : Size) : Runtime.Config μ .default :=
  {context := {fonts,constraints := .tight size},target := {w := size.w.units.toNat/64,h := size.h.units.toNat/64}}

/-- The buttons of a window that can be seen, with whether each one could be pressed if it were protected. -/
private def shown {σ μ : Type} (s : Runtime.State σ μ .default) : Option (List (String × Bool)) := do
  let root ← s.host.route.root
  let _ ← root.composition
  return (HitTarget.frontToBack root).filterMap fun t =>
    if t.id.kind == .button && !decide t.node.visibleFrame.IsEmpty then
      some (t.node.source.props.label,SecureAction.clear root t.id) else none

/-- No button of this program but those under a dialog is blocked for good, at its start and one second later. -/
private def free {σ μ ε ρ : Type} (name : String) (least : Nat) (p : Program σ μ ε ρ) (fonts : LayoutFonts .default)
    (size : Size) (under : List String := []) : IO Nat := do
  let (s,_) := Runtime.start p (config fonts size)
  let (later,_) := Runtime.step p s (.clock 1000000000)
  let mut bad := 0
  for s in [s,later] do
    let some all := shown s | return bad + (← expect s!"{name} has a picture" false)
    let blocked := (all.filter (!·.2)).map (·.1)
    bad := bad + (← expect s!"each of {all.length} buttons of {name} can be pressed, not {blocked}, and under others are {under}"
      (blocked == under && least ≤ all.length))
  return bad

/-- An alert that fades in when 0 is sent. -/
private def asking : Program (Bool × List Nat) Nat Empty Unit where
  init := ((false,[]),[])
  update n s := (if n == 0 then (true,s.2) else (s.1,s.2 ++ [n]),[])
  scene s := Window "Ask" ((ZStack do
    Button "Base" 1
    if s.1 then (Alert "Delete?" "This removes a note." {title := "Delete",message := 3,destructive := true} (some 2)
      |>.id "alert" |>.transition .opacity)) |>.animation (.linear 1000000000) (value := s.1))

/-- The entrance takes a second. A press in it does not count, and the rest begins when it is over. The last press comes when
the button has the focus. -/
private def entrance (fonts : LayoutFonts .default) : Option (List (List Nat)) := do
  let cfg := config fonts ⟨480,320⟩
  let step := fun s i => (Runtime.step asking s i).1
  let opened := step (Runtime.start asking cfg).1 (.retry [{message := 0}])
  let root ← opened.host.route.root
  let t ← (Focus.nodes root).find? (·.source.handlers.onTap == some 3)
  let at_ : Point := ⟨t.visibleFrame.x0+2,t.visibleFrame.y0+2⟩
  let send := fun s action => step s (.native (.pointer {action,position := at_}))
  let entered := send opened .enter
  let second := 1000000000
  let delay := Limits.default.secureDelay
  return [(second/2+delay,false),(second+delay-1,false),(second+delay,false),(second+delay,true)].map fun (time,tab) => Id.run do
    let mut s := entered
    -- The frames of the entrance, and then none before the press.
    for i in [1:11] do
      if i*(second/10) < time then s := step s (.clock (i*(second/10)))
    s := step s (.clock time)
    if tab then
      for _ in [:5] do
        if s.host.route.focus != some t.id then
          for down in [true,false] do s := step s (.native (.key {logical := .tab,down,physical := 12}))
      -- It draws its focus ring now.
      if s.host.route.focus != some t.id then return []
    return (send (send s (.down 1)) (.up 1)).model.2

/-- Which of these texts block a button that stands before and after them with this room, beside and below each other. -/
private def touching (fonts : LayoutFonts .default) (font : Font) (room : Nat) : List String :=
  ["j","_","|","Å","Ế","Wfg"].filter fun text => [false,true].any fun down =>
    let row : ViewM Nat PUnit := do (Text text).font font; Button "Pay" 1; (Text text).font font
    let v : View Nat := if down then VStack row (spacing := .ofPx room) else HStack row (spacing := .ofPx room)
    let p : Program Unit Nat Empty Unit := {init := ((),[]),scene := fun _ => Window "Room" v,update := fun _ s => (s,[])}
    (shown (Runtime.start p (config fonts ⟨200,200⟩)).1).all fun all => !(all.length == 1 && all.all (·.2))

/-- Check actual presented control geometry, routing and the host classifier. -/
def suite : Suite where
  name := "widgets.modal"
  run := do
    let .ok face := Face.parse .default Driver.FontAsset.interRegular.bytes
      | return ← expect "modal font" false
    let .ok root := place (LayoutFonts.single face) | return ← expect "modal layout" false
    let a ← expect "repair, denied focus, Tab, Enter and restoration" (keys root)
    let b ← expect "default button requires dwell despite unrelated custom policy" (secure root)
    let fonts := LayoutFonts.single face
    let got := entrance fonts
    let c ← expect s!"an alert that fades in waits, and then its button works ({got})" (got == some [[],[],[3],[3]])
    let mut bad := a+b+c
    -- `docs/safety.md` names this distance.
    for font in [Font.body,.title,.headline,.caption] do
      let near := touching fonts font 0
      let far := touching fonts font 8
      bad := bad + (← expect s!"ink blocks a button that it touches ({near}), and not from 8 pixels away ({far})"
        (near.contains "Ế" && !near.contains "Wfg" && far.isEmpty))
    bad := bad + (← free "the alert" 3 (App.simple () (fun _ => ConfirmationDialog ⟨480,320⟩ (Button "Base" id) "k" "Delete?"
      "This removes a note." {title := "Delete",message := id} id) "Alert") fonts ⟨480,320⟩ ["Base"])
    bad := bad + (← free "the greeting" 1 Hello.program fonts ⟨300,196⟩)
    bad := bad + (← free "the login" 1 (Login.program "ada" fun _ => .refused) fonts ⟨400,300⟩)
    bad := bad + (← free "the gallery" 10 Tests.Apps.Gallery.program fonts
      ⟨.ofPx Tests.Apps.Gallery.width,.ofPx Tests.Apps.Gallery.height⟩)
    bad := bad + (← free "the notes" 3 Tests.Scenes.Notes.program fonts Tests.Scenes.Notes.size)
    bad := bad + (← free "the editor" 1 Tests.Scenes.Editor.program fonts Tests.Scenes.Editor.size)
    bad := bad + (← free "the emulator" 0 NesShell.program fonts ⟨256,240⟩)
    let .ok pdf := PdfShell.program fonts | return ← expect "the reader starts" false
    bad := bad + (← free "the reader" 3 pdf fonts PdfShell.opening)
    let .ok sound := SoundBoard.program | return ← expect "the sound board starts" false
    bad := bad + (← free "the sound board" 8 sound fonts SoundBoard.size)
    return bad

end Tests.Widgets.Modal

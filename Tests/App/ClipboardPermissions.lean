import LeanGtk.App.ClipboardPermissions
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Clipboard permission bindings (Plan.md §4.11 C-1, C-5, review/PLAN.md §2a) -/

namespace Tests.App.ClipboardPermissions
open LeanGtk LeanGtk.Clipboard.Permissions

private def lim := Limits.default
private abbrev Win := Route.State Nat lim
private abbrev Host := State Nat lim
private def address : Target := ⟨⟨.main,1⟩,.clipboard,3⟩
private def configured : Host := State.initial (some ⟨address,41,String.length⟩)

private def context : Option Context := do
  let scene : Scene Nat := Window "Paste" (Text "data")
  let ws ← (scene.checked lim).toOption
  return {
    roster := WindowRoster.advance WindowRoster.empty ws, target := address,
    policy := ⟨[.clipboardRead,.fieldPaste,.clipboardWrite]⟩, reads := .application,now := 10}

private def chord (c : Char) (held : Bool := false) : KeyEvent :=
  {physical := 22, logical := .character c, down := true, modifiers.control := true, «repeat» := held}

private def legacy (ctx : Context) : Bool := Id.run do
  let event : Event := ⟨.key (chord 'z'),false⟩
  let (ledger,some token) := Activation.State.initial.observe event | return false
  let read : Commands.Request Nat Unit := .clipboardRead String.length
  let .ok (some (.paste k)) := project .legacy lim ledger read | return false
  let .ok text := Clipboard.decode lim (Utf8.encode "fixture") | return false
  return ledger.accepts lim token && k text == 7 &&
    [.deny,.fields,.application].all (fun mode =>
      !(project (.restricted mode) lim ledger read).isOk) &&
    (configured.copy ctx ledger read).isNone &&
    (configured.native ctx {} (Route.State.empty : Win) event.raw).2.isNone &&
    !pastePress ⟨.key (chord 'v'),true⟩ false && !pastePress ⟨.key (chord 'v'),true⟩ true

private def application (ctx : Context) : Bool := Id.run do
  let paste := RawEvent.key (chord 'v')
  let (out,some (s,c)) := configured.native ctx {} (Route.State.empty : Win) paste | return false
  let deadline := ctx.now + lim.activationWindow
  let scene : Scene Nat := Window "Paste" (Text "data")
  let .ok ws := scene.checked lim | return false
  let closed := WindowRoster.advance ctx.roster ws {close := [address.window]}
  let reopened := WindowRoster.advance closed ws {reopen := [.main]}
  let some replacement := reopened.owner? .main | return false
  let wrong := {address with window := replacement}
  let other := {address with channel := .primary}
  let moved := {address with endpoint := 4}
  let bare : Host := State.initial none
  let check := fun x => s.check ctx out.state x
  return check c && decide (c.operation = .application 41) &&
    replacement != address.window && reopened.live replacement &&
    !s.check {ctx with roster := reopened} out.state c &&
    !s.check {ctx with roster := reopened,target := wrong} out.state {c with target := wrong} &&
    (configured.native {ctx with target := moved} {} (Route.State.empty : Win) paste).2.isNone &&
    !bare.check ctx out.state c && (bare.native ctx {} (Route.State.empty : Win) paste).2.isNone &&
    (configured.native {ctx with reads := .deny} {} (Route.State.empty : Win) paste).2.isNone &&
    (configured.native {ctx with reads := .fields} {} (Route.State.empty : Win) paste).2.isNone &&
    (configured.native {ctx with policy := {}} {} (Route.State.empty : Win) paste).2.isNone &&
    (configured.native ctx {} (Route.State.empty : Win) (.key (chord 'v' true))).2.isNone &&
    (s.native ctx {} (Route.State.empty : Win) paste).2.isNone &&
    !check {c with serial := c.serial+1} && !check {c with operation := .application 42} &&
    !check {c with operation := .field ⟨41,⟨default,1⟩⟩} &&
    !s.check {ctx with policy := {}} out.state c &&
    !s.check {ctx with reads := .fields} out.state c &&
    !s.check {ctx with roster := WindowRoster.empty} out.state c &&
    s.check {ctx with now := deadline} out.state c && !s.check {ctx with now := deadline+1} out.state c &&
    [wrong,other,moved].all fun target =>
      !s.check {ctx with target} out.state {c with target} && !s.check {ctx with target} out.state c

private def write (ctx : Context) : Bool := Id.run do
  let (ledger,some t) := Activation.State.initial.choose .key | return false
  let (ledger,some u) := ledger.choose .key | return false
  let request : Commands.Request Nat Unit := .privileged t (.clipboardWrite "aé")
  let some (s,c) := configured.copy ctx ledger request | return false
  let win : Win := {(Route.State.empty : Win) with activation := ledger}
  let target := {address with endpoint := address.endpoint+1}
  return decide (c.operation = .write t (Utf8.encode "aé")) && s.check ctx win c &&
    s.check {ctx with now := lim.activationWindow} win c &&
    !s.check {ctx with now := lim.activationWindow+1} win c &&
    !s.check ctx win {c with operation := .write t (Utf8.encode "aè")} &&
    !s.check ctx win {c with operation := .write u (Utf8.encode "aé")} &&
    !s.check ctx win {c with operation := .application 41} &&
    !s.check {ctx with target} win {c with target} && !s.check ctx (Route.State.empty : Win) c &&
    (configured.copy {ctx with policy := {}} ledger request).isNone &&
    (configured.copy {ctx with now := lim.activationWindow+1} ledger request).isNone &&
    (configured.copy ctx Activation.State.initial request).isNone

private def field : Win :=
  let node : Node Nat := {kind := .textField, handlers.onChange := some String.length}
  let tree : LaidOut Nat lim := {
    source := build node,env := {},style := {},origin := ⟨0,0⟩,
    box := {size := ⟨100,20⟩}, paragraph := none,textOrigin := ⟨0,0⟩,clip := none,children := #[]}
  let presented := Route.present {} (Route.State.empty : Win) 0 tree
  (Route.native {} presented.state 1 (.key {physical := 1,logical := .tab,down := true})).state

private def tickets (ctx : Context) : Bool := Id.run do
  let only := {ctx with reads := Reads.fields,policy := ⟨[.fieldPaste]⟩}
  let paste := RawEvent.key (chord 'v')
  let (out,some (s,c)) := configured.native only {} field paste | return false
  let some p := out.state.pasting | return false
  let composing := (Route.native {} field 2 (.text (.preedit "x" 1))).state
  let check := fun x => s.check only out.state x
  return check c && decide (c.operation = .field p) &&
    !check {c with operation := .field {p with ticket := p.ticket+1}} &&
    !check {c with operation := .field {p with owner.birth := p.owner.birth+1}} &&
    !check {c with operation := .application p.ticket} &&
    !s.check only {out.state with pasting := none} c &&
    !s.check only {out.state with focus := none} c &&
    (configured.native {ctx with reads := .deny} {} field paste).2.isNone &&
    (configured.native ctx {} composing paste).2.isNone &&
    (configured.native only {} field (.key (chord 'v' true))).2.isSome

private def lifecycle (ctx : Context) : Bool := Id.run do
  let paste := RawEvent.key (chord 'v')
  let (out,some (s,c)) := configured.native ctx {} (Route.State.empty : Win) paste | return false
  let route := out.state
  let endTime := ctx.now + lim.activationWindow
  let exactTime := {ctx with now := endTime}
  let expired := {ctx with now := endTime+1}
  let closed := {ctx with roster := WindowRoster.empty}
  let denied := {ctx with reads := Reads.deny}
  let (waiting,.stalled) := s.handoff ctx route c (.start false) | return false
  let (waiting,.stalled) := waiting.handoff ctx route c (.start false) | return false
  let (expiredSlot,.retired) := waiting.handoff expired route c (.start true) | return false
  let (started,.submit sent) := waiting.handoff exactTime route c (.start true) | return false
  let (started,.ignored) := started.handoff exactTime route c (.start true) | return false
  let (started,.ignored) := started.handoff exactTime route c (.resume 2) | return false
  let (busy,.continue id 1) := started.handoff exactTime route c (.resume 1) | return false
  let (busy,.ignored) := busy.handoff exactTime route c (.resume 1) | return false
  let (busy,.ignored) := busy.handoff exactTime route {c with serial := c.serial+1} (.resume 2)
    | return false
  let (busy,.continue id' 2) := busy.handoff exactTime route c (.resume 2) | return false
  let (stopped,.retired) := busy.handoff denied route c (.resume 3) | return false
  let refused := busy.refuse id
  let (_,some (reserved,newer)) := refused.native exactTime {} (Route.State.empty : Win) paste
    | return false
  let stale := (reserved.refuse id).refuse id
  let (stale,.ignored) := stale.handoff exactTime route c (.start true) | return false
  let (active,.submit next) := stale.handoff exactTime route newer (.start true) | return false
  return decide (sent = c) && id == c.serial && id' == id &&
    waiting.position id == some 0 && started.position id == some 1 && busy.position id == some 3 &&
    expiredSlot.position id == none && !expiredSlot.check exactTime route c &&
    stopped.position id == none && !stopped.check exactTime route c &&
    ((waiting.refuse id).position id).isNone && refused.position id == none &&
    decide (next = newer) && newer.serial > id && active.position newer.serial == some 1 &&
    ((active.refuse id).position newer.serial == some 1) &&
    (active.native exactTime {} (Route.State.empty : Win) paste).2.isNone &&
    [expired,closed,denied].all fun later =>
      (waiting.refresh later route).position id == none &&
      (busy.refresh later route).position id == none &&
      (busy.handoff later route c (.resume 3)).1.position id == none

private def transfer (ctx : Context) : Bool := Id.run do
  let (ledger,some token) := Activation.State.initial.choose .key | return false
  let request : Commands.Request Nat Unit := .privileged token (.clipboardWrite "aé")
  let some (s,c) := configured.copy ctx ledger request | return false
  let win : Win := {(Route.State.empty : Win) with activation := ledger}
  let (waiting,.stalled) := s.handoff ctx win c (.start false) | return false
  let changed := {c with operation := Operation.write token (Utf8.encode "aè")}
  let (waiting,.ignored) := waiting.handoff ctx win changed (.start true) | return false
  let (sent,.submit actual) := waiting.handoff ctx win c (.start true) | return false
  let (sent,.ignored) := sent.handoff ctx win changed (.resume 1) | return false
  let (_, .continue id 1) := sent.handoff ctx win c (.resume 1) | return false
  let (out,some (reserved,ticket)) := configured.native ctx {} field (.key (chord 'v'))
    | return false
  let (waiting,.stalled) := reserved.handoff ctx out.state ticket (.start false) | return false
  let (lost,.retired) := waiting.handoff ctx {out.state with focus := none} ticket (.start true)
    | return false
  let (held,.submit t) := waiting.handoff ctx out.state ticket (.start true) | return false
  return id == c.serial && decide (actual = c) && decide (ticket = t) &&
    lost.position ticket.serial == none && held.position ticket.serial == some 1 &&
    (held.refresh ctx {out.state with pasting := none}).position ticket.serial == none

/-- Binding, handoff, continuations and cleanup in the host protocol. -/
def suite : Suite where
  name := "app.clipboardPermissions"
  run := do
    let some ctx := context | return ← expect "live roster" false
    let a ← expect "legacy only and recent unrelated gesture" (legacy ctx)
    let b ← expect "application callback, scope, generation and exact deadline" (application ctx)
    let c ← expect "copy payload, token, endpoint and original deadline" (write ctx)
    let d ← expect "field tickets, focused lifetime, composition and field repeats" (tickets ctx)
    let e ← expect "atomic handoff, retry, replay and stale retirement" (lifecycle ctx)
    let f ← expect "exact copy and field handoff after a stall" (transfer ctx)
    return a+b+c+d+e+f

end Tests.App.ClipboardPermissions

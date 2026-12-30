import LeanGtk.App.Windows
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

private def refused (s : Host) (ctx : Context) (route : Win) (id : Nat) (term : Terminal) :
    Bool := Id.run do
  let (next,.refused) := s.complete ctx route id term | return false
  let (_,.ignored) := next.complete ctx route id (.received (Utf8.encode "again")) | return false
  return next.position id == none

private def callback (ctx : Context) : Bool := Id.run do
  let gesture := RawEvent.key (chord 'v')
  let (out,some (reserved,c)) := configured.native ctx {} (Route.State.empty : Win) gesture
    | return false
  let payload := Terminal.received (Utf8.encode "aé")
  let route := out.state
  let scene : Scene Nat := Window "Paste" (Text "data")
  let .ok ws := scene.checked lim | return false
  let closed := WindowRoster.advance ctx.roster ws {close := [address.window]}
  let reopened := WindowRoster.advance closed ws {reopen := [.main]}
  let some replacement := reopened.owner? .main | return false
  let (active,.submit _) := reserved.handoff ctx route c (.start true) | return false
  let (active,.continue _ 1) := active.handoff ctx route c (.resume 1) | return false
  let deadline := ctx.now + lim.activationWindow
  let (cleared,.message 2) := active.complete {ctx with now := deadline} route c.serial payload
    | return false
  let (_,.ignored) := cleared.complete ctx route c.serial payload | return false
  let (out,some (newer,d)) := cleared.native {ctx with now := deadline} {} (Route.State.empty : Win) gesture
    | return false
  let (current,.submit _) := newer.handoff {ctx with now := deadline} out.state d (.start true)
    | return false
  let (current,.ignored) := current.complete ctx route c.serial payload | return false
  let (current,.ignored) := current.complete ctx route c.serial .failed | return false
  let (done,.message 3) := current.complete {ctx with now := deadline} out.state d.serial
    (.received (Utf8.encode "new")) | return false
  return cleared.position c.serial == none && d.serial > c.serial && done.position d.serial == none &&
    refused reserved ctx route c.serial payload && refused active ctx field c.serial payload &&
    refused active {ctx with now := deadline+1} route c.serial payload &&
    refused active {ctx with target.channel := .primary} route c.serial payload &&
    refused active {ctx with target.endpoint := 4} route c.serial payload &&
    refused active {ctx with roster := WindowRoster.empty} route c.serial payload &&
    replacement != address.window && reopened.live replacement &&
    refused active {ctx with roster := reopened,target.window := replacement} route c.serial payload &&
    refused active {ctx with reads := .fields} route c.serial payload &&
    refused active {ctx with policy := {}} route c.serial payload &&
    refused active ctx route c.serial .failed && refused active ctx route c.serial .written &&
    refused active ctx route c.serial (.received ⟨#[0xc0,0x80]⟩)

private def fieldReply (ctx : Context) : Bool := Id.run do
  let only := {ctx with reads := Reads.fields,policy := ⟨[.fieldPaste]⟩}
  let (out,some (reserved,c)) := configured.native only {} field (.key (chord 'v')) | return false
  let route := out.state
  let some p := route.pasting | return false
  let (active,.submit _) := reserved.handoff only route c (.start true) | return false
  let term := Terminal.received (Utf8.encode "aé")
  let (done,.paste ticket payload) := active.complete only route c.serial term | return false
  let (_,.ignored) := done.complete only route c.serial term | return false
  let edited := Route.pasted {} route ticket.ticket payload.text
  let some f := edited.state.liveField | return false
  let composing := (Route.native {} route ctx.now (.text (.preedit "x" 1))).state
  let some pre := composing.liveField | return false
  return ticket == p && payload.text == "aé" && f.text.buffer.text == "aé" &&
    edited.state.pasting.isNone && done.position c.serial == none && pre.text.composing &&
    refused active only {composing with pasting := some p} c.serial term &&
    refused active only {route with focus := none} c.serial term &&
    refused active only {route with pasting := some {p with ticket := p.ticket+1}} c.serial term &&
    refused active only {route with pasting := some {p with owner.birth := p.owner.birth+1}} c.serial term &&
    refused active only route c.serial (.received ⟨#[0xff]⟩) &&
    refused active {only with reads := .deny} route c.serial term &&
    refused active {only with policy := ⟨[.clipboardRead]⟩} route c.serial term

private def writeReply (ctx : Context) : Bool := Id.run do
  let (ledger,some token) := Activation.State.initial.choose .key | return false
  let req : Commands.Request Nat Unit := .privileged token (.clipboardWrite "copy")
  let some (reserved,c) := configured.copy ctx ledger req | return false
  let route : Win := {(Route.State.empty : Win) with activation := ledger}
  let (active,.submit _) := reserved.handoff ctx route c (.start true) | return false
  let (done,.written) := active.complete ctx route c.serial .written | return false
  return done.position c.serial == none && refused active ctx route c.serial .failed &&
    refused active ctx route c.serial (.received (Utf8.encode "read")) &&
    refused active ctx Route.State.empty c.serial .written

private def bounded (ctx : Context) : Bool := Id.run do
  let small := {lim with clipboard := 2}
  let initial : State Nat small := State.initial (some ⟨address,41,String.length⟩)
  let route : Route.State Nat small := Route.State.empty
  let (out,some (reserved,c)) := initial.native ctx {} route (.key (chord 'v')) | return false
  let (active,.submit _) := reserved.handoff ctx out.state c (.start true) | return false
  let (_,.message 1) := active.complete ctx out.state c.serial (.received (Utf8.encode "é"))
    | return false
  let (done,.refused) := active.complete ctx out.state c.serial (.received (Utf8.encode "é!"))
    | return false
  return done.position c.serial == none

private def program : Program String String Empty Unit where
  init := ("",[])
  update value _ := (value,[])
  scene value := Window "Edit" (TextField "Field" ⟨value,id⟩)

private def config (font : Face lim) : Runtime.Config String lim :=
  {context := {fonts := .single font,constraints := .tight ⟨240,160⟩}
   target := {w := 240,h := 160}}

private def runtimeField (ctx : Context) (font : Face lim) : Bool := Id.run do
  let start := (Runtime.start program (config font)).1
  let before := (Runtime.step program start (.native (.key {physical := 1,logical := .tab,down := true}))).1
  let s : State String lim := State.initial none
  let ctx := {ctx with now := before.host.clock.now}
  let ((rt,out),some (reserved,c)) := s.stepNative ctx .ordinary program before (.key (chord 'v'))
    | return false
  let [r] := out.records | return false
  let .fieldPaste first := r.request | return false
  let some (pending,selected) := reserved.receipt ctx rt r | return false
  let expired := {rt with host.clock.now := ctx.now + lim.activationWindow+1}
  let (_, .retired) := pending.handoffInput ctx expired selected (.start true) | return false
  let (active,.submit _) := pending.handoffInput ctx rt selected (.start true)
    | return false
  let ((waiting,quiet),none) := active.stepNative ctx .ordinary program rt (.key (chord 'v' true))
    | return false
  let term := Terminal.received (Utf8.encode "ab")
  let (released,.paste ticket payload,some incoming) := active.completeInput ctx program waiting c.serial term
    | return false
  let input := HostInput.pasted (μ := String) (ρ := Unit) ticket.ticket payload.text
  let w := Runtime.update .ordinary program waiting incoming [] input
  let next := (Runtime.finish incoming w (Runtime.publish .ordinary program incoming w)).1
  let ((rt',out'),some (fresh,second)) := released.stepNative ctx .ordinary program next
    (.key (chord 'v' true)) | return false
  let [r'] := out'.records | return false
  let .fieldPaste later := r'.request | return false
  let some (chosen,c') := fresh.receipt ctx rt' r' | return false
  let (again,.submit _) := chosen.handoffInput ctx rt' c' (.start true) | return false
  let (again,.ignored,none) := again.completeInput ctx program rt' c.serial term | return false
  let (_, .paste _ _,some last) := again.completeInput ctx program rt' second.serial term | return false
  let some editor := last.state.route.liveField | return false
  return quiet.records.isEmpty && first == ticket.ticket && later == first+1 &&
    next.model == "ab" && editor.text.buffer.text == "abab" &&
    selected.serial == c.serial && second.serial > c.serial &&
    (s.receipt ctx rt r).isNone && (reserved.receipt ctx rt (.paste (ε := Empty) (first+1))).isNone &&
    (active.receipt ctx rt r).isNone && (fresh.receipt ctx rt' r).isNone &&
    (fresh.receipt {ctx with reads := .deny} rt' r').isNone

private def runtimeCommands (ctx : Context) (font : Face lim) : Bool := Id.run do
  let rt := (Runtime.start program (config font)).1
  let (_,some token) := (rt.host.route.activation.tick lim rt.host.clock.now).observe
    ⟨.key (chord 'v'),false⟩ | return false
  let host : State String lim := State.initial (some ⟨address,41,fun text => "registered " ++ text⟩)
  let ((rt,out),some (reserved,c)) := host.stepNative ctx .ordinary program rt (.key (chord 'v'))
    [.clipboardRead (fun text => "command " ++ text)]
    | return false
  let [read] := out.records | return false
  let .clipboardRead _ := read.request | return false
  let .ok (some (.paste k)) := project .legacy lim rt.host.route.activation read.request | return false
  let .ok payload := Clipboard.decode lim (Utf8.encode "app") | return false
  let (active,.submit _) := reserved.handoffInput ctx rt c (.start true) | return false
  let (free,.message value,some incoming) := active.completeInput ctx program rt c.serial
    (.received payload.bytes) | return false
  let [msg] := (Host.drain incoming.state).messages | return false
  let (after,report) := Runtime.step program rt .pump [.clipboardWrite token "copy"]
  let [write] := report.records | return false
  let some (copy,selected) := free.receipt ctx after write | return false
  let (_, .submit sent) := copy.handoffInput ctx after selected (.start true) | return false
  return k payload == "command app" && value == "registered app" && msg == value &&
    decide (sent.operation = .write token (Utf8.encode "copy")) &&
    (host.receipt ctx rt read).isNone && (reserved.receipt ctx rt read).isNone &&
    (free.receipt {ctx with policy := {}} after write).isNone

open Windows.Restricted

private def grants := profile ⟨[.display,.scheduling,.shutdown,.clipboardRead,.clipboardWrite,
  .fieldPaste,.announcement]⟩

private def tab : KeyEvent := {physical := 1, logical := .tab, down := true}
private def focus : Windows.Input String Unit := .native address.window (.key tab)
private def gesture : Windows.Input String Unit := .native address.window (.key (chord 'v'))
private def fields : Scoped.Config String := {reads := .fields,endpoint := address.endpoint}

private def scopedFields (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let p := {program with init := ("",[.clipboardRead id])}
  let .ok (s,out) := Scoped.start profile p (config font) | return false
  let #[(_,⟨.announce "",.denied _⟩)] := out.records | return false
  let .ok (focused,_) := Scoped.step p s focus | return false
  let .ok (denied,report) := Scoped.step p focused gesture | return false
  let some w := denied.machine.state.windows[address.window]? | return false
  let .ok (init,_) := Scoped.start profile p (config font) fields | return false
  let .ok (active,_) := Scoped.step p init focus | return false
  let .ok (first,_) := Scoped.step p active gesture | return false
  let some (owner,⟨_,.fieldPaste ticket⟩) := first.machine.clipboard | return false
  let some c := first.reserved | return false
  let .field q := c.operation | return false
  let .ok (next,busy) := Scoped.step p first gesture | return false
  let some later := next.machine.state.windows[owner]? | return false
  let some (_,⟨_,.fieldPaste kept⟩) := next.machine.clipboard | return false
  return s.machine.serializeClipboard && s.machine.clipboard.isNone && s.reserved.isNone &&
    !out.frames.isEmpty && denied.machine.clipboard.isNone && denied.reserved.isNone &&
    report.refusals == [reason .fieldPaste] && w.host.route.pasting.isNone &&
    owner == address.window && q.ticket == ticket && kept == ticket &&
    decide (c.target = address) && decide (next.reserved = some c) &&
    later.host.route.pasting == some q && busy.refusals == [reason .fieldPaste] &&
    next.machine.pastes.isEmpty && !(Scoped.step p next (.pasted owner ticket "direct")).isOk

private def scopedApp (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let cfg : Scoped.Config String := {reads := .application,endpoint := address.endpoint}
  let .ok (without,_) := Scoped.start profile program (config font) cfg | return false
  let .ok (missing,_) := Scoped.step program without gesture | return false
  let .ok (s,_) := Scoped.start profile program (config font)
    {cfg with recipient := some ⟨address,41,id⟩} | return false
  let .ok (next,_) := Scoped.step program s gesture | return false
  let some (o,⟨.announce "",.clipboardRead _⟩) := next.machine.clipboard | return false
  let some c := next.reserved | return false
  let (prepared,.selected guest) := next.prepare 0 | return false
  let (same,.ignored) := prepared.handoff 0 {guest with operation := .application 42} (.start true)
    | return false
  let (active,.submit sent) := same.handoff 0 c (.start true) | return false
  return decide (sent = c ∧ active.current = some c) && active.position c == some 1 &&
    missing.machine.clipboard.isNone && missing.reserved.isNone && o == address.window &&
    decide (c.target = address) && decide (c.operation = .application 41)

private def scopedBlocked (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let (_,some token) := Activation.State.initial.observe ⟨.key tab,false⟩ | return false
  let p := {program with update := fun _ m =>
    (m,[.clipboardWrite token "a",.clipboardWrite token "b",.announce "tail"])}
  let .ok (s,_) := Scoped.start profile p (config font) fields | return false
  let .ok (focused,_) := Scoped.step p s focus | return false
  let .ok (writing,_) := Scoped.step p focused (.service address.window "go") | return false
  let some (_,⟨_,.privileged _ (.clipboardWrite "a")⟩) := writing.machine.clipboard | return false
  let .ok (deferred,_) := Scoped.step p writing gesture | return false
  let some c := deferred.reserved | return false
  let .field _ := c.operation | return false
  let (waiting,quiet) := Scoped.resume p deferred
  let .ok (expired,refused) := Scoped.step p waiting (.clock (lim.activationWindow+1)) | return false
  let some (_,⟨_,.privileged _ (.clipboardWrite "a")⟩) := expired.machine.clipboard | return false
  let [(_,.clipboardWrite _ "b"),(_,.announce "tail")] := expired.machine.waiting | return false
  let some w := expired.machine.state.windows[address.window]? | return false
  return deferred.blocked && waiting.blocked && decide (waiting.reserved = some c) &&
    quiet.records.isEmpty && expired.reserved.isNone && w.host.route.pasting.isNone &&
    refused.refusals == [reason .fieldPaste]


private def scopedWrites (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let (_,some token) := Activation.State.initial.observe ⟨.key tab,false⟩ | return false
  let p := {program with update := fun _ m =>
    (m,[.clipboardWrite token "a",.clipboardWrite token "b",.announce "tail"])}
  let .ok (s,_) := Scoped.start profile p (config font) fields | return false
  let .ok (focused,_) := Scoped.step p s focus | return false
  let .ok (writing,_) := Scoped.step p focused (.service address.window "go") | return false
  let .ok (waiting,_) := Scoped.step p writing gesture | return false
  let some read := waiting.reserved | return false
  let (expired,.refused) := waiting.prepare (lim.activationWindow+1) | return false
  let [(_,.clipboardWrite _ "b"),(_,.announce "tail")] := expired.machine.waiting | return false
  let (first,.selected copy) := waiting.prepare 0 | return false
  let (stalled,.stalled) := first.handoff 0 copy (.start false) | return false
  let substitute := {copy with operation := .write token (Utf8.encode "b")}
  let (same,.ignored) := stalled.handoff 0 substitute (.start true) | return false
  let (same,.ignored) := same.handoff 0 read (.start true) | return false
  let (kept,.selected retry) := (same.retire (Scoped.identity read)).prepare 1 | return false
  let (active,.submit sent) := kept.handoff 1 retry (.start true) | return false
  let (active,.ignored) := active.handoff 1 retry (.start true) | return false
  let (active,.continue _ 1) := active.handoff 1 retry (.resume 1) | return false
  let (active,.ignored) := active.handoff 1 retry (.resume 1) | return false
  let free := active.retire (Scoped.identity sent)
  let [(_,.clipboardWrite _ "b"),(_,.announce "tail")] := free.machine.waiting | return false
  let (another,later) := Scoped.resume p free
  let #[(_,⟨.announce "tail",.announce "tail"⟩)] := later.records | return false
  let (second,.selected b) := another.prepare 2 | return false
  let next := second.retire (Scoped.identity sent)
  let (active,.submit nextCopy) := next.handoff 2 b (.start true) | return false
  let (reading,_) := Scoped.resume p (active.retire (Scoped.identity b))
  let (reader,.selected q) := reading.prepare 3 | return false
  let (powered,.submit paste) := (reader.retire (Scoped.identity sent)).handoff 3 q (.start true)
    | return false
  let empty := powered.retire (Scoped.identity paste)
  let some w := empty.machine.state.windows[address.window]? | return false
  return expired.machine.clipboard.isNone && decide (expired.reserved = some read) &&
    decide (retry = copy ∧ sent = copy ∧ copy.operation = .write token (Utf8.encode "a")) &&
    decide (copy.serial = read.serial ∧ Scoped.identity copy ≠ Scoped.identity read) &&
    active.position b == some 1 && decide (nextCopy.operation = .write token (Utf8.encode "b")) &&
    decide (b.serial > copy.serial ∧ q = read ∧ paste = read) && another.machine.waiting.isEmpty &&
    empty.machine.clipboard.isNone && empty.reserved.isNone && w.host.route.pasting.isNone

private def scopedExpiry (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let .ok (s,_) := Scoped.start profile program (config font) fields | return false
  let .ok (focused,_) := Scoped.step program s focus | return false
  let .ok (ready,_) := Scoped.step program focused gesture | return false
  let (bound,.selected c) := ready.prepare 0 | return false
  let (wait,.stalled) := bound.handoff lim.activationWindow c (.start false) | return false
  let forged := {c with target.window.birth := c.target.window.birth+1}
  let (same,.ignored) := wait.handoff lim.activationWindow forged (.start true) | return false
  let (active,.submit sent) := same.handoff lim.activationWindow c (.start true) | return false
  let (dead,.retired) := active.handoff (lim.activationWindow+1) c (.resume 1) | return false
  let (late,.retired) := same.handoff (lim.activationWindow+1) c (.start true) | return false
  let .ok (clock,_) := Scoped.step program late (.clock (lim.activationWindow+1)) | return false
  let .ok (again,_) := Scoped.step program clock gesture | return false
  let (again,.selected fresh) := again.prepare (lim.activationWindow+1) | return false
  let kept := again.retire (Scoped.identity c)
  let (renewed,.submit replay) := kept.handoff (lim.activationWindow+1) fresh (.start true) | return false
  return decide (sent = c ∧ fresh.serial > c.serial ∧ fresh = replay) &&
    active.position c == some 1 && dead.position c == none && dead.machine.clipboard.isNone &&
    late.machine.clipboard.isNone && late.reserved.isNone && renewed.position fresh == some 1

/-- Replies are matched by the typed ID. The write and the deferred read share a serial, so a
completion that compares only the serial fails here, and so does one that takes any reply for
the slot, that forgets the deferred read, or that skips the check at the time of the reply. -/
private def scopedReply (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let (_,some token) := Activation.State.initial.observe ⟨.key tab,false⟩ | return false
  let p := {program with update := fun m _ => if m == "go" then
    ("",[.clipboardWrite token "a",.clipboardWrite token "b",.announce "tail"]) else (m,[])}
  let answer := Terminal.received (Utf8.encode "aé")
  let .ok (s,_) := Scoped.start profile p (config font) fields | return false
  let .ok (focused,_) := Scoped.step p s focus | return false
  let .ok (writing,_) := Scoped.step p focused (.service address.window "go") | return false
  let .ok (waiting,_) := Scoped.step p writing gesture | return false
  let some read := waiting.reserved | return false
  let (bound,.selected copy) := waiting.prepare 0 | return false
  let id := Scoped.identity copy
  let (_,.refused) := bound.complete 0 id .written | return false
  let (sent,.submit _) := bound.handoff 0 copy (.start true) | return false
  let (same,.stale) := sent.complete 0 (Scoped.identity read) .written | return false
  let (same,.stale) := same.complete 0 (.write (copy.serial+1)) .written | return false
  let (_,.refused) := same.complete 0 id answer | return false
  let (_,.refused) := same.complete 0 id .failed | return false
  let (free,.written) := same.complete 0 id .written | return false
  let (free,.stale) := free.complete 0 id .written | return false
  let [(_,.clipboardWrite _ "b"),(_,.announce "tail")] := free.machine.waiting | return false
  let (another,later) := Scoped.resume p free
  let #[(_,⟨.announce "tail",.announce "tail"⟩)] := later.records | return false
  let (second,.selected b) := another.prepare 1 | return false
  let (active,.submit _) := second.handoff 1 b (.start true) | return false
  let (active,.stale) := active.complete 1 id .written | return false
  let (failed,.refused) := active.complete 1 (Scoped.identity b) .failed | return false
  let (reading,_) := Scoped.resume p failed
  let (reader,.selected q) := reading.prepare 2 | return false
  let (early,.refused) := reader.complete 2 (Scoped.identity q) answer | return false
  let (ready,.submit _) := reader.handoff 2 q (.start true) | return false
  let (ready,.stale) := ready.complete 2 id answer | return false
  let paste := Scoped.identity q
  let late := lim.activationWindow+1
  let (dead,.refused) := ready.complete late paste answer | return false
  let (dead,.stale) := dead.complete late paste answer | return false
  let some w := dead.machine.state.windows[address.window]? | return false
  let (bad,.refused) := ready.complete 2 paste (.received ⟨#[0xff]⟩) | return false
  let (done,.delivered) := ready.complete 2 paste answer | return false
  let (done,.busy) := done.complete 2 paste answer | return false
  let (last,_) := Scoped.resume p done
  let (last,.stale) := last.complete 2 paste answer | return false
  return same.position copy == some 1 && decide (free.reserved = some read ∧ q = read) &&
    decide (failed.reserved = some read) && active.position b == some 1 &&
    early.machine.state.model == "" && early.reserved.isNone && early.machine.todo.isEmpty &&
    dead.machine.todo.isEmpty && dead.reserved.isNone && w.host.route.pasting.isNone &&
    bad.machine.todo.isEmpty && bad.reserved.isNone &&
    last.machine.state.model == "aé" && last.machine.clipboard.isNone && last.reserved.isNone

/-- An application reply reaches only the callback that the host registered. -/
private def scopedCallback (font : Face lim) : Bool := Id.run do
  let .ok profile := grants | return false
  let cfg : Scoped.Config String :=
    ⟨.application,address.endpoint,some ⟨address,41,fun text => "registered " ++ text⟩⟩
  let .ok (s,_) := Scoped.start profile program (config font) cfg | return false
  let .ok (next,_) := Scoped.step program s gesture | return false
  let (bound,.selected c) := next.prepare 0 | return false
  let (active,.submit _) := bound.handoff 0 c (.start true) | return false
  let (done,.delivered) := active.complete 0 (Scoped.identity c) (.received (Utf8.encode "text"))
    | return false
  return (Scoped.resume program done).1.machine.state.model == "registered text"

/-- The rest of the pointer on a protected button under scoped budgets, with a grant in between. A press
one nanosecond before `rest` does nothing, and the press at `rest` works (`scoped_secure_press_reachable`).
Dropping the gate from the scoped budget makes the first press work. -/
private def scopedPress (font : Face lim) (rest : Nat) : Bool := Id.run do
  let .ok profile := grants | return false
  let p := {program with scene := fun value => Window "Edit" (HStack (do
    TextField "Field" ⟨value,id⟩ |>.frame (some 100) (some 160)
    Button "Allow" "allowed" |>.frame (some 140) (some 160)) (spacing := 0))}
  let cfg := {config font with host.routing.secure := fun id => id.kind == .button}
  let at_ (now : Nat) (action : PointerAction) : List (Windows.Input String Unit) :=
    [.clock now,.native address.window (.pointer {position := ⟨170,80⟩,action})]
  let .ok (first,_) := Scoped.start profile p cfg fields | return false
  let run := fun (s : Scoped.Session profile String String Empty Unit lim) inputs =>
    inputs.foldlM (init := s) fun s i => do
      let (next,_) ← (Scoped.step p s i).toOption
      return (List.range 4).foldl (fun s _ => (Scoped.resume p s).1) next
  let some asked := run first ([focus,gesture] ++ at_ 0 .enter ++ at_ 0 .move) | return false
  let some early := run asked (at_ (rest-1) (.down 1) ++ at_ (rest-1) (.up 1)) | return false
  let some late := run early (at_ rest (.down 1) ++ at_ rest (.up 1)) | return false
  return asked.reserved.isSome && early.machine.state.model == "" &&
    late.machine.state.model == "allowed"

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
    let g ← expect "registered callback, stale answers and revocation" (callback ctx)
    let h ← expect "live field insertion, ticket, focus and composition" (fieldReply ctx)
    let i ← expect "write acknowledgement and wrong response kind" (writeReply ctx)
    let j ← expect "exact and oversized UTF-8 results" (bounded ctx)
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse lim bytes | return ← expect "runtime font" false
    let k ← expect "runtime field receipt, delivery, repeat and stale ticket" (runtimeField ctx font)
    let l ← expect "runtime app opt-in, issued read and write" (runtimeCommands ctx font)
    let m ← expect "window denied bare and direct reads, competing field" (scopedFields font)
    let n ← expect "window app registration required" (scopedApp font)
    let o ← expect "window deferred read expires behind ordered writes" (scopedBlocked font)
    let p ← expect "ordered writes, deferred field and disjoint IDs" (scopedWrites font)
    let q ← expect "window stall, stale identity, expiry and renewal" (scopedExpiry font)
    let r ← expect "window replies by typed ID, ordered suffix, revocation" (scopedReply font)
    let t ← expect "window application callback" (scopedCallback font)
    let u ← expect "protected press between grants, at the delay and one before"
      (scopedPress font lim.secureDelay && !scopedPress font (lim.secureDelay-1))
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+t+u

end Tests.App.ClipboardPermissions

import LeanGtk.Backend.Portal.Commands
import Tests.Kit.Suite

/-! # Activation at portal request creation (Plan.md §4.11 C-1) -/

namespace Tests.Portal.Commands
open LeanGtk LeanGtk.Portal.Commands

private def lim := {Limits.default with activationWindow := 5}
private def peer : Peer := {owner := ":1.8",caller := ":1.4",handleToken := "test_7",parent := "x11:ab"}
private def click : Event := {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}
private def start := Activation.State.initial.tick lim 10
private def web := "https://example.org/demo"
private def note : NotificationRequest := ⟨"build","Ready","Line 1\nLine 2",.high⟩
private def operations : List Privileged := [.openURI web,.notify note,.removeNotification "build"]
private abbrev Receipt := LeanGtk.Commands.Receipt Nat String

private def batch (ledger : Activation.State) (cmds : List (Cmd Nat String)) :=
  LeanGtk.Commands.run ledger Lifecycle.empty ({} : LeanGtk.Commands.State Nat lim) cmds

private def prepared : Option Unit := do
  let (a,some token) := start.observe click | none
  let issued := batch a (operations.map (Cmd.guarded token))
  let [uri,add,remove] := issued.records | none
  guard (issued.errors.isEmpty && issued.effects.isEmpty && issued.records.all (handles ·.request))
  let boundary := a.tick lim 15
  let link ← (prepare lim boundary peer uri).toOption
  let .uri req := link.payload | none
  let [.atom (.string parent),.atom (.string target),_] := req.call.body | none
  guard (link.token == token && req.call.member == "OpenURI" && req.call.destination == peer.owner &&
    parent == peer.parent && target == web && req.handle.endsWith "/1_4/test_7")
  let .notification call := (← (prepare lim boundary peer add).toOption).payload | none
  let [.atom (.string "build"),.dict [
    (.string "title",.variant "s" (.atom (.string "Ready"))),
    (.string "body",.variant "s" (.atom (.string "Line 1\nLine 2"))),
    (.string "priority",.variant "s" (.atom (.string "high")))]] := call.body | none
  guard (call.member == "AddNotification" && call.destination == peer.owner)
  let .notification removed := (← (prepare lim boundary peer remove).toOption).payload | none
  let [.atom (.string "build")] := removed.body | none
  guard (removed.member == "RemoveNotification" && removed.destination == peer.owner)

private def rejected : Option Unit := do
  let (a,some token) := start.observe click | none
  let (both,some other) := a.observe click | none
  let (_,some unknown) := (start.reserve 100).observe click | none
  let late := (a.tick lim 16).tick lim 10
  let synthetic := (start.observe {click with synthetic := true}).1
  for op in operations do
    let command : Cmd Nat String := .guarded token op
    let [receipt] := (batch a [command]).records | none
    let forged : Receipt := ⟨.guarded unknown op,.privileged unknown op⟩
    let switched : Receipt := ⟨command,.privileged other op⟩
    let refusal : Receipt := ⟨command,.denied Cmd.denied⟩
    guard (!(prepare lim both peer forged).isOk && !(prepare lim both peer switched).isOk &&
      !(prepare lim both peer refusal).isOk && !(prepare lim late peer receipt).isOk &&
      !(prepare lim synthetic peer receipt).isOk && !(prepare lim start peer receipt).isOk)
    let denied := batch late [command]
    guard (denied.guarded.isEmpty && denied.errors.length == 1)
  let invalid : List Receipt := [
    ⟨.app "notify",.privileged token (.notify note)⟩,
    ⟨.notify token note,.privileged token (.notify {note with priority := .urgent})⟩,
    ⟨.notify token note,.privileged token (.removeNotification note.id)⟩,
    ⟨.openURI token web,.privileged token (.openURI "https://other.org")⟩]
  guard (invalid.all fun r => !(prepare lim a peer r).isOk)

private def invalidPayload : Option Unit := do
  let (a,some token) := start.observe click | none
  let invalid := batch a [.openURI token "file:///example",.notify token {note with title := ""},
    .removeNotification token ""]
  guard (invalid.guarded.length == 3 &&
    invalid.records.all fun r => !(prepare lim a peer r).isOk)
  let others := batch a [.announce "read aloud",.startDrag token "text",.clipboardWrite token "clip"]
  guard (others.records.all fun r => !handles r.request && !(prepare lim a peer r).isOk)
  let [r] := (batch a [.notify token note]).records | none
  guard (!(prepare lim a {peer with owner := "org.example.Fake"} r).isOk &&
    !(prepare {lim with paragraphBytes := 2} a peer r).isOk)

private def retry : Option Unit := do
  let (a,some token) := start.observe click | none
  let limits := {lim with eventQueue := 1}
  let cmds : List (Cmd Nat String) := [.after 3 1,.after 4 2,.notify token note]
  let out := LeanGtk.Commands.run a Lifecycle.empty ({} : LeanGtk.Commands.State Nat limits) cmds
  let [.after 4 2,.notify ..] := out.retry | none
  let (_,timers) ← out.state.timers.fire 16
  let late := a.tick limits 16
  let retried := LeanGtk.Commands.run late Lifecycle.empty {out.state with timers} out.retry
  let [_,r] := retried.records | none
  let .denied _ := r.request | none
  guard (retried.guarded.isEmpty && !handles r.request && !(prepare limits late peer r).isOk)

/-- Check the actual decision and call on both sides of the authorization deadline. -/
def suite : Suite where
  name := "portal.commands"
  run := do
    let a ← expect "inclusive activation deadline and exact portal calls" prepared.isSome
    let b ← expect "expired, synthetic, unknown and mismatched authority" rejected.isSome
    let c ← expect "portal validation and unrelated channels" invalidPayload.isSome
    let d ← expect "stale command retried after timer backpressure" retry.isSome
    return a+b+c+d

end Tests.Portal.Commands

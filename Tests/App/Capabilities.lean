import LeanGtk.App.Capabilities
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Application request classes (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1a)

The policy checks here are pure. The legacy runtime still accepts a read. Its
serialized slot supplies a real request to check before backend submission.
-/

namespace Tests.App.Capabilities
open LeanGtk

private abbrev Command := Cmd Nat Nat
private abbrev Receipt := Commands.Receipt Nat Nat
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def reopened : WindowRoster.Owner := ⟨.main,2⟩
private def read : Command := .clipboardRead String.length

private def refused (policy : Capability.Policy) (c : Capability) : Bool :=
  match policy.check c with
  | .error reason => reason == c
  | .ok () => false

/-- Check producer and runtime decision against the same independent class table. -/
private def commands : Bool := Id.run do
  let (ledger,some t) := Activation.State.initial.choose .key | return false
  let cases : List (Command × Capability) :=
    [(.app 1,.appEffect), (.task ⟨fun _ => 2⟩,.task), (.after 10 3,.scheduling),
     (read,.clipboardRead), (.clipboardWrite t "copy",.clipboardWrite),
     (.openURI t "https://example.org",.openURI),
     (.notify t {id := "id",title := "Title"},.notification),
     (.removeNotification t "id",.notification),
     (.openDialog t {id := 4,mode := .openFile},.dialog), (.startDrag t "drag",.dragDrop),
     (.focus default,.display), (.scrollTo default 10,.display), (.announce "text",.announcement),
     (.closeWindow,.shutdown), (.quit,.shutdown)]
  let issued := Commands.run ledger Lifecycle.empty (lim := Limits.default) {} (cases.map Prod.fst)
  let classes := cases.map Prod.snd
  return issued.retry.isEmpty && cases.map (Capability.command ·.1) == classes &&
    issued.records.map Capability.receipt == classes.map some &&
    (.fieldPaste :: classes).all fun c =>
      refused {} c && ((⟨[c]⟩ : Capability.Policy).check c).isOk

private def slots : Bool :=
  let paste : Receipt := .paste 7
  let denied : Receipt := ⟨read,.denied Cmd.denied⟩
  let fieldOnly : Capability.Policy := ⟨[.fieldPaste]⟩
  Capability.command paste.command == .announcement &&
    Capability.slot (μ := Nat) (ε := Nat) none == none &&
    Capability.slot (some (owner,paste)) == some (owner,some .fieldPaste) &&
    Capability.slot (some (reopened,denied)) == some (reopened,none) &&
    (fieldOnly.check .fieldPaste).isOk && refused fieldOnly .clipboardRead &&
    refused fieldOnly .clipboardWrite

private def batches : Bool :=
  let paste : Receipt := .paste 9
  let denied : Receipt := ⟨read,.denied Cmd.denied⟩
  let h := Capability.host {
    records := [paste,denied], retryCommands := [read,.quit], effects := #[(1,4)], cancelTasks := [2],
    frame := true, exit := some 0 }
  let w := Capability.windows {
    records := #[(owner,paste),(reopened,denied)],
    removed := [owner], cancelTasks := #[(owner,2)], plan := ⟨false,some 42⟩, exit := some 0 }
  h.decisions == [((),some .fieldPaste),((),none)] && h.deferred == [.clipboardRead,.shutdown] &&
    h.channels == [.appEffect,.task,.scheduling,.shutdown] &&
    w.decisions == [(owner,some .fieldPaste),(reopened,none)] && w.deferred.isEmpty &&
    w.channels == [.display,.task,.scheduling,.shutdown]

private def startup (cfg : Runtime.Config Nat Limits.default) : Bool := Id.run do
  let p : Program Unit Nat Nat Unit := {
    init := ((),[read]), update := fun _ s => (s,[]), scene := fun _ => Window "Test" (Text "Hello") }
  let (_,single) := Runtime.startWith .ordinary p cfg
  let .ok (m,out) := Windows.start p cfg .ordinary true | return false
  let #[frame] := out.frames | return false
  let some (who,some c) := Capability.slot m.clipboard | return false
  let policy : Capability.Policy := ⟨[.display]⟩
  return single.published && !single.present.isEmpty &&
    (Capability.host single).decisions == [((),some .clipboardRead)] &&
    (Capability.host single).channels.contains .display &&
    out.failures.isEmpty && frame.owner == owner && !frame.present.isEmpty &&
    (Capability.windows out).decisions.isEmpty && (Capability.windows out).channels.contains .display &&
    who == owner && c == .clipboardRead && refused policy c && (policy.check .display).isOk

/-- Producer, decision, slot and frame coverage for the capability inventory. -/
def suite : Suite where
  name := "app.capabilities"
  run := do
    let a ← expect "every command and issued request has the intended class" commands
    let b ← expect "paste, refusal and empty slot remain distinct" slots
    let c ← expect "batch channels, retry order and window generations" batches
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse Limits.default bytes | return ← expect "capability font" false
    let d ← expect "a display-only policy accepts rendering and refuses the startup read"
      (startup {context := {fonts := .single face,constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}})
    return a+b+c+d

end Tests.App.Capabilities

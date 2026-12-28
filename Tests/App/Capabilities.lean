import LeanGtk.App.Hello
import LeanGtk.App.Capabilities
import LeanGtk.Backend.PlatformCapabilities
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Application request classes (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1a–c)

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

open Windows.Restricted

private def infrastructure : List Capability := [.display,.scheduling,.shutdown]

private def mandatory : Bool :=
  (profile ⟨infrastructure⟩).isOk && !(profile {}).isOk &&
    infrastructure.all fun c => !(profile ⟨infrastructure.erase c⟩).isOk

private def platforms : Bool :=
  let others : List PlatformCapability.Target :=
    [.macX11,.linuxWayland,.appKit,.win32,.embedded,.headless,.unsupported]
  let channel : Driver.XHost.Channel Unit Nat Nat := .display
  let defaults := PlatformCapability.linuxX11 {} channel
  let explicit := PlatformCapability.linuxX11
    {display := some ":1",authority := some "",sharedMemory := false} channel
  (PlatformCapability.checkHelloTarget .linuxX11).isOk &&
    (others.all fun t => match PlatformCapability.checkHelloTarget t with
      | .error target => target == t
      | .ok () => false) &&
    [.startup,.displaySetup,.displayEnvironment,.authorityEnvironment,.authorityFile,
      .sharedMemory,.bundledFonts,.settings,.cleanup].all defaults &&
    ![.receivedDescriptors,.fontDirectory,.desktopBus,.inputMethod,.accessibility,.sound].any defaults &&
    ![.displayEnvironment,.authorityEnvironment,.authorityFile,.sharedMemory].any explicit &&
    explicit .displaySetup && explicit .cleanup

private def program (commands : List Command) : Program Unit Nat Nat Unit :=
  {init := ((),commands),update := fun _ s => (s,[]),scene := fun _ => Window "Test" (Text "Hello")}

-- Check the placeholder too. A denied decision retaining its original command
-- would expose the payload to a consumer inspecting the receipt.
private def denialClass (x : WindowRoster.Owner × Receipt) (c : Capability) : Bool :=
  match x with
  | (o,⟨.announce "",.denied e⟩) => o == owner && e == reason c
  | _ => false

private def rendered (out : Windows.Output Nat Nat) : Bool :=
  match out.frames with
  | #[frame] => frame.owner == owner && !frame.present.isEmpty && out.failures.isEmpty
  | _ => false

private def readSlot (slot : Option (WindowRoster.Owner × Receipt)) (value : Nat) : Bool :=
  match slot with
  | some (o,⟨.clipboardRead cmd,.clipboardRead reply⟩) =>
    o == owner && cmd "abc" == value && reply "abc" == value
  | _ => false

private def blockedReads (cfg : Runtime.Config Nat Limits.default) : Bool := Id.run do
  let .ok grants := profile ⟨infrastructure ++ [.clipboardRead]⟩ | return false
  let p := program [.app 999,read,.clipboardRead (fun _ => 42),.announce "private"]
  let .ok (s,out) := start grants p cfg .ordinary true | return false
  let #[denied] := out.records | return false
  let [(a,.clipboardRead second),(b,.announce payload)] := s.machine.waiting | return false
  let (blocked,idle) := resume p s
  let .ok free := blocked.completeClipboard owner none | return false
  let .ok (next,drained) := step p free .pump | return false
  let #[later] := drained.records | return false
  let (last,again) := resume p next
  return rendered out && denialClass denied .appEffect && out.effects.isEmpty &&
    out.refusals == [reason .appEffect] && readSlot s.machine.clipboard 3 &&
    a == owner && b == owner && second "abc" == 42 && payload == "private" &&
    idle.records.isEmpty && blocked.machine.waiting.length == 2 &&
    !(blocked.completeClipboard reopened none).isOk && free.machine.clipboard.isNone &&
    next.machine.waiting.isEmpty && readSlot next.machine.clipboard 42 &&
    denialClass later .announcement && drained.refusals == [reason .announcement] &&
    drained.failures.isEmpty && again.records.isEmpty && again.refusals.isEmpty &&
    last.machine.waiting.isEmpty && readSlot last.machine.clipboard 42

private def noClipboard (cfg : Runtime.Config Nat Limits.default) (serialize : Bool) : Bool := Id.run do
  let .ok grants := profile ⟨infrastructure⟩ | return false
  let (_,some token) := Activation.State.initial.choose .key | return false
  let p := program [read,.clipboardWrite token "private"]
  let .ok (s,out) := start grants p cfg .ordinary serialize | return false
  let #[first,second] := out.records | return false
  let (next,again) := resume p s
  return rendered out && denialClass first .clipboardRead && denialClass second .clipboardWrite &&
    out.refusals == [reason .clipboardRead,reason .clipboardWrite] &&
    s.machine.clipboard.isNone && s.machine.waiting.isEmpty &&
    next.machine.clipboard.isNone && again.records.isEmpty && again.refusals.isEmpty

private def restrictedConfig : Bool :=
  let cfg : Driver.Config := {sharedMemory := false}
  let check := Driver.XHost.checkRestricted Hello.profile
  let supports := fun c =>
    match profile ⟨infrastructure ++ [c]⟩ with
    | .ok p => (Driver.XHost.checkRestricted p cfg).isOk
    | .error _ => false
  Hello.profile.policy.grants == infrastructure &&
    (check cfg).isOk && !(check {cfg with sharedMemory := true}).isOk &&
    !(check {cfg with fontDirectory := some {path := "/fixture/fonts"}}).isOk &&
    [.task,.dragDrop,.clipboardRead,.clipboardWrite,.fieldPaste].all supports &&
    ![.appEffect,.openURI,.notification,.dialog,.announcement].any supports

-- Use the same program as both executables, with a real button hit and
-- a changed surface on release. No application message is injected.
private def greeting (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let cfg : Runtime.Config (Update Bool) Limits.default :=
    {context := {fonts,constraints := .tight ⟨300,196⟩},
     target := {w := 300,h := 196,background := .ofRgb 247 249 254}}
  let shows := fun (w : Windows.WindowState (Update Bool) Limits.default) (text : String) =>
    w.host.route.root.any fun root =>
      (A11y.nodes root).any fun node => node.source.props.text == text && !A11y.hidden node
  let p := Hello.program
  let .ok (s,first) := start Hello.profile p cfg .ordinary true | return false
  let some initial := s.machine.state.lookup .main | return false
  let some day := initial.front | return false
  let pointer := fun action => Windows.Input.native (μ := Update Bool) (ρ := Unit) owner
    (.pointer {action,position := ⟨150,129⟩})
  let .ok (held,down) := step p s (pointer (.down 1)) | return false
  let .ok (changed,up) := step p held (pointer (.up 1)) | return false
  let some final := changed.machine.state.lookup .main | return false
  let some night := final.front | return false
  let .ok (done,last) := step p changed (.native owner (.window .closeRequested)) | return false
  return !s.machine.state.model && !held.machine.state.model && changed.machine.state.model &&
    down.processed.isEmpty && up.processed.length == 1 &&
    [first,up].all (fun o => o.frames.any fun f => f.owner == owner && !f.present.isEmpty) &&
    shows initial "Hello, Lean!" && shows final "Good evening!" &&
    day.surface.bytes != night.surface.bytes && last.removed == [owner] && last.exit == some 0 &&
    [first,down,up,last].all (fun o => o.errors.isEmpty && o.records.isEmpty) &&
    [s,held,changed,done].all (fun x => x.machine.clipboard.isNone && x.machine.waiting.isEmpty)

/-- Producer, decision, slot and frame coverage for the capability inventory. -/
def suite : Suite where
  name := "app.capabilities"
  run := do
    let a ← expect "every command and issued request has the intended class" commands
    let b ← expect "paste, refusal and empty slot remain distinct" slots
    let c ← expect "batch channels, retry order and window generations" batches
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse Limits.default bytes | return ← expect "capability font" false
    let cfg : Runtime.Config Nat Limits.default :=
      {context := {fonts := .single face,constraints := .tight ⟨80,40⟩},target := {w := 80,h := 40}}
    let d ← expect "legacy startup read and its pure policy check" (startup cfg)
    let e ← expect "every mandatory window grant is required" mandatory
    let f ← expect "only Linux X11 qualifies and its default resources are explicit" platforms
    let g ← expect "restricted startup redacts refusals and retries a blocked suffix once" (blockedReads cfg)
    let h ← expect "render despite denied clipboard commands with and without serialization"
      (noClipboard cfg true && noClipboard cfg false)
    let i ← expect "restricted X11 configuration and available grants" restrictedConfig
    let j ← expect "restricted Hello renders, changes greeting on release and closes" (greeting cfg.context.fonts)
    return a+b+c+d+e+f+g+h+i+j

end Tests.App.Capabilities

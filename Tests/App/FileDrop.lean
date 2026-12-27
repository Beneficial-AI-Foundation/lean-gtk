import LeanGtk.Backend.X11.XdndRoute
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import LeanGtk.View.DragDrop
import LeanGtk.View.Offset
import Tests.Kit.Suite

/-! # File target lifetimes and shared-model delivery (Plan.md §4.11 C-4) -/

namespace Tests.App.FileDrop
open LeanGtk LeanGtk.X11

private def lim := {Limits.default with clipboard := 64, msgsPerFrame := 1, eventQueue := 1}

private inductive Panel where
  | initial | revised | replaced | covered | disabled | hidden | absent | moved
  | contents | nested | contentsCovered | contentsDisabled
  deriving BEq

private inductive Msg where
  | change (panel : Panel)
  | files (drop : DroppedFiles)
  | mapped (paths : Array String)
  | unexpected
  deriving BEq

private structure Model where
  panel : Panel := .initial
  log : List Msg := []

private abbrev M := Windows.Machine Model Msg Unit Panel lim
private abbrev Cfg := Runtime.Config Msg lim
private abbrev Receiver := XdndRoute.Receiver Msg lim
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def addr : Xdnd.Address := ⟨owner,⟨0x200000,.window,1⟩⟩
private def point : Point := ⟨8,8⟩
private def bytes := "file:///tmp/a%20b\r\nfile:/%C3%A9".toUTF8

private def pane (p : Panel) : View Msg :=
  let leaf := (Spacer : View Msg).onDropText fun _ => .unexpected
  let target := leaf.onFileDrop Msg.files
  let full := fun (v : View Msg) => v.frame (some 32) (some 24)
  let area := (VStack do full (Spacer |>.background (.ofRgb 9 9 9))).onFileDrop Msg.files
  match p with
  | .initial => target
  | .revised => View.map Msg.mapped <|
    (Spacer : View (Array String)).onDropFiles fun files => files.map (·.path)
  | .covered => target.overlay (Spacer |>.background (.ofRgb 0 0 0))
  | .disabled => target.disabled true
  | .hidden => target.hidden true
  | .replaced => target.id "new"
  | .absent => leaf
  | .moved => target.offset ⟨20,0⟩
  -- The view under the pointer is inside the one that takes files.
  | .contents => area
  | .nested => (VStack do (full leaf).onFileDrop Msg.files).onFileDrop fun _ => .unexpected
  | .contentsCovered => area.overlay (full (Spacer |>.background (.ofRgb 0 0 0)))
  | .contentsDisabled => area.disabled true

private def app : Program Model Msg Unit Panel where
  init := ({},[.app ()])
  scene s := Window "File receiver" (pane s.panel)
  update msg s := match msg with
    | .change panel => ({s with panel},[])
    | _ => ({s with log := msg :: s.log},[])
  onEffect _ p := some (.change p)
  subscriptions _ := [.activated fun _ _ => .unexpected]

private def boot (cfg : Cfg) : Option M := do
  let (m,out) ← (Windows.start app cfg).toOption
  guard (!m.busy && out.errors.isEmpty)
  return m

private def change (m : M) (p : Panel) : Option M := do
  let (next,out) ← (Windows.step app m (.effectDone owner 0 p)).toOption
  guard (!next.busy && out.errors.isEmpty && next.state.model.panel == p)
  return next

private def negotiate (m : M) : Option (Receiver × Xdnd.Request) := do
  let r : Receiver := XdndRoute.start addr
  let (r,m,.none) ← (r.step m addr 1 (.enter 90 5 .files)).toOption | none
  let (r,m,.status _ true) ← (r.step m addr 2 (.position 90 20 point true)).toOption | none
  guard (!m.busy && m.state.model.log.isEmpty && r.deadline.isNone)
  let (r,m,.convert req) ← (r.step m addr 3 (.drop 90 21)).toOption | none
  guard (!m.busy && m.state.model.log.isEmpty && r.deadline == some (3+lim.activationWindow))
  return (r,req)

private def complete (m : M) (r : Receiver) (req : Xdnd.Request) (expected : Msg) : Bool := Id.run do
  let event := Xdnd.Input.selection req 90 bytes
  let .ok (done,q,.finished _ true) := r.step m addr 4 event | return false
  let some prior := m.state.lookup .main | return false
  if !q.busy || (done.step q addr 5 event).isOk then return false
  let (next,out) := Windows.resume app q
  let some w := next.state.lookup .main | return false
  let .ok (idle,last,.none) := done.step next addr 6 event | return false
  return !last.busy && idle.deadline.isNone && out.errors.isEmpty && out.events.isEmpty &&
    out.processed == [(owner,expected)] && last.state.model.log == [expected] &&
    w.host.route.activation.issued == prior.host.route.activation.issued

private def success (cfg : Cfg) : Bool := Id.run do
  let some m := boot cfg | return false
  let some (r,req) := negotiate m | return false
  let .ok data := LeanGtk.FileDrop.decode lim bytes | return false
  let some revised := change m .revised | return false
  return complete m r req (.files ⟨req.position.target.id,point,data.files⟩) &&
    complete revised r req (.mapped #["/tmp/a b","/é"])

/-- A drop on what is inside an area goes to the area, and the innermost area gets it. A view that lies over
the area without being inside it, or a disabled area, takes nothing. -/
private def inside (cfg : Cfg) : Bool := Id.run do
  let some m := boot cfg | return false
  let .ok data := LeanGtk.FileDrop.decode lim bytes | return false
  for p in [Panel.contents,.nested] do
    let some changed := change m p | return false
    let some (r,req) := negotiate changed | return false
    unless complete changed r req (.files ⟨req.position.target.id,point,data.files⟩) do return false
  return [Panel.contentsCovered,.contentsDisabled].all fun p =>
    (change m p).any fun changed => (negotiate changed).isNone

private def reject (cfg : Cfg) : Bool := Id.run do
  let some m := boot cfg | return false
  let some (r,req) := negotiate m | return false
  let input := Xdnd.Input.selection req 90 bytes
  for p in [Panel.disabled,.hidden,.covered,.absent,.replaced,.moved] do
    let some changed := change m p | return false
    let .ok (idle,next,.finished _ false) := r.step changed addr 4 input | return false
    if next.busy || !next.state.model.log.isEmpty || idle.deadline.isSome then return false
  let some protectedWindow := boot {cfg with host.routing.secure := fun _ => true} | return false
  let .ok (closed,_) := Windows.step app m (.native owner (.window .closeRequested)) | return false
  let other := {addr with window.birth := 2}
  return (negotiate protectedWindow).isNone && !(r.step m other 4 input).isOk &&
    !(r.step closed addr 4 input).isOk

private def invalid (cfg : Cfg) : Bool := Id.run do
  let some m := boot cfg | return false
  let some (r,req) := negotiate m | return false
  for (time,id,data) in [(4,91,bytes),(req.expires,90,bytes),(4,90,"file://remote/x".toUTF8),
                        (4,90,⟨Array.replicate 65 65⟩)] do
    let .ok (idle,next,.finished _ false) := r.step m addr time (.selection req id data) | return false
    if next.busy || !next.state.model.log.isEmpty || idle.deadline.isSome then return false
  return true

/-- Run through genuine presentation, lifetime repair and budgeted dispatch. -/
def suite : Suite where
  name := "app.fileDrop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "file target font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨32,24⟩}
                      target := {w := 32,h := 24}}
    let a ← expect "file delivery, mapping and no activation or replay" (success cfg)
    let b ← expect "file geometry, handler and owner rechecks" (reject cfg)
    let c ← expect "file source, time and payload validation" (invalid cfg)
    let d ← expect "files dropped on the contents of an area" (inside cfg)
    return a+b+c+d

end Tests.App.FileDrop

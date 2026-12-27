import LeanGtk.Backend.Headless
import LeanGtk.Driver.App
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # File dialogs through the X11 loop against a scripted bus (Plan.md §4.11 C-1 and C-3)

The commands come from a key press in the real runtime, and `Loop.State.work` and `serviceStep` run as in
the driver. The bus and the portal are played here, message by message, over the bytes of the pump.
`scripts/test-portal.sh` does the same with a real bus, a real window and an independent portal. -/

namespace Tests.Portal.DialogLoop
open LeanGtk LeanGtk.Driver LeanGtk.DBus LeanGtk.DBus.Wire LeanGtk.Headless.Multi
open LeanGtk.Portal.Dispatch (Completion)

private inductive Msg where
  | key (token : UserActivation)
  | told (completion : Completion)

private abbrev C := Cmd Msg Empty
private abbrev Model := LeanGtk.Portal.Dispatch.State Msg Empty .default
private abbrev S := Loop.State Model Unit Msg Empty Unit
private abbrev X := X11.Multi.State Unit Msg Empty Unit .default
private abbrev Answer := LeanGtk.Portal.FileChooser.Completion

private def main : WindowRoster.Owner := ⟨.main,1⟩
private def portal := ":1.8"
private def caller := ":1.4"
private def service := "org.freedesktop.portal.Desktop"
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 90000000000
@[noinline] private def day : Nat := 86400000000000

private def openFile : DialogRequest := {id := 1,mode := .openFile,title := "Open",types := ["nes"]}
private def save : DialogRequest := {id := 2,mode := .saveFile,title := "Save"}
private def folder : DialogRequest := {id := 3,mode := .directory,title := "Folder"}

private def app (cmds : UserActivation → List C) : Program Unit Msg Empty Unit where
  init := ((),[])
  update m _ := ((),match m with | .key t => cmds t | .told _ => [])
  scene _ := (Window "A" (Text "A")).addWindow (.named "b") "B" (Text "B")
  subscriptions _ := [.activated fun _ t => .key t]

private def grant := Loop.portals Unit Msg Empty ⟨.path "/tmp/test-bus".toUTF8,none⟩ (some ∘ Msg.told)

/-- What the portal does with the call that shows a dialog. -/
private inductive Manner where
  /-- Reply with the handle, then answer. -/
  | late
  /-- Answer before the reply. -/
  | early
  /-- Two answers before the reply. -/
  | twice
  /-- Reply with an error. -/
  | error
  /-- Reply with another handle. -/
  | elsewhere
  /-- Reply with the handle and wait for the user. -/
  | waiting
  /-- Do not reply. -/
  | silent
  deriving BEq

private structure Script where
  owner : Option String := some portal
  version : Option UInt32 := some 4
  manner : Manner := .late
  code : UInt32 := 0
  uris : List String := ["file:///home/a/x.nes"]
  /-- Another program sends the same answer first. -/
  forged : Bool := false

private structure World where
  s : S
  x : X
  now : Nat := epoch
  sent : List String := []
  told : List (WindowRoster.Owner × Answer) := []
  others : Nat := 0
  handle : String := ""
  inbox : List ByteArray := []
  script : Script

private def text (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))
private def encode (m : Message) : Option ByteArray := (Message.encode .default m).toOption

private def reply (serial : UInt32) (sender := Client.bus) (sig := "") (body : List Wire.Value := []) :=
  encode ⟨.little,2,1,91,Export.withSignature sig
    [Message.field 5 "u" (.atom (.uint32 serial)),text 7 sender,text 6 caller],body⟩

private def failure (serial : UInt32) (sender := Client.bus) :=
  encode ⟨.little,3,1,91,[text 4 "org.freedesktop.DBus.Error.Failed",
    Message.field 5 "u" (.atom (.uint32 serial)),text 7 sender,text 6 caller],[]⟩

private def signal (sender path iface member sig : String) (body : List Wire.Value) :=
  encode ⟨.little,4,1,92,Export.withSignature sig
    [Message.field 1 "o" (.atom (.objectPath path)),text 2 iface,text 3 member,text 7 sender],body⟩

private def response (w : World) (sender := portal) : Option ByteArray :=
  signal sender w.handle "org.freedesktop.portal.Request" "Response" "ua{sv}"
    [.atom (.uint32 w.script.code),.dict [(.string "uris",.variant "as"
      (.array (w.script.uris.map fun u => .atom (.string u))))]]

private def left : Option ByteArray :=
  signal Client.bus "/org/freedesktop/DBus" Client.bus "NameOwnerChanged" "sss"
    [.atom (.string service),.atom (.string portal),.atom (.string "")]

private def token (options : List (Atom × Wire.Value)) : String :=
  (options.findSome? fun
    | (.string "handle_token",.variant _ (.atom (.string t))) => some t
    | _ => none).getD ""

/-- Answer one message of the program as the bus and the portal do. -/
private def World.serve (w : World) (m : Message) : Option World := do
  let member ← Export.text m 3
  let w := {w with sent := w.sent ++ [member]}
  let say := fun (w : World) (bs : List (Option ByteArray)) => do
    return {w with inbox := w.inbox ++ (← bs.mapM id)}
  match member,m.body with
  | "AddMatch",_ | "RemoveMatch",_ => say w [reply m.serial]
  | "GetNameOwner",_ => match w.script.owner with
    | some o => say w [reply m.serial Client.bus "s" [.atom (.string o)]]
    | none => say w [failure m.serial]
  | "Get",_ => match w.script.version with
    | some v => say w [reply m.serial portal "v" [.variant "u" (.atom (.uint32 v))]]
    | none => say w [failure m.serial portal]
  | "AddNotification",_ => say w [reply m.serial portal]
  | "OpenURI",[_,_,.dict options] =>
    say w [reply m.serial portal "o" [.atom (.objectPath s!"/org/freedesktop/portal/desktop/request/1_4/{token options}")]]
  | "Close",[] =>
    guard (Export.text m 1 == some w.handle && Export.text m 6 == some portal &&
      Export.text m 2 == some "org.freedesktop.portal.Request")
    return w
  | "OpenFile",[_,_,.dict options] | "SaveFile",[_,_,.dict options] =>
    let handle := s!"/org/freedesktop/portal/desktop/request/1_4/{token options}"
    let w := {w with handle}
    let confirm := reply m.serial portal "o" [.atom (.objectPath handle)]
    let forged := if w.script.forged then [response w ":1.66"] else []
    match w.script.manner with
    | .late => say w ([confirm] ++ forged ++ [response w])
    | .early => say w (forged ++ [response w,confirm])
    | .twice => say w [response w,response w,confirm]
    | .error => say w [failure m.serial portal]
    | .elsewhere => say w [reply m.serial portal "o" [.atom (.objectPath (handle ++ "x"))],response w]
    | .waiting => say w ([confirm] ++ forged)
    | .silent => return w
  | _,_ => none

private def messages (b : ByteArray) : Option (List Message) := Id.run do
  let mut pos := 0
  let mut out := []
  for _ in [:8] do
    if pos == b.size then return some out
    let .ok (.done m next) := Message.scan .default b pos | return none
    out := out ++ [m]
    pos := next
  return none

private def World.listen (w : World) : World := Id.run do
  let mut w := w
  for n in w.s.notices do
    match n with
    | .message o (.told (.dialog p c)) =>
      w := {w with told := w.told ++ [(o,c)],others := w.others + if o == p then 0 else 100}
    | _ => w := {w with others := w.others + 1}
  return {w with s := {w.s with notices := []}}

/-- One turn of the loop, or `none` if there is nothing to do. The outer option is the test's own. -/
private def World.turn (w : World) : Option (Option World) := do
  let some b := w.s.service | return none
  if let some (bytes,0) := b.pump.write? then
    if !w.s.permit w.x {} w.now then
      return some {w with s := w.s.failed (.protocol "test" "not permitted")}
    let mut next := {w with s := w.s.serviceStep (.written bytes.size) w.now}
    for m in ← messages bytes do next ← next.serve m
    return some next
  match w.s.work w.x {} (.decode 0) w.now with
  | .error e => return some {w with s := w.s.failed e}
  | .ok (.step (.application u)) =>
    let entropy := if u.needsToken then ⟨Array.replicate 16 (UInt8.ofNat w.sent.length)⟩ else .empty
    return some {w with s := w.s.serviceStep (.application {u with entropy}) w.now}
  | .ok (.step i) => return some {w with s := w.s.serviceStep i w.now}
  | .ok .idle =>
    let first :: rest := w.inbox | return none
    return some {w with s := w.s.serviceStep (.read first) w.now,inbox := rest}
  | .ok _ => none

private def World.settle (w : World) : Option World := do
  let mut w := w
  for _ in [:200] do
    match ← w.turn with
    | none => return w.listen
    | some next => w := next
  none

/-- Say that the display has changed since the service last looked, or that it has not. -/
private def World.changed (w : World) (dirty : Bool) : World :=
  let service := match w.s.service with
    | some (b : Loop.Service Model Unit Msg Empty) => some {b with dirty}
    | none => none
  {w with s := {w.s with service}}

private def fresh (x : X) (script : Script) : Option World := do
  let b ← (Loop.start grant.config 1000 epoch grant.hooks).toOption
  let mut s : S := {service := some b,unserved := grant.hooks.unserved}
  for input in ["OK 0123456789abcdef0123456789abcdef\r\n".toUTF8,
      ← reply 1 Client.bus "s" [.atom (.string caller)]] do
    let (bytes,0) ← (← s.service).pump.write? | none
    s := (s.serviceStep (.written bytes.size) epoch).serviceStep (.read input) epoch
  World.settle {s,x,script}

/-- The program as it is after a key, with what it asked for. -/
private structure Case where
  x : X
  out : X11.Multi.Output Msg Empty
  closed : X

private def pressed (cmds : UserActivation → List C) : Option Case := do
  let face ← (Face.parse .default FontAsset.interRegular.bytes).toOption
  let cfg : Runtime.Config Msg .default := {
    context := {fonts := .single face,constraints := .tight ⟨64,32⟩},target := {w := 64,h := 32}}
  let program := app cmds
  let boot ← (start program cfg).toOption
  let r ← (send program boot (.native main
    (.key {physical := 1,logical := .tab,down := true}))).toOption
  let closed ← (send program r (.native main (.window .closed))).toOption
  let (x,_) ← (X11.Multi.start program {startup := {title := "",size := ⟨64,32⟩},fonts := .single face}).toOption
  return ⟨{x with epoch,runtime := some r.machine},{outputs := r.steps.map (·.output)},
    {x with epoch,runtime := some closed.machine}⟩

private def World.give (w : World) (out : X11.Multi.Output Msg Empty) : Option World := do
  return {w with s := ← (w.s.sent out 0 none w.now).toOption}

private def run (script : Script) (cmds : UserActivation → List C) : Option World := do
  let c ← pressed cmds
  (← (← fresh c.x script).give c.out).settle

private def ask (d : DialogRequest) (t : UserActivation) : List C := [.openDialog t d]
private def prefixed := ["AddMatch","GetNameOwner","AddMatch"]

/-- One dialog, its answer, the messages on the bus, and that the connection is free after it. -/
private def one (d : DialogRequest) (script : Script) (want : Answer → Bool) (sent : List String)
    (refused := 0) : Bool :=
  (run script (ask d)).any fun w =>
    (match w.told with | [(o,c)] => o == main && c.dialog == d && want c | _ => false) &&
    w.others == 0 && w.sent == sent && w.s.stats.refused == refused && w.s.stats.busError.isNone &&
    w.s.service.any fun b => b.pump.model.canStart && b.pump.model.shown.isNone && b.pendingUntil.isNone

private def picks (path : String) (d : DialogRequest) (c : Answer) : Bool := c == .selected ⟨path,d⟩
private def fails (c : Answer) : Bool := c matches .failed ..
private def cancels (c : Answer) : Bool := c matches .cancelled _

private def whole (member : String) := prefixed ++ [member,"RemoveMatch"]

private def answers : List (String × Bool) :=
  let x := "/home/a/x.nes"
  [("chosen",one openFile {} (picks x openFile) (whole "OpenFile")),
   ("chosen, early answer",one openFile {manner := .early} (picks x openFile) (whole "OpenFile")),
   ("saved",one save {} (picks x save) (whole "SaveFile")),
   ("folder",one folder {uris := ["file:///home/a"]} (picks "/home/a" folder)
     ["AddMatch","GetNameOwner","Get","AddMatch","OpenFile","RemoveMatch"]),
   ("folder, old portal",one folder {version := some 2} fails ["AddMatch","GetNameOwner","Get"] 1),
   ("folder, no version",one folder {version := none} fails ["AddMatch","GetNameOwner","Get"] 1),
   ("cancelled",one openFile {code := 1} cancels (whole "OpenFile")),
   ("cancelled early",one openFile {code := 1,manner := .early} cancels (whole "OpenFile")),
   ("ended otherwise",one openFile {code := 2} fails (whole "OpenFile") 1),
   ("two files",one openFile {uris := ["file:///a.nes","file:///b.nes"]} fails (whole "OpenFile") 1),
   ("no file",one openFile {uris := []} fails (whole "OpenFile") 1),
   ("remote",one openFile {uris := ["https://example.org/x.nes"]} fails (whole "OpenFile") 1),
   ("other host",one openFile {uris := ["file://elsewhere/x.nes"]} fails (whole "OpenFile") 1),
   ("line break",one openFile {uris := ["file:///a%0Ab.nes"]} fails (whole "OpenFile") 1),
   ("another type",one openFile {uris := ["file:///home/a/x.png"]} fails (whole "OpenFile") 1),
   ("refused call",one openFile {manner := .error} fails (whole "OpenFile") 1),
   ("another handle",one openFile {manner := .elsewhere} fails (whole "OpenFile") 1),
   ("two early answers",one openFile {manner := .twice} fails
     (prefixed ++ ["OpenFile","Close","RemoveMatch"]) 1),
   ("no portal",one openFile {owner := none} (· == .failed openFile (.notFound "desktop portal"))
     ["AddMatch","GetNameOwner"] 1),
   ("forged answer first",one openFile {forged := true} (picks x openFile) (whole "OpenFile")),
   ("forged early answer",one openFile {forged := true,manner := .early} (picks x openFile) (whole "OpenFile"))]

private def showing (cmds := ask openFile) (script : Script := {manner := .waiting}) : Option World := do
  let w ← run script cmds
  guard (w.s.service.any (·.pump.model.shown.isSome))
  return w

/-- Nothing wakes the loop while the user thinks, and an answer after a day still counts. -/
private def patient : Option Unit := do
  let w ← showing
  guard (w.told.isEmpty && w.sent == prefixed ++ ["OpenFile"] && w.s.service.any (·.pump.model.canStart))
  guard ((w.changed false).s.plan w.x {} false w.now).waitNs.isNone
  let w ← World.settle {w with now := w.now + day}
  guard (w.s.service.isSome && w.told.isEmpty)
  let w ← World.settle {w with inbox := [← response w]}
  guard (w.told == [(main,.selected ⟨"/home/a/x.nes",openFile⟩)] && w.s.stats.refused == 0)
  -- The same answer once more is for nobody.
  let w ← World.settle {w with inbox := [← response w]}
  guard (w.told.length == 1 && w.others == 0 && w.s.stats.busError.isNone)

/-- Other commands go on beside a dialog, and a second dialog is refused at once. -/
private def beside : Option Unit := do
  let w ← showing fun t => [.openDialog t openFile,.notify t {id := "n",title := "Hello"},
    .openDialog t save,.openURI t "https://example.org"]
  guard (w.sent == prefixed ++ ["OpenFile","GetNameOwner","AddNotification","GetNameOwner","AddMatch","OpenURI"] &&
    w.others == 1 && w.s.stats.refused == 1)
  guard (w.told == [(main,.failed save (.unsupported "a second file dialog"))])

/-- A dialog is answered while the call of another command is under way. -/
private def between : Option Unit := do
  let c ← pressed fun t => [.openDialog t openFile,.openURI t "https://example.org"]
  let w ← (← fresh c.x {manner := .waiting}).give c.out
  let mut w := w
  for _ in [:100] do
    if w.sent.getLast? == some "OpenURI" then break
    w ← (← w.turn)
  guard (w.sent.getLast? == some "OpenURI")
  -- Past the end of the activation, so any further check of the call would fail.
  w := {w with inbox := (← response w) :: w.inbox,now := w.now + 6*Limits.default.activationWindow}
  w ← w.settle
  guard (w.told == [(main,.selected ⟨"/home/a/x.nes",openFile⟩)] && w.s.stats.busError.isNone &&
    w.sent.getLast? == some "RemoveMatch" && w.s.service.isSome)

/-- The window closes: the dialog is taken off the screen, and a late answer is for nobody. -/
private def closing : Option Unit := do
  let c ← pressed (ask openFile)
  for manner in [Manner.waiting,.silent] do
    let w ← (← (← fresh c.x {manner}).give c.out).settle
    let w ← ({w with x := c.closed}.changed true).settle
    guard (w.sent == prefixed ++ ["OpenFile","Close","RemoveMatch"] && w.told == [(main,.cancelled openFile)])
    let w ← World.settle {w with inbox := [← response w]}
    guard (w.told.length == 1 && w.s.stats.refused == 0 && w.s.stats.busError.isNone &&
      w.s.service.any (·.pump.model.canStart))

/-- The program ends: the last bytes close the dialog, and there are none without a dialog. -/
private def ending : Option Unit := do
  for manner in [Manner.waiting,.silent] do
    let w ← run {manner} (ask openFile)
    let [m] ← messages w.s.parting | none
    guard (Export.text m 3 == some "Close" && Export.text m 1 == some w.handle && m.flags == 1)
  let done ← run {} (ask openFile)
  guard (done.s.parting.isEmpty && ({} : S).parting.isEmpty)
  -- A call that has not begun does not leave with them.
  let c ← pressed (ask openFile)
  let mut w ← (← fresh c.x {}).give c.out
  for _ in [:100] do
    if w.s.service.any (·.pump.model.callPending) then break
    w ← (← w.turn)
  guard (w.s.service.any (·.pump.model.callPending))
  let [m] ← messages w.s.parting | none
  guard (Export.text m 3 == some "Close")

/-- The portal or the bus goes away, before, during and after a dialog. -/
private def loss : Option Unit := do
  let failed := fun (w : World) (n : Nat) => w.told.length == n && w.told.all fun (o,c) =>
    o == main && fails c
  let w ← World.settle {(← showing) with inbox := [← left]}
  guard (failed w 1 && w.s.service.isSome && w.sent.getLast? == some "RemoveMatch")
  let both := fun t => [.openDialog t openFile,.openURI t "https://example.org",.openDialog t save]
  let w ← showing both
  let lost := World.listen {w with s := w.s.failed (.protocol "test" "lost")}
  guard (failed lost 2 && lost.others == 1 && lost.s.service.isNone && lost.s.stats.busError.isSome)
  -- A command that comes when there is no connection left.
  let c ← pressed (ask save)
  let after := (← lost.give c.out).listen
  guard (failed after 3)
  guard (after.told.getLast?.any (·.2.dialog == save) && !after.s.serves ⟨.quit,.quit⟩)
  -- The call is never answered: the connection is given up after a minute.
  let w ← run {manner := .silent} (ask openFile)
  let w ← World.settle {w with now := w.now + day}
  guard (failed w 1 && w.s.service.isNone)

/-- The token expires on the way. No call leaves, also if it has already been written down. -/
private def expiry : Option Unit := do
  let c ← pressed (ask openFile)
  let after := epoch + Limits.default.activationWindow
  let w ← (← fresh c.x {}).give c.out
  let late ← World.settle {w with now := after+1}
  guard (late.told == [(main,.failed openFile Cmd.denied)] && late.sent == ["AddMatch"])
  let mut w := w
  for _ in [:100] do
    if w.s.service.any (·.pump.model.callPending) then break
    w ← (← w.turn)
  guard (w.sent == prefixed && w.s.permit w.x {} after && !w.s.permit w.x {} (after+1) &&
    !w.s.permit c.closed {} after && !w.s.permit w.x {more := true} after)
  let dropped ← World.settle {w with now := after+1}
  guard (dropped.sent == prefixed && dropped.told.length == 1 && dropped.told.all (fails ·.2))

/-- Without the portal service the command is counted, and nothing is sent. -/
private def plain : Option Unit := do
  let c ← pressed (ask openFile)
  let outputs := c.out.outputs.toList
  guard (XHost.refusals outputs == [.unsupported "X11 file dialogs"])
  let w ← fresh c.x {}
  guard (XHost.unserved w.s.serves outputs == [] &&
    XHost.unserved ({} : S).serves outputs == [.unsupported "X11 file dialogs"])
  guard ((← (({} : S).sent c.out 0 none epoch).toOption).notices.isEmpty)

/-- Every way in which a dialog can end. -/
def suite : Suite where
  name := "portal.dialog-loop"
  run := do
    let mut failed := 0
    for (name,ok) in answers do failed := failed + (← expect s!"dialog: {name}" ok)
    for (name,ok) in [("waits for a day",patient),("other commands beside it",beside),
        ("answer during another call",between),("window closes",closing),("program ends",ending),
        ("portal or bus lost",loss),("expiry",expiry),("without the service",plain)] do
      failed := failed + (← expect s!"dialog: {name}" ok.isSome)
    return failed

end Tests.Portal.DialogLoop

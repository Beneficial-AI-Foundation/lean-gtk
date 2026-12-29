import LeanGtk.Backend.Mac.Loop
import LeanGtk.View.Primitives
import LeanGtk.Backend.Mac.Panels
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite
import Tests.Fuzz.Common

/-! # Private AppKit transfer ABI and authority tests, and paste into a text field (Plan.md §3.4, §4.6 H-10,
§4.11 C-1, C-3; docs/requests-plan-2.md §4.3) -/
namespace Tests.Mac.Transfers
open LeanGtk LeanGtk.Mac

private def lim := {Limits.default with
  activationWindow := 5,clipboard := 8,paragraphBytes := 32,
  displayReply := 64}
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 0x100000000
private def click : LeanGtk.Event := ⟨.pointer ⟨.down 1,⟨1,2⟩,{},none⟩,false⟩
private def gesture := (Activation.State.initial.tick lim 10).observe click
private def clock (time : Instant) := Transfer.sample lim gesture.1 epoch (epoch+time)
private def board := Pasteboard.State.empty String lim
private def panels := Panels.State.empty lim
private abbrev Receipt := Commands.Receipt String Empty
private def read : Receipt := ⟨.clipboardRead id,.clipboardRead id⟩
private def copy (t : UserActivation) (v : String) : Receipt :=
  ⟨.clipboardWrite t v,.privileged t (.clipboardWrite v)⟩
private def panel (t : UserActivation) (d : DialogRequest) : Receipt :=
  ⟨.openDialog t d,.privileged t (.openDialog d)⟩

-- Build the documented ABI independently of the native request encoder.
private def packet (magic : String) (op status serial : UInt32) (data : ByteArray := .empty)
    (untilNs : Nat := 0) : ByteArray :=
  let w := (((Bytes.Writer.mk magic.toUTF8).u32le op).u32le status).u32le data.size.toUInt32
  let w := (((w.u32le serial).u32le 0).u32le untilNs.toUInt32).u32le (untilNs / 2^32).toUInt32
  (w.append data).bytes

private def authority : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok valid := clock 15 | return false
  let .ok late := clock 16 | return false
  let .ok unknown := Transfer.sample lim .initial epoch (epoch+15) | return false
  let r := copy t "λ"
  let d : DialogRequest := {id := 42,mode := .openFile,title := "Choose"}
  let q := panel t d
  for denied in [late,unknown] do
    if (board.dispatch denied r).isOk || (panels.dispatch denied q).isOk then return false
  let (ledger,some another) := gesture.1.observe click | return false
  let .ok both := Transfer.sample lim ledger epoch (epoch+15) | return false
  let .ok near := Transfer.sample lim gesture.1 (2^64-12) (2^64-2) | return false
  return !(clock 9).isOk && !(board.dispatch near r).isOk &&
    !(board.dispatch both {r with request := (copy another "λ").request}).isOk &&
    !(board.dispatch valid {r with command := .clipboardWrite t "other"}).isOk &&
    !(board.dispatch valid {r with request := .denied Cmd.denied}).isOk &&
    !(panels.dispatch valid {q with command := .openDialog t {d with mode := .saveFile}}).isOk &&
    !(panels.dispatch valid {q with request := .denied Cmd.denied}).isOk

private def copying : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok c := clock 12 | return false
  let value := "λπ🙂"
  let .ok (waiting,send) := board.dispatch c (copy t value) | return false
  let expected := packet "LPB1" 2 0 1 value.toUTF8 (epoch+15)
  if send.bytes != expected || send.deadline != some (epoch+15).toUInt64 then return false
  if (waiting.dispatch c read).isOk || (board.dispatch c (copy t (value ++ "x"))).isOk then return false
  let ack := packet "LPB1" 2 2 1
  let .ok (done,some .copied) := waiting.receive ack | return false
  let .ok (_,none) := done.receive ack | return false
  return waiting.busy && !done.busy && !(waiting.receive (packet "LPB1" 1 2 1)).isOk &&
    !(waiting.receive (packet "LPB1" 2 2 1 "x".toUTF8)).isOk

private def pasting : Bool := Id.run do
  let .ok c := Transfer.sample lim .initial epoch epoch | return false
  let .ok (waiting,req) := board.dispatch c {read with request := .clipboardRead (fun _ => "wrong")}
    | return false
  if req.bytes != packet "LPB1" 1 0 1 || req.deadline.isSome then return false
  let value := "a\x00🙂"
  let .ok (_,some (.pasted got)) := waiting.receive (packet "LPB1" 1 2 1 value.toUTF8) | return false
  let .ok (_,some (.pasted "")) := waiting.receive (packet "LPB1" 1 2 1) | return false
  let .ok (_,some .cancelled) := waiting.receive (packet "LPB1" 1 3 1) | return false
  let .ok (_,some .failed) := waiting.receive (packet "LPB1" 1 4 1) | return false
  let (gone,some cancel) := waiting.cancel 1 | return false
  let .ok (active,_) := gone.dispatch c read | return false
  let (same,none) := active.cancel 1 | return false
  let .ok (same,none) := same.receive (packet "LPB1" 1 2 1 value.toUTF8) | return false
  let .ok (done,some (.pasted "new")) := same.receive (packet "LPB1" 1 2 2 "new".toUTF8)
    | return false
  return got == value && cancel.bytes == packet "LPB1" 1 1 1 && !done.busy &&
    !(waiting.receive (packet "LPB1" 1 2 1 ⟨#[0xc0,0x80]⟩)).isOk &&
    !(waiting.receive (packet "LPB1" 1 2 1 "123456789".toUTF8)).isOk

private def selection : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok c := clock 15 | return false
  for (mode,code,path) in [(DialogMode.openFile,1,"/A/文.pdf"),(.saveFile,2,"/home/new name"),
      (.directory,3,"/")] do
    let d : DialogRequest := {id := 2^80,mode,title := "π"}
    let .ok (waiting,send) := panels.dispatch c (panel t d) | return false
    if send.bytes != packet "LPN1" code 0 1 d.title.toUTF8 (epoch+15) then return false
    let reply := packet "LPN1" code 2 1 path.toUTF8
    let .ok (done,some (.selected g)) := waiting.receive reply | return false
    let .ok (_,none) := done.receive reply | return false
    if g.dialog != d || g.path != path || done.pending.isSome then return false
  return true

private def cancellations : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok c := clock 10 | return false
  let d : DialogRequest := {id := 4,mode := .saveFile,title := "Save"}
  let r := panel t d
  let .ok (waiting,_) := panels.dispatch c r | return false
  let .ok (_,some (.cancelled original)) := waiting.receive (packet "LPN1" 2 3 1) | return false
  let .ok (_,some (.failed failed)) := waiting.receive (packet "LPN1" 2 4 1) | return false
  let (done,some (revoke,.cancelled localDialog)) := waiting.cancel 1 | return false
  let .ok (second,_) := done.dispatch c r | return false
  let (second,none) := second.cancel 1 | return false
  let .ok (second,none) := second.receive (packet "LPN1" 2 2 1 "/old".toUTF8) | return false
  let .ok (_,some (.selected g)) := second.receive (packet "LPN1" 2 2 2 "/new".toUTF8) | return false
  return original == d && failed == d && localDialog == d && g == ⟨"/new",d⟩ &&
    revoke.bytes == packet "LPN1" 2 1 1 && !(waiting.dispatch c r).isOk &&
    !(second.receive (packet "LPN1" 1 2 2 "/new".toUTF8)).isOk &&
    !(second.receive (packet "LPB1" 1 2 2 "/new".toUTF8)).isOk

private def invalid : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok c := clock 10 | return false
  let d : DialogRequest := {id := 8,mode := .openFile}
  let .ok (s,_) := panels.dispatch c (panel t d) | return false
  -- A bad path ends this panel, with a reason, and the next one opens and answers as usual.
  let refused := fun b => Id.run do
    let .ok (done,some (.failed e)) := s.receive b | return false
    let .ok (_,none) := done.receive b | return false
    let .ok (next,_) := done.dispatch c (panel t d) | return false
    let .ok (last,some (.selected g)) := next.receive (packet "LPN1" 1 2 2 "/b".toUTF8) | return false
    return e == d && done.pending.isNone && done.refusal.isSome && next.refusal.isNone &&
      last.refusal.isNone && g == ⟨"/b",d⟩
  for path in ["","/","relative","file:///x","//file","/a/","/a//b","/../x","/a/./b",
      "/a\\b","/a\x00b","/a\nb","/a\u202eb"] do
    unless refused (packet "LPN1" 1 2 1 path.toUTF8) do return false
  unless refused (packet "LPN1" 1 2 1 ⟨#[0xff]⟩) do return false
  let valid := packet "LPN1" 1 2 1 "/valid".toUTF8
  for i in [:valid.size] do
    if (s.receive (valid.extract 0 i)).isOk then return false
  -- The shim answers `.failed` itself rather than with more bytes than it was given room for.
  for b in [valid.push 0,packet "LPN1" 1 2 1 "/12345678901234567890123456789012".toUTF8,packet "LPN1" 1 0 1,packet "LPN1" 1 1 1,
      packet "LPN1" 1 3 1 "x".toUTF8,
      packet "LPN1" 1 2 1 "/x".toUTF8 1,packet "LPN1" 1 2 0,packet "LPN1" 1 2 2,
      packet "LPN1" 1 5 1,packet "LPN1" 4 2 1,packet "bad!" 1 2 1] do
    if (s.receive b).isOk then return false
  return !(panels.dispatch c (panel t {d with title := "a\x00b"})).isOk

/-- Lists of file types that no dialog may have. -/
private def badTypes : List (List String) :=
  [[""],[".nes"],["tar.gz"],["a b"],["é"],["*"],["a\x00b"],["png",""],["0123456789abcdefg"],
    List.replicate 17 "a"]

private def types : Bool := Id.run do
  let some t := gesture.2 | return false
  let .ok c := clock 15 | return false
  for (mode,code) in [(DialogMode.openFile,1),(.saveFile,2)] do
    let d : DialogRequest := {id := 3,mode,title := "π",types := ["nes","PDF","nes"]}
    let .ok (waiting,send) := panels.dispatch c (panel t d) | return false
    let text := "π".toUTF8 ++ ⟨#[0,110,101,115,0,80,68,70,0,110,101,115]⟩
    if send.bytes != packet "LPN1" code 0 1 text (epoch+15) then return false
    for path in ["/a/b.nes","/a/b.NES","/a/b.pdf","/b.pdf.Nes","/.nes"] do
      let .ok (_,some (.selected g)) := waiting.receive (packet "LPN1" code 2 1 path.toUTF8) | return false
      if g != ⟨path,d⟩ then return false
    -- An alias, another spelling or a renamed file ends the panel, but gives no grant.
    for path in ["/a/b","/nes","/a.nes/b","/a/b.nes2","/a/b.nes.zip","/a/bnes","/a/b.nes "] do
      let .ok (done,some (.failed e)) := waiting.receive (packet "LPN1" code 2 1 path.toUTF8)
        | return false
      if e != d || done.pending.isSome ||
          done.refusal != some (.invalidArgument "panel path has another file type") then return false
    for types in badTypes do
      if (panels.dispatch c (panel t {d with types})).isOk then return false
  -- A folder has no type, so the list stays here.
  let d : DialogRequest := {id := 3,mode := .directory,title := "π",types := ["nes"]}
  let .ok (waiting,send) := panels.dispatch c (panel t d) | return false
  let .ok (_,some (.selected g)) := waiting.receive (packet "LPN1" 3 2 1 "/a".toUTF8) | return false
  return send.bytes == packet "LPN1" 3 0 1 "π".toUTF8 (epoch+15) && g == ⟨"/a",d⟩ &&
    badTypes.all (fun types => !{d with types}.validTypes) &&
    {d with types := List.replicate 16 "0123456789abcdeF"}.validTypes

private def hostLimits := {Limits.default with
  activationWindow := 10,clipboard := 8,paragraphBytes := 128}

private inductive Message where
  | gesture (token : UserActivation)
  | paste (text : String)
  | panel (result : Panels.Completion)

private def save : DialogRequest := {id := 91,mode := .saveFile,title := "Save"}

private def app (ask := save) : Program Unit Message String Unit where
  init := ((),[])
  scene _ := Window "Transfers" Spacer
  subscriptions _ := [.activated fun _ t => .gesture t]
  update msg _ := ((),match msg with
    | .gesture t => [.clipboardWrite t "copy",.clipboardRead .paste,.openDialog t ask]
    | .paste text => [.app text]
    | .panel (.selected g) => [.app (if g.dialog == save then g.path else "wrong dialog")]
    | .panel (.cancelled d) => [.app (if d == save then "cancelled" else "wrong dialog")]
    | .panel (.failed _) => [.app "failed"])

private abbrev S := Loop.State Unit Message String Unit Nat hostLimits
private abbrev Turn := Loop.Action Message String Unit Nat (Result S)

private def eventBytes (tag : UInt32) :=
  ((Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.u32le 128 |>.u32le 128
    |>.zeros 8 |>.u32le (if tag == 1 then 64 else 0) |>.zeros 4
    -- A record about the pointer says that it has no time.
    |>.u32le (if 8 ≤ tag && tag ≤ 13 then 2 else 0) |>.zeros 84).bytes

-- Cross rendering and runtime continuations without skipping a job or host interaction.
private def nextAction (state : S) (time : Instant) : Option Turn := do
  let mut s := state
  for _ in [:12] do
    match ← (s.plan time).toOption with
    | .advance next => s ← next.toOption
    | .present _ sent => s ← (sent time).toOption
    | act => return act
  none

private def clicked (fonts : LayoutFonts hostLimits) (enabled := true) (ask := save) : Option S := do
  let s : S ← (Loop.start (app ask) {backend := {fonts},size := ⟨32,32⟩}
    (services := {pasteboard := enabled,panel := some .panel})).toOption
  let .openWindow _ _ _ next ← (s.plan epoch).toOption | none
  let .poll _ geometry ← nextAction (← next.toOption) epoch | none
  let .poll _ click ← nextAction (← (geometry (some (eventBytes 1)) epoch).toOption) epoch | none
  let s ← (click (some (eventBytes 11)) (epoch+1)).toOption
  let .advance next ← (s.plan (epoch+1)).toOption | none
  next.toOption

private def scheduling (fonts : LayoutFonts hostLimits) : Option Unit := do
  let now := epoch + 11
  let s ← clicked fonts
  -- A list of file types that cannot be used is refused with its reason, and no panel opens.
  for types in badTypes do
    let s ← clicked fonts (ask := {save with types})
    guard (s.stats.refused == 1 && s.stats.refusal == some (.invalidArgument "file types of a dialog"))
    let .transfer (.submit copy) _ copied ← nextAction s now | none
    let .transfer (.submit read) _ pasted ← nextAction
      (← (copied (packet "LPB1" 2 2 1)).toOption) now | none
    guard (copy.op == .write && read.op == .read)
    let .job (.effect "p" ack) ← nextAction
      (← (pasted (packet "LPB1" 1 2 2 "p".toUTF8)).toOption) now | none
    let .poll _ _ ← nextAction (← (ack none).toOption) now | none
  -- Without a pasteboard both of its commands are refused, and the panel comes next.
  let .transfer (.submit panel) _ _ ← nextAction (← clicked fonts false) now | none
  guard (panel.bytes == packet "LPN1" 2 0 1 "Save".toUTF8 now)
  -- An activation that ran out before the handoff refuses the copy. The read needs none.
  let .transfer (.submit read) _ _ ← nextAction s (now+1) | none
  guard (read.bytes == packet "LPB1" 1 0 1)
  let .transfer (.submit copy) 32 copied ← nextAction s now | none
  guard (copy.bytes == packet "LPB1" 2 0 1 "copy".toUTF8 now)
  let .transfer (.submit read) 40 pasted ← nextAction
    (← (copied (packet "LPB1" 2 2 1)).toOption) now | none
  guard (read.bytes == packet "LPB1" 1 0 2 && !(pasted (packet "LPB1" 1 2 2 "123456789".toUTF8)).isOk)
  let s ← (pasted (packet "LPB1" 1 2 2 "paste".toUTF8)).toOption
  let .transfer (.submit panel) 160 submitted ← nextAction s now | none
  guard (panel.bytes == packet "LPN1" 2 0 1 "Save".toUTF8 now)
  -- A refused path is an answer, counted with its reason.
  let bad ← (submitted (packet "LPN1" 2 2 1 "/a\nb".toUTF8)).toOption
  guard (bad.stats.refused == s.stats.refused+1 &&
    bad.stats.refusal == some (.invalidArgument "invalid local panel path"))
  let .job (.effect "paste" ack) ← nextAction bad now | none
  let .job (.effect "failed" ack) ← nextAction (← (ack none).toOption) now | none
  let .poll _ _ ← nextAction (← (ack none).toOption) now | none
  let .job (.effect "paste" ack) ← nextAction (← (submitted .empty).toOption) now | none
  let .transfer (.pollPanel 1) 160 probe ← nextAction (← (ack none).toOption) now | none
  let .poll 16 wake ← nextAction (← (probe .empty).toOption) now | none
  let late := now + 1000000000
  let .transfer (.pollPanel 1) 160 receive ← nextAction (← (wake none late).toOption) late | none
  for (reply,result) in [(packet "LPN1" 2 2 1 "/chosen".toUTF8,"/chosen"),
      (packet "LPN1" 2 3 1,"cancelled"),(packet "LPN1" 2 4 1,"failed")] do
    let .job (.effect value _) ← nextAction (← (receive reply).toOption) late | none
    guard (value == result)
  let .poll 16 close ← nextAction (← (receive .empty).toOption) late | none
  let .transfer (.revoke cancel) 0 done ← nextAction
    (← (close (some (((Bytes.Writer.empty 128).u32le 4).zeros 124).bytes) late).toOption) late | none
  guard (cancel.bytes == packet "LPN1" 2 1 1 && !(done "x".toUTF8).isOk)
  let .done _ ← nextAction (← (done .empty).toOption) late | none
  return ()

/-! ## Paste into a text field -/

private def fieldProgram (secure : Bool) : Program String String String Unit where
  init := ("",[])
  update s _ := (s,[.app s])
  scene s := Window "Field" (if secure then SecureField "Field" ⟨s,id⟩ else TextField "Field" ⟨s,id⟩)

private abbrev F := Loop.State String String String Unit Nat hostLimits

/-- A key press as the shim records it. -/
private def key (code flags : UInt32) (text : String) : ByteArray :=
  let w := ((((Bytes.Writer.empty 128).u32le 14).u32le code).u32le flags).zeros 28 |>.u32le text.utf8ByteSize.toUInt32
  ((w.zeros 4).append text.toUTF8 |>.zeros (80-text.utf8ByteSize)).bytes

private def command : UInt32 := 0x100000
private def pasteKey := key 9 command "v"

/-- The next action that a host has to answer in one of these tests. Everything else gets the answer that a
window without faults gives. The state that planned it comes with it. -/
private def settled (state : F) (time : Instant) :
    Option (Loop.Action String String Unit Nat (Result F) × F) := do
  let mut s := state
  for _ in [:40] do
    match ← (s.plan time).toOption with
    | .advance next | .configure _ next => s ← next.toOption
    | .present _ sent => s ← (sent time).toOption
    | .ime _ told | .pointer _ told => s ← (told true).toOption
    | act => return (act,s)
  none

private def settle (s : F) (time : Instant) := (settled s time).map (·.1)

/-- Answer every effect of the program, up to the next wait. Its log comes back, oldest first. -/
private def rest (state : F) (time : Instant) : Option (List String × F) := do
  let mut s := state
  let mut log := []
  for _ in [:10] do
    match ← settled s time with
    | (.job (.effect e ack),_) => log := log ++ [e]; s ← (ack none).toOption
    | (.poll ..,now) => return (log,now)
    | _ => none
  none

private def press (s : F) (record : ByteArray) (time : Instant) : Option F := do
  let .poll _ resume ← settle s time | none
  (resume (some record) time).toOption

/-- An open window with the keyboard in its field. -/
private def focused (fonts : LayoutFonts hostLimits) (secure := false) (board := true)
    (stopAfter : Option Duration := none) : Option F := do
  let s : F ← (Loop.start (fieldProgram secure) {backend := {fonts,controlMotion := false},size := ⟨64,32⟩,stopAfter}
    (services := {pasteboard := board})).toOption
  let .openWindow _ _ _ next ← (s.plan epoch).toOption | none
  let s ← press (← next.toOption) (eventBytes 1) epoch
  press s (key 48 0 "\t") epoch

/-- Press ⌘V, check the read that this asks for, and go on with this answer. -/
private def paste (s : F) (serial : UInt32) (answer : ByteArray) (time := epoch) : Option (Result F) := do
  let .transfer (.submit read) budget resume ← settle (← press s pasteKey time) time | none
  guard (read.bytes == packet "LPB1" 1 0 serial && read.deadline.isNone && budget == 40)
  return resume answer

private def fieldPastes (fonts : LayoutFonts hostLimits) (secure : Bool) : Option Unit := do
  let start ← focused fonts secure
  let s ← (← paste start 1 (packet "LPB1" 1 2 1 "né".toUTF8)).toOption
  guard (s.texts.map (·.2) == ["né"] && s.queued.isEmpty && !s.reading)
  let (log,s) ← rest s epoch
  -- The program hears of the change once. The next paste has a serial and a ticket of its own.
  guard (log == ["né"] && s.texts.isEmpty && s.stats.refused == 0)
  let next ← (← paste s 2 (packet "LPB1" 1 2 2 "x\ny".toUTF8)).toOption
  guard (next.texts.map (·.1) != [0])
  let (log,s) ← rest next epoch
  guard (log == ["néx y"] && s.stats.refused == 0)
  -- Copy and cut of the last letter. A secret text never gets to the pasteboard.
  let chosen ← press s (key 123 0x20000 "\uf702") epoch
  for (code,letter) in [((8 : UInt32),"c"),(7,"x")] do
    let sent ← press chosen (key code command letter) epoch
    if secure then
      let (log,_) ← rest sent epoch
      guard log.isEmpty
    else
      let .transfer (.submit write) _ done ← settle sent epoch | none
      guard (write.bytes == packet "LPB1" 2 0 3 "y".toUTF8 (epoch+10))
      let (log,s) ← rest (← (done (packet "LPB1" 2 2 3)).toOption) epoch
      guard (log == if letter == "x" then ["néx "] else [])
      guard (s.stats.refused == 0)

/-- Every end of a read but a text. The field stays as it is, the program hears nothing, and the next paste
works. -/
private def fieldEnds (fonts : LayoutFonts hostLimits) : Option Unit := do
  let start ← focused fonts
  -- An empty text; cancelled; and what the shim says for no text and for too much of it.
  for (status,refused) in [((2 : UInt32),0),(3,0),(4,1)] do
    let s ← (← paste start 1 (packet "LPB1" 1 status 1)).toOption
    let (log,s) ← rest s epoch
    guard (log.isEmpty && !s.reading && s.texts.isEmpty && s.stats.refused == refused)
    guard (s.stats.refusal == if refused == 0 then none else some Loop.noText)
    let (log,_) ← rest (← (← paste s 2 (packet "LPB1" 1 2 2 "again".toUTF8)).toOption) epoch
    guard (log == ["again"])
  -- Records that the shim never makes end the run, as they do for a paste by the program.
  for bad in [packet "LPB1" 1 2 1 ⟨#[0xff]⟩,packet "LPB1" 1 2 1 "123456789".toUTF8,packet "LPB1" 1 2 2 "x".toUTF8,
      packet "LPB1" 2 2 1,.empty] do
    guard !(← paste start 1 bad).isOk
  -- A program that did not turn the pasteboard on.
  let (log,s) ← rest (← press (← focused fonts (board := false)) pasteKey epoch) epoch
  guard (log.isEmpty && s.stats.refused == 1 && s.stats.refusal == some (.unsupported "AppKit pasteboard"))
  -- The window closes between the read and its delivery.
  let closing ← focused fonts (stopAfter := some 100)
  let s ← (← paste closing 1 (packet "LPB1" 1 2 1 "late".toUTF8)).toOption
  guard (s.texts.length == 1)
  let .done stats ← settle s (epoch+100) | none
  guard (stats.code == 0 && stats.refused == 0)
  -- The window closes before the key is handled, so nothing is read.
  let .done stats ← settle (← press closing pasteKey epoch) (epoch+100) | none
  guard (stats.code == 0 && stats.refused == 0)

/-- Two windows, each with a loop of its own, that wait for the pasteboard at the same time. -/
private def fieldWindows (fonts : LayoutFonts hostLimits) : Option Unit := do
  let read := fun (s : F) => do
    let .transfer (.submit _) _ resume ← settle (← press s pasteKey epoch) epoch | none
    return resume
  let a ← read (← focused fonts)
  let b ← read (← focused fonts true)
  let (second,b) ← rest (← (b (packet "LPB1" 1 2 1 "two".toUTF8)).toOption) epoch
  let (first,a) ← rest (← (a (packet "LPB1" 1 2 1 "one".toUTF8)).toOption) epoch
  guard (first == ["one"] && second == ["two"])
  -- The end of one is nothing to the other.
  let .poll _ close ← settle b epoch | none
  let .done _ ← settle (← (close (some (((Bytes.Writer.empty 128).u32le 4).zeros 124).bytes) epoch).toOption) epoch | none
  let (log,_) ← rest (← (← paste a 2 (packet "LPB1" 1 2 2 "!".toUTF8)).toOption) epoch
  guard (log == ["one!"])

/-- A host whose world is its clock. It takes `delay` for a pasteboard call and gives this answer. -/
private def slow (delay : Nat) (answer : Result ByteArray) :
    Loop.Observation.Driver Nat String String Unit Nat where
  ops := {
    now := get
    openWindow := fun _ _ _ => pure (),closeWindow := pure (),configure := fun _ => pure ()
    next := fun _ => pure none,present := fun _ _ _ => pure (),readback := fun _ _ _ => pure .empty
    jobs := {
      effect := fun _ => pure none,launch := fun _ => pure 0,check := fun _ => pure none,cancel := fun _ => pure ()} }
  service := none
  transfer := some fun _ _ => do
    modify (· + delay)
    match answer with
    | .ok bytes => return bytes
    | .error e => throw e
  accessibility := none
  surfaces := none

/-- One real turn that pastes, on a host that takes `delay`. The turn is over when the host returns, whatever it
returns, and only a reply that the slot takes gives a next state. -/
private def timed (fonts : LayoutFonts hostLimits) (delay : Nat) : Option Unit := do
  let (.transfer (.submit _) budget _,s) ← settled (← press (← focused fonts) pasteKey epoch) epoch | none
  let turn := fun answer => (slow delay answer).perform s epoch
  let full := "12345678".toUTF8
  let record := (⟨.read,1,.success full⟩ : Transfer.Reply).record
  -- The largest text that the limits allow fills the budget.
  guard (record == packet "LPB1" 1 2 1 full && record.size == budget.toNat)
  let .ok (.ok (.inr n)) after := turn (.ok record) | none
  guard (after == epoch+delay && n.texts.map (·.2) == ["12345678"] && !n.reading && n.stats.refused == 0)
  let .ok (.ok (.inr n)) after := turn (.ok (packet "LPB1" 1 4 1)) | none
  guard (after == epoch+delay && n.texts.isEmpty && !n.reading && n.stats.refused == 1)
  for (bad,reason) in [(record.push 0,"oversized transfer reply"),(packet "LPB1" 1 2 0 full,"")] do
    let .ok (.error e) after := turn (.ok bad) | none
    guard (after == epoch+delay && (reason.isEmpty || e == .protocol "AppKit" reason))
  let .error e after := turn (.error (.unsupported "no main thread")) | none
  guard (after == epoch+delay && e == .unsupported "no main thread")

/-! ## Answers of the pasteboard, variant by variant (docs/readers-mac.md)

The bytes are written by hand, field by field as the C header declares them. -/

/-- An answer: "LPB1", operation, status, length, serial and eight bytes of zero, and then the text. -/
private def answer (op status length serial : Nat) (text : List UInt8 := []) (magic : List Nat := [0x4c,0x50,0x42,0x31])
    (reserved : Nat := 0) : ByteArray :=
  let word := Tests.Fuzz.Common.put false
  Tests.Fuzz.Common.bytesOf magic ++ word 4 op ++ word 4 status ++ word 4 length ++ word 8 serial ++
    word 8 reserved ++ text.toByteArray

private def refusal {α : Type} : Result α → Option Error
  | .ok _ => none
  | .error e => some e

private def wire (text : String) : Option Error := some (.protocol "AppKit transfer" text)

/-- The size of a word. A constant, so that it is made once and not at each call. -/
@[noinline] private def wordSize : Nat := 2^32

/-- The answers to a read that are refused for another reason than they should be, or not at all. -/
private def answers (serial : Nat) : List String := Id.run do
  let .ok c := Transfer.sample lim .initial epoch epoch | return ["clock"]
  let .ok (waiting,_) := board.dispatch c {read with request := .clipboardRead id} | return ["read"]
  let mut wrong := []
  let mut tests : List (String × ByteArray × Option Error) := []
  -- "né" is three bytes.
  let text : List UInt8 := [0x6e,0xc3,0xa9]
  let good := answer 1 2 3 serial text
  -- Before the end of the header a field is missing, and after it the length says more than there is.
  for n in [:good.size] do
    let want := if n < 32 then some (.malformed "AppKit transfer" (n/4*4) s!"need 4 byte(s), {n%4} left")
      else wire "invalid header"
    tests := (s!"the first {n} bytes",good.extract 0 n,want) :: tests
  for n in [0,2,4,0xffffffff,0x80000003] do tests := (s!"length {n}",answer 1 2 n serial text,wire "invalid header") :: tests
  tests := tests ++ [("as it should be",good,none),("a byte more",good.push 0,wire "invalid header"),
    ("two answers",answer 1 2 0 serial ++ answer 1 2 0 serial,wire "invalid header"),("serial 0",answer 1 2 3 0 text,wire "invalid header")]
  for i in [:8] do
    tests := (s!"reserved byte {i}",answer 1 2 3 serial text (reserved := 256^i),wire "invalid header") :: tests
  for op in [0,3,4,0x100,0x1000000,0xffffffff] do
    tests := (s!"operation {op}",answer op 2 3 serial text,wire "unknown operation") :: tests
  for magic in [[0x31,0x42,0x50,0x4c],[0x4c,0x50,0x42,0x32],[0,0,0,0]] do
    tests := (s!"magic {magic}",answer 1 2 3 serial text magic,wire "unknown operation") :: tests
  -- The answer of a panel is one, but not for this reader.
  tests := ("a panel",answer 1 2 3 serial text [0x4c,0x50,0x4e,0x31],some (.protocol "pasteboard" "unexpected service")) :: tests
  for status in [0,1,5,0x102,0xffffffff] do
    tests := (s!"status {status}",answer 1 status 0 serial,wire "unknown status") ::
      (s!"status {status} with a text",answer 1 status 3 serial text,wire "unexpected payload") :: tests
  for status in [3,4] do
    tests := (s!"status {status}",answer 1 status 0 serial,none) ::
      (s!"status {status} with a text",answer 1 status 3 serial text,wire "unexpected payload") :: tests
  tests := tests ++ [("a write with a text",answer 2 2 3 serial text,wire "unexpected payload"),
    ("a write",answer 2 2 0 serial,some (.protocol "pasteboard" "operation mismatch")),
    ("a later answer",answer 1 2 3 (serial+1) text,some (.protocol "pasteboard" "future reply")),
    ("another high half",answer 1 2 3 (serial+wordSize) text,some (.protocol "pasteboard" "future reply"))]
  -- The limits are 8 bytes of text and 64 of everything.
  let long := fun n => List.replicate n (0x61 : UInt8)
  tests := tests ++ [("8 bytes",answer 1 2 8 serial (long 8),none),
    ("9 bytes",answer 1 2 9 serial (long 9),some (.limitExceeded .clipboard 9 8)),
    ("64 bytes",answer 1 2 32 serial (long 32),some (.limitExceeded .clipboard 32 8)),
    ("65 bytes",answer 1 2 33 serial (long 33),some (.limitExceeded .displayReply 65 64))]
  -- A text is UTF-8, and may have a zero in it. Overlong, a surrogate, too large, cut short, UTF-16.
  for bytes in [[],[0],[0x61,0,0x62],[0xf4,0x8f,0xbf,0xbf]] do
    tests := (s!"text {bytes}",answer 1 2 bytes.length serial bytes,none) :: tests
  for bytes in [[0xc0,0x80],[0xed,0xa0,0x80],[0xf4,0x90,0x80,0x80],[0xc3],[0x61,0xe2,0x82],[0xff,0xfe,0x61,0]] do
    tests := (s!"text {bytes}",answer 1 2 bytes.length serial bytes,some (.malformed "clipboard" 0 "invalid UTF-8")) :: tests
  for (what,b,want) in tests do
    if refusal (waiting.receive b) != want then wrong := s!"{what}: {repr (refusal (waiting.receive b))}" :: wrong
  -- What is accepted has its text, and frees the slot.
  if !(waiting.receive good matches .ok (_,some (.pasted "né"))) then wrong := "the text" :: wrong
  if !(waiting.receive (answer 1 2 3 serial [0x61,0,0x62]) matches .ok (_,some (.pasted "a\x00b"))) then
    wrong := "the text with a zero" :: wrong
  return wrong

/-- The limit of the whole answer, where the text is within its own, and the limits of the text by itself. -/
private def replyLimit (size : Nat) : Bool :=
  let b := answer 1 2 8 1 (List.replicate 8 0x61)
  b.size == size && (Transfer.decode {lim with displayReply := size} b).isOk &&
    refusal (Transfer.decode {lim with displayReply := size-1} b) == some (.limitExceeded .displayReply size (size-1)) &&
    -- 8 bytes for the pasteboard and 32 for a panel.
    refusal (Transfer.decode lim (answer 1 2 9 1 (List.replicate 9 0x61))) == some (.limitExceeded .clipboard 9 8) &&
    [32,33].map (fun n => refusal (Transfer.decode {lim with displayReply := 99}
      (answer 1 2 n 1 (List.replicate n 0x61) [0x4c,0x50,0x4e,0x31]))) ==
      [none,some (.limitExceeded .paragraphBytes 33 32)]

/-- The same through the loop: a bad answer ends the run with its reason. An answer without a text does not, and a
program is not told of it. -/
private def replies (fonts : LayoutFonts hostLimits) : Option Unit := do
  let start ← focused fonts
  let good := answer 1 2 3 1 [0x6e,0xc3,0xa9]
  let (["né"],s) ← rest (← (← paste start 1 good).toOption) epoch | none
  -- The run asks again with the serial 2. The answer from before, and one that nobody has asked for.
  guard (refusal (← paste s 2 good) == some (.protocol "AppKit" "missing pasteboard reply"))
  guard (refusal (← paste s 2 (answer 1 2 3 3 [0x6e,0xc3,0xa9])) == some (.protocol "pasteboard" "future reply"))
  let (["néné"],_) ← rest (← (← paste s 2 (answer 1 2 3 2 [0x6e,0xc3,0xa9])).toOption) epoch | none
  for n in [:32] do
    guard (refusal (← paste start 1 (good.extract 0 n)) ==
      some (.malformed "AppKit transfer" (n/4*4) s!"need 4 byte(s), {n%4} left"))
  for b in [good.extract 0 34,answer 1 2 0xffffffff 1 [0x61],good.push 0] do
    guard (refusal (← paste start 1 b) == wire "invalid header")
  -- The native code gets room for 40 bytes. More of them are not looked at.
  guard (refusal (← paste start 1 (answer 1 2 8 1 (List.replicate 8 0x61))) == none)
  guard (refusal (← paste start 1 (answer 1 2 9 1 (List.replicate 9 0x61))) ==
    some (.protocol "AppKit" "oversized transfer reply"))
  let now := epoch + 11
  let .transfer (.submit first) _ copied ← nextAction (← clicked fonts) now | none
  guard (first.op == .write && refusal (copied (good.extract 0 31)) ==
    some (.malformed "AppKit transfer" 28 "need 4 byte(s), 3 left"))
  -- A copy that succeeded, was cancelled or failed: the program goes on, and nothing is counted.
  for status in [2,3,4] do
    let s ← (copied (answer 2 status 0 1)).toOption
    let .transfer (.submit second) _ pasted ← nextAction s now | none
    guard (second.op == .read && s.stats.refused == 0)
    -- The panel is the last request. Then the program hears of a text, and of nothing when there was none.
    let t ← (pasted (answer 1 2 1 2 [0x70])).toOption
    let .transfer (.submit _) _ opened ← nextAction t now | none
    let .job (.effect "p" _) ← nextAction (← (opened .empty).toOption) now | none
    for none_ in [3,4] do
      let t ← (pasted (answer 1 none_ 0 2)).toOption
      guard (t.stats.refused == 0 && t.stats.refusal.isNone)
      let .transfer (.submit third) _ opened ← nextAction t now | none
      guard (third.op == .panel .saveFile)
      let .poll 16 _ ← nextAction (← (opened .empty).toOption) now | none

/-! ### The key behind a field paste (Plan.md §4.11 C-1; `Spec.mac_paste_key`) -/

/-- Play these records. The pasteboard always has the text "p". How often was it read, and what did the program
hear? -/
private def reads (state : F) (records : List ByteArray) : Option (Nat × List String) := do
  let mut s := state
  let mut count := 0
  let mut log := []
  for record in records do
    s ← press s record epoch
    for _ in [:8] do
      match ← settled s epoch with
      | (.transfer (.submit read) _ resume,_) =>
        guard (read.op matches .read)
        count := count+1
        s ← (resume (packet "LPB1" 1 2 count.toUInt32 "p".toUTF8)).toOption
      | (.job (.effect e ack),_) => log := log ++ [e]; s ← (ack none).toOption
      | (.poll ..,now) => s := now; break
      | _ => none
  return (count,log)

/-- One press of the paste key is one read. Each script stands beside one that differs in one place. -/
private def pasteKeys (fonts : LayoutFonts hostLimits) : Option Unit := do
  let start ← focused fonts
  let letter := key 9 0 "v"
  let other := key 8 command "c"
  guard ((← reads start [pasteKey]) == (1,["p"]))
  guard ((← reads start [letter]) == (0,["v"]))
  guard ((← reads start [other]) == (0,[]))
  guard ((← reads start [pasteKey,other,key 123 0 "\uf702"]) == (1,["p"]))
  guard ((← reads start [pasteKey,letter,pasteKey]) == (2,["p","pv","pvp"]))
  -- The same key without a field that has the keyboard.
  let s : F ← (Loop.start (fieldProgram false) {backend := {fonts,controlMotion := false},size := ⟨64,32⟩}
    (services := {pasteboard := true})).toOption
  let .openWindow _ _ _ next ← (s.plan epoch).toOption | none
  let plain ← press (← next.toOption) (eventBytes 1) epoch
  guard ((← reads plain [pasteKey]) == (0,[]))

/-- Independent wire, authorization, cancellation and provenance checks. -/
def suite : Suite where
  name := "mac.transfers"
  run := do
    let a ← expect "activation origin, expiry, overflow and receipt integrity" authority
    let b ← expect "bounded copy and native deadline" copying
    let c ← expect "explicit read, exact UTF-8 and late paste replies" pasting
    let d ← expect "file, directory and save grants preserve provenance" selection
    let e ← expect "user cancellation, refusal, revocation and serial reuse protection" cancellations
    let f ← expect "invalid paths, modes, sizes and truncated frames" invalid
    let h ← expect "file types in the packet, in the grant, and lists that are refused" types
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse hostLimits bytes | return ← expect "AppKit transfer font" false
    let g ← expect "live activation, bounded replies, panel grant and close while pending"
      (scheduling (.single face)).isSome
    let i ← expect "paste, copy and cut in a text field" (fieldPastes (.single face) false).isSome
    let j ← expect "a secure field takes a paste and gives nothing away" (fieldPastes (.single face) true).isSome
    let k ← expect "every end of a read for a text field" (fieldEnds (.single face)).isSome
    let l ← expect "two windows that paste at the same time" (fieldWindows (.single face)).isSome
    let m ← expect "a paste is over when the host returns, at once and after an hour"
      ([0,1,3600000000000].all fun delay => (timed (.single face) delay).isSome)
    let wrong := answers 1
    let n ← expect s!"answers of the pasteboard, byte by byte: {wrong}" wrong.isEmpty
    let o ← expect "an answer as long as the limit" (replyLimit 40)
    let p ← expect "bad answers and answers without a text, in the loop" (replies (.single face)).isSome
    let q ← expect "one read for one press of the paste key" (pasteKeys (.single face)).isSome
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q

end Tests.Mac.Transfers

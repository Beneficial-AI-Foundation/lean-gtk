import LeanGtk.Backend.Mac.Loop
import LeanGtk.View.Primitives
import LeanGtk.Backend.Mac.Panels
import Tests.Kit.Suite

/-! # Private AppKit transfer ABI and authority tests (Plan.md §3.4, §4.11 C-1, C-3) -/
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
    |>.zeros 8 |>.u32le (if tag == 1 then 64 else 0) |>.zeros 92).bytes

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
    return a+b+c+d+e+f+g+h

end Tests.Mac.Transfers

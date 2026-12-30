import LeanGtk.App.Hello
import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.View.DragDrop
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # Byte-to-runtime X11 transcripts (Plan.md §3.3, §4.10) -/

namespace Tests.X11.Multi
open LeanGtk LeanGtk.X11

-- Packed TrueColor with two keycodes, as in Tests.X11.Session.
private def packet : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0,
     7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0,
     3,0,255,255, 1,1,0,1, 32,32,8,9, 0,0,0,0,
     88,89,90,0,
     24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0,
     53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def lim := {Limits.default with eventQueue := 18, msgsPerFrame := 1, displayReply := 2048}
private abbrev S := X11.Multi.State Nat Nat Nat Nat lim
private abbrev Fonts := LayoutFonts lim

private def config (fonts : Fonts) : X11.Backend.Config Nat lim :=
  {startup := {title := "Test",size := ⟨32,32⟩},fonts,quantum := 3,host.interval := 20}


private abbrev App := Program Nat Nat Nat Nat
private abbrev Owner := WindowRoster.Owner
private def a : Owner := ⟨.main,1⟩
private def b : Owner := ⟨.named "aux",1⟩

private def counter : App where
  init := (0,[.app 100,.task ⟨fun _ => 3⟩])
  update i n := (n+i,[.app (n+i)])
  scene n := (Window (toString n) (Button (toString n) 1)).addWindow b.key
    s!"Second {n}" (Button (toString n) 2) {initial := some ⟨24,20⟩}
  onEffect _ r := some r

private def frame (bytes : Array UInt8) : ByteArray := ⟨bytes ++ Array.replicate (32-bytes.size) 0⟩

-- Nine atoms, no BIG extension, resource property or RandR, keys and modifiers.
private def keyboardSetup (symbols : List UInt32) : ByteArray := Id.run do
  let mut bytes := packet
  for n in [1:10] do
    bytes := bytes ++ frame #[1,0,n.toUInt8,0,0,0,0,0,100+n.toUInt8]
  return bytes ++ frame #[1,0,10] ++ frame #[1,0,11] ++ frame #[1,0,12] ++ frame #[1,2,13,0,4] ++
    (Wire.Values.ofList 0 symbols).words ++ frame #[1,0,14]

private def handshake := keyboardSetup [97,65,98,66]

private structure Round where
  state : S
  wire : ByteArray := {}
  outputs : Array (Windows.Output Nat Nat) := #[]
  uploads : Array Owner := #[]
  wake : Option Instant := none
  exit : Option UInt32 := none

private def send (s : S) (input : X11.Multi.Input Nat Nat) : Option Round := do
  let mut r : Round := {state := s}
  let mut event := input
  for _ in [:200] do
    let (next,o) ← (LeanGtk.X11.Multi.step r.state event).toOption
    guard (o.display.size ≤ lim.displayReply && o.outputs.size ≤ 3)
    guard (o.outputs.all fun x => x.exit.isNone && x.errors.isEmpty &&
      x.frames.all (·.present.isEmpty))
    r := ⟨next,r.wire ++ o.display,r.outputs ++ o.outputs,r.uploads ++ o.uploadedOwners,o.wakeAt,o.exit⟩
    if !o.more then return r
    guard (o.readLimit == 0)
    event := .pump
  none

private def serial (s : S) := (s.session.map fun w => (w.client.seq.next-1).toUInt8).getD 0

-- Respond to each GetInputFocus after the client has flushed it.
private def settle (initial : Round) : Option Round := do
  let mut r := initial
  for _ in [:100] do
    let wire ← r.state.session
    if wire.client.closed || !wire.client.seq.pending.getLast?.any (·.opcode == 43) then return r
    let t ← send r.state (.display (frame #[1,0,serial r.state]))
    r := ⟨t.state,r.wire ++ t.wire,r.outputs ++ t.outputs,r.uploads ++ t.uploads,t.wake,t.exit⟩
  none

private def step (s : S) (input : X11.Multi.Input Nat Nat) : Option Round := send s input >>= settle

private def opening (fonts : Fonts) (p := counter) : Option Round := do
  let (s,hello) ← (X11.Multi.start p (config fonts) (now := 1000)).toOption
  guard (hello.display[0]? == some 108)
  let frag ← send s (.display (handshake.extract 0 5))
  guard (frag.state.buffered == 5 && frag.wire.isEmpty)
  send frag.state (.display (handshake.extract 5 handshake.size))

private def Round.effects (r : Round) := r.outputs.toList.flatMap (·.effects)
private def Round.model (r : Round) := r.state.runtime.map (·.state.model)


-- Decode this fixture's small core requests. Check drawable, GC, depth
-- and reconstruct each initial image across all chunks and barriers.
private def pixels (bytes : ByteArray) : Option (ByteArray × ByteArray) := do
  let mut pos := 0
  let mut left := ByteArray.empty
  let mut right := ByteArray.empty
  for _ in [:bytes.size/4+1] do
    if pos == bytes.size then return (left,right)
    let stop := pos + 4*((← bytes[pos+2]?).toNat + 256*(← bytes[pos+3]?).toNat)
    guard (pos < stop && stop ≤ bytes.size)
    if bytes[pos]? == some 72 then
      let id ← bytes[pos+4]?
      guard ((id == 0 || id == 2) && bytes[pos+8]? == some (id+1) &&
        bytes[pos+1]? == some 2 && bytes[pos+21]? == some 24)
      let data := bytes.extract (pos+24) stop
      if id == 0 then left := left ++ data else right := right ++ data
    pos := stop
  none

private def initial (fonts : Fonts) : Bool := Id.run do
  let some first := opening fonts | return false
  let some w := first.state.session | return false
  let some ready := settle first | return false
  let some rt := ready.state.runtime | return false
  let some x := rt.state.lookup a.key | return false
  let some y := rt.state.lookup b.key | return false
  let some left := x.front | return false
  let some right := y.front | return false
  let some (l,r) := pixels ready.wire | return false
  let some idle := send ready.state .pump | return false
  return w.client.seq.locked && w.pending == 2 && first.uploads.isEmpty &&
    ready.uploads == #[a,b] && ready.effects == [(a,0,100)] && ready.state.epoch == 1000 &&
    left.surface.w == 32 && right.surface.w == 24 && x.cfg.controlMotion && y.cfg.controlMotion &&
    l == PixelFormat.bgrx.toServerRow left.surface.bytes &&
    r == PixelFormat.bgrx.toServerRow right.surface.bytes &&
    idle.outputs.isEmpty && idle.wire.isEmpty && idle.wake.isNone

private def click (s : S) : ByteArray :=
  let pointer := fun tag ms => frame #[tag,1,serial s,0,ms,0,0,0,
    42,0,0,0, 2,0,32,0, 0,0,0,0, 3,0,3,0, 3,0,3,0, 0,0,1,0]
  pointer 4 100 ++ pointer 5 101

private def updates (fonts : Fonts) : Bool := Id.run do
  let some ready := opening fonts >>= settle | return false
  let some r := step ready.state (.display (click ready.state)) | return false
  let some ignored := step r.state (.effectDone a 1 1000) | return false
  let some reply := step ignored.state (.effectDone b 1 10) | return false
  let some again := step reply.state (.effectDone b 1 10) | return false
  let some task := step again.state (.taskDone a 0 3) | return false
  return r.effects == [(b,1,2)] && r.uploads.contains a && r.uploads.contains b &&
    ignored.model == some 2 && reply.effects == [(b,2,12)] && again.model == some 12 &&
    task.model == some 15 && task.effects == [(a,3,15)]

private def retirement (fonts : Fonts) : Bool := Id.run do
  let some ready := opening fonts >>= settle | return false
  let some r := step ready.state (.display (click ready.state)) | return false
  let close := frame #[161,32,serial r.state,0,2,0,32,0,101,0,0,0,102]
  let some one := send r.state (.display close) | return false
  let some queued := send one.state (.reopen b.key) | return false
  let some fresh := settle queued | return false
  let some old := step fresh.state (.effectDone b 1 999) | return false
  let some closing := send old.state .quit | return false
  let some done := settle closing | return false
  let #[owner] := fresh.uploads | return false
  let some runtime := fresh.state.runtime | return false
  return !one.state.closing && one.outputs.any (·.removed.contains b) &&
    queued.wire.isEmpty && owner.key == b.key && owner.birth > b.birth &&
    runtime.state.roster.owner? b.key == some owner && old.model == some 2 &&
    old.outputs.all (·.records.isEmpty) && closing.state.closing && closing.exit.isNone &&
    closing.outputs.any (·.cancelTasks.contains (a,0)) &&
    done.exit == some 0 && done.state.session.any (·.client.closed)


-- The number of the last request in two bytes, for transcripts with more than 255 requests.
private def number16 (s : S) : UInt8 × UInt8 :=
  let n := (s.session.map fun w => w.client.seq.next-1).getD 0
  (n.toUInt8,(n/256).toUInt8)

private def settleLong (initial : Round) : Option Round := do
  let mut r := initial
  for _ in [:100] do
    let wire ← r.state.session
    if !wire.client.seq.pending.getLast?.any (·.opcode == 43) then return r
    let (lo,hi) := number16 r.state
    let t ← send r.state (.display (frame #[1,0,lo,hi]))
    r := ⟨t.state,r.wire ++ t.wire,r.outputs ++ t.outputs,r.uploads ++ t.uploads,t.wake,t.exit⟩
  none

-- The window that the requests create.
private def created (wire : ByteArray) : Option ByteArray := do
  let mut pos := 0
  for _ in [:wire.size/4+1] do
    let stop := pos + 4*((← wire[pos+2]?).toNat + 256*(← wire[pos+3]?).toNat)
    guard (pos < stop && stop ≤ wire.size)
    if wire[pos]? == some 1 then return wire.extract (pos+4) (pos+8)
    pos := stop
  none

/-- The server closes the second window and the program opens it again, `rounds` times at one reading of the clock.
Each window is new, and afterwards the session holds as many identifiers, windows, requests, waiting commands and bytes
as after the first round. Mutation: `Ids` that do not forget a destroyed window. -/
private def cycles (fonts : Fonts) (rounds : Nat) : Bool := Option.isSome do
  let mut r ← opening fonts >>= settle
  let mut window : ByteArray := ⟨#[2,0,32,0]⟩
  let mut births : List Nat := []
  let mut kept : List (List Nat) := []
  for _ in [:rounds] do
    let (lo,hi) := number16 r.state
    let closed ← send r.state (.display
      (frame (#[161,32,lo,hi] ++ window.data ++ #[101,0,0,0,102]))) >>= settleLong
    guard (closed.outputs.any (·.removed.any (·.key == b.key)))
    r ← send closed.state (.reopen b.key) >>= settleLong
    window ← created r.wire
    let owner ← (← r.state.runtime).state.roster.owner? b.key
    births := owner.birth :: births
    let wire ← r.state.session
    kept := [wire.client.ids.rows.length,(← r.state.runtime).state.roster.owners.length,wire.pending,
      wire.client.seq.pending.length,(← r.state.runtime).waiting.length,r.state.buffered] :: kept
  guard (births.length == rounds && births.Pairwise (· > ·))
  guard (kept.all (some · == kept.getLast?))
  guard (r.state.epoch == 1000 && !r.state.closing)

private def clock (fonts : Fonts) : Bool := Id.run do
  let p := {counter with init := (0,[.after 7 3]),subscriptions := fun _ => [.frames (fun _ => 4)]}
  let some ready := opening fonts p >>= settle | return false
  let some early := step ready.state (.clock 1006) | return false
  let some timer := step early.state (.clock 1007) | return false
  let some tick := step timer.state (.clock 1020) | return false
  let some bye := send tick.state .disconnected | return false
  return ready.wake == some 1007 && early.wake == some 1007 &&
    timer.wake == some 1020 && timer.model == some 3 &&
    tick.model == some 7 && tick.wake == some 1040 &&
    bye.exit == some 1 && bye.wire.isEmpty && bye.state.closing

private def pressure (fonts : Fonts) : Bool := Id.run do
  let p := {counter with
    init := (0,[])
    update := fun m n => (n+m,[.app m])
    subscriptions := fun _ => (List.range 20).map fun i => .rawKeys (fun _ => i+1)}
  let some ready := opening fonts p >>= settle | return false
  let key := frame #[2,8,serial ready.state,0,0,0,0,0,42,0,0,0,2,0,32,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  let some pre := send ready.state (.display (key.extract 0 11)) | return false
  let some r := step pre.state (.display (key.extract 11 32)) | return false
  let some c := step r.state (.acknowledge b 0) | return false
  let some d := step c.state (.acknowledge b 1) | return false
  let [(o,e),(q,f)] := r.outputs.toList.flatMap (·.events) | return false
  let .key _ := e.raw | return false
  return pre.state.buffered == 11 && pre.outputs.isEmpty && o == b && q == b &&
    !e.synthetic && !f.synthetic && f.raw == .text (.commit "a") &&
    r.model == some 210 && r.effects.length == 18 && c.effects.length == 1 &&
    r.effects ++ c.effects ++ d.effects == (List.range 20).map (fun i => (b,i,i+1)) &&
    !(LeanGtk.X11.Multi.step d.state (.display ⟨Array.replicate 2049 0⟩)).isOk

private def single (fonts : Fonts) : Bool := Id.run do
  let p := {counter with scene := fun _ => Window "Test" (Button "X" 1)}
  let (s,_) ← match X11.Multi.start p (config fonts) with
    | .ok pair => pure pair
    | .error _ => return false
  let .ok (busy,out) := LeanGtk.X11.Multi.step s (.display handshake) | return false
  let some ready := send busy .pump >>= settle | return false
  return out.more && !(LeanGtk.X11.Multi.step busy (.clock 10)).isOk && ready.uploads == #[a] &&
    ready.effects == [(a,0,100)] && ready.wake.isNone

private def denials (r : Round) : List Owner :=
  r.outputs.toList.flatMap fun out => out.records.toList.filterMap fun (o,receipt) =>
    match receipt.request with
    | .denied _ => some o
    | _ => none

-- Withhold the first selection atom reply. Each deadline must unblock
-- exactly one slot. The application effect behind the second read must
-- retain both its source owner and its place in the command sequence.
private def clipboardPressure (fonts : Fonts) : Bool := Id.run do
  let p := {counter with init := (0,[.clipboardRead (fun _ => 11),
    .clipboardRead (fun _ => 22),.app 42])}
  let some ready := opening fonts p >>= settle | return false
  let some rt := ready.state.runtime | return false
  let deadline := 1000 + lim.activationWindow
  let some early := step ready.state (.clock (deadline - 1)) | return false
  let some first := step early.state (.clock deadline) | return false
  let some second := step first.state (.clock (deadline + lim.activationWindow)) | return false
  let some quiet := step second.state .pump | return false
  return ready.wake == some deadline && rt.clipboard.any (·.1 == a) && rt.pending.length == 2 &&
    !(rt.completeClipboard b (some 9)).isOk && ready.effects.isEmpty &&
    early.wake == some deadline && (denials early).isEmpty && denials first == [a] &&
    first.effects == [(a,0,42)] && first.wake == some (deadline + lim.activationWindow) &&
    second.model == some 0 && denials second == [a] && second.wake.isNone &&
    second.effects.isEmpty && second.state.runtime.any (fun m => m.clipboard.isNone && m.pending.isEmpty) &&
    quiet.outputs.isEmpty && quiet.wire.isEmpty

private def clipboardClose (fonts : Fonts) : Bool := Id.run do
  let p := {counter with init := (0,[]), update := fun m n =>
    (m+n,[.clipboardRead (fun _ => 11),.clipboardRead (fun _ => 22)])}
  let some ready := opening fonts p >>= settle | return false
  let some held := step ready.state (.display (click ready.state)) | return false
  let close := frame #[161,32,serial held.state - 1,0,2,0,32,0,101,0,0,0,102]
  let late := frame #[1,0,serial held.state,0,0,0,0,0,170]
  let some closed := step held.state (.display (close ++ late)) | return false
  let some fresh := step closed.state (.reopen b.key) | return false
  let some rt := fresh.state.runtime | return false
  return held.state.runtime.any (fun c => c.clipboard.any (·.1 == b)) &&
    closed.model == some 2 && denials closed == [b,b] && fresh.model == some 2 &&
    rt.clipboard.isNone && rt.pending.isEmpty && fresh.wake.isNone &&
    (rt.state.roster.owner? b.key).any (·.birth > b.birth)


-- Inspect request boundaries, since pixel payloads can contain any opcode.
-- The fixture must intern the selection atoms before its first conversion.
-- UTF8_STRING also belongs to window title setup.
private def selectionPacket (bytes : ByteArray) : Option Bool := do
  let mut pos := 0
  for _ in [:bytes.size/4+1] do
    if pos == bytes.size then return false
    let op ← bytes[pos]?
    let size := 4 * ((← bytes[pos+2]?).toNat + 256*(← bytes[pos+3]?).toNat)
    guard (size > 0 && pos + size ≤ bytes.size)
    if [22,23,24].contains op then return true
    if op == 16 then
      let n := (← bytes[pos+4]?).toNat + 256*(← bytes[pos+5]?).toNat
      guard (8 + n ≤ size)
      let name := bytes.extract (pos+8) (pos+8+n)
      if name != "UTF8_STRING".toUTF8 && SelectionWire.names.contains name then return true
    pos := pos + size
  none

private def noSelectionWork (r : Round) : Bool :=
  selectionPacket r.wire == some false && !r.state.awaiting &&
    r.state.session.any (·.selections.available) &&
    r.state.runtime.any fun rt => rt.clipboard.isNone && rt.waiting.isEmpty && rt.pastes.isEmpty

private def launchFields (fonts : Fonts) (profile : Windows.Restricted.Profile)
    (ask : Bool) : Option Round := do
  let p : App := {
    init := (0,if ask then [.clipboardRead (fun _ => 99)] else [])
    update := fun msg _ => (msg,[])
    scene := fun n => (Window (toString n) (Text (toString n))).addWindow b.key "Editor"
      (TextField "Text" ⟨if n == 1 then "v" else "",fun s => if s == "v" then 1 else 2⟩) }
  let cfg := {(config fonts) with startup.size := ⟨88,48⟩}
  let (s,_) ← (X11.Multi.startRestricted profile p cfg (now := 1000)).toOption
  step s (.display (keyboardSetup [118,86,0xff09,0]))

-- Window 2 receives FocusIn, then Tab to focus the field. Control+V asks
-- for a field paste, while plain V must still edit and repaint the field.
private def editorKey (s : S) (key mask time : UInt8) : ByteArray :=
  let packet := fun tag => frame #[tag,key,serial s,0,time,0,0,0,42,0,0,0,
    2,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,mask,0,1]
  packet 2 ++ packet 3

private def pasteField (s : S) : Option Round := do
  let focused ← step s (.display (frame #[9,0,serial s,0,2,0,32] ++ editorKey s 9 0 1))
  guard (noSelectionWork focused && focused.outputs.all (·.records.isEmpty))
  step focused.state (.display (editorKey focused.state 8 4 2))

private def onlyDenial (r : Round) (o : Owner) (c : Capability) : Bool :=
  match (r.outputs.toList.flatMap (·.records.toList) : List (Owner × Commands.Receipt Nat Nat)) with
  | [(who,⟨.announce "",.denied err⟩)] =>
    who == o && err == Windows.Restricted.reason c && noSelectionWork r
  | _ => false

private def restrictedFields (fonts : Fonts) : Bool := Id.run do
  let some control := launchFields fonts Hello.profile false | return false
  let some ready := launchFields fonts Hello.profile true | return false
  let some pasted := pasteField ready.state | return false
  let some typed := step pasted.state (.display (editorKey pasted.state 8 0 3)) | return false
  return ready.wire == control.wire && ready.uploads == #[a,b] &&
    onlyDenial ready a .clipboardRead && onlyDenial pasted b .fieldPaste &&
    pasted.model == some 0 && typed.model == some 1 && typed.uploads.contains b &&
    noSelectionWork typed && typed.outputs.all (·.records.isEmpty)

-- With just the field grant added, the same peer must now see a transaction.
private def allowedField (fonts : Fonts) : Bool := Id.run do
  let .ok profile := Windows.Restricted.profile ⟨.fieldPaste :: Hello.profile.policy.grants⟩
    | return false
  let some ready := launchFields fonts profile true | return false
  let some pasted := pasteField ready.state | return false
  let some rt := pasted.state.runtime | return false
  let some (who,r) := rt.clipboard | return false
  return onlyDenial ready a .clipboardRead && who == b && r.request.ticket?.isSome &&
    pasted.state.awaiting && selectionPacket pasted.wire == some true && pasted.outputs.all (·.records.isEmpty)

private def clipboardGuard (fonts : Fonts) : Bool := Id.run do
  let event : Event := {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}
  let (_,some token) := Activation.State.initial.observe event | return false
  let p := {counter with init := (0,[.clipboardWrite token "unissued",.app 42])}
  let some r := opening fonts p >>= settle | return false
  let some rt := r.state.runtime | return false
  let some w := r.state.session | return false
  return denials r == [a] && r.effects == [(a,0,42)] && rt.clipboard.isNone &&
    r.wake.isNone && w.selections.available && (w.selections.owner? .clipboard).isNone

-- The primary panel is 1x and its neighbour is 1.5x. The Xft fallback
-- deliberately differs from both. Every message uses real wire framing.
private def monitors (n : UInt8) : ByteArray := Id.run do
  let mut w := (Bytes.Writer.empty 80).u8 1 |>.u8 0 |>.u16le n.toUInt16 |>.u32le 12
    |>.u32le 7 |>.u32le 2 |>.zeros 16
  for (id,primary,x,width,height) in [(11,1,0,960,480),(12,0,960,1440,720)] do
    w := w.u32le id |>.u8 primary |>.u8 0 |>.u16le 0 |>.i16le x |>.i16le 0
      |>.u16le width |>.u16le height |>.u32le 254 |>.u32le 127
  return w.bytes

private def panels (fonts : Fonts) (scale : Option Scale := none) (p := counter) : Option Round := do
  let cfg := {config fonts with startup.scale := scale,controlMotion := false}
  let (s,_) ← (X11.Multi.start p cfg).toOption
  let prefixBytes := handshake.extract 0 (packet.size + 10*32)
  let data := prefixBytes ++ frame #[1,8,11,0,3,0,0,0,31,0,0,0,0,0,0,0,12] ++
    "Xft.dpi:120\n".toUTF8 ++ frame #[1,0,12,0,0,0,0,0,1,140,90] ++
    frame #[1,0,13,0,0,0,0,0,1,0,0,0,5] ++ monitors 15 ++ frame #[1,2,16,0,4] ++
    (Wire.Values.ofList 0 [97,65,98,66]).words ++ frame #[1,0,17]
  step s (.display data)

private def move (s : S) (x : Int16) (w : UInt8 := 24) (h : UInt8 := 20) : ByteArray :=
  frame #[22,0,serial s,0,2,0,32,0,2,0,32,0,0,0,0,0,
    x.toUInt16.toUInt8,(x.toUInt16 >>> 8).toUInt8,0,0,w,0,h,0]

private def density (s : S) (o : Owner) (factor : Rat) (width height : Nat) : Bool := Id.run do
  let some wire := s.session | return false
  let some slot := wire.lookup o | return false
  let some live := s.runtime.bind (·.state.lookup o.key) | return false
  let some front := live.front | return false
  let .ok target := wire.raster o | return false
  return slot.translation.scale.factor == factor && live.cfg.context.scale.factor == factor &&
    slot.logicalSize == ⟨live.cfg.context.constraints.minW,live.cfg.context.constraints.minH⟩ &&
    target.w == width && target.h == height && front.surface.w == width && front.surface.h == height

private def crossings (fonts : Fonts) : Bool := Id.run do
  let some initial := panels fonts | return false
  let some moved := step initial.state (.display (move initial.state 1000)) | return false
  let some clicked := step moved.state (.display (click moved.state)) | return false
  let some live := clicked.state.runtime.bind (·.state.lookup b.key) | return false
  let some outside := step clicked.state (.display (move clicked.state (-50))) | return false
  let some back := step outside.state (.display (move outside.state 0)) | return false
  let some fixed := panels fonts (some ⟨2,by decide⟩) | return false
  let some other := step fixed.state (.display (move fixed.state 1000 48 40)) | return false
  return density initial.state b 1 24 20 && moved.uploads == #[b] &&
    density moved.state a 1 32 32 && density moved.state b (3/2) 24 20 &&
    clicked.model == some 2 && live.host.route.pointer == some ⟨2,2⟩ &&
    density outside.state b (5/4) 24 20 && density back.state b 1 24 20 &&
    density other.state b 2 48 40 && other.uploads.isEmpty

-- Every message is one digit to the base 10000: four times the scale, or the logical width in 1/64
-- pixel. A move to the denser monitor keeps the device size, and the new width comes before the scale.
private def resizes (fonts : Fonts) : Bool := Id.run do
  let p : App := {counter with
    init := (0,[])
    update := fun i n => (if i == 0 then n else 10000*n+i,[])
    scene := fun _ => (Window "One" (Text "a")).addWindow b.key "Two" (Text "b") {initial := some ⟨24,20⟩}
    subscriptions := fun _ => [.inWindow b.key (.scale fun s => (s.factor*4).floor.toNat),
      .inWindow b.key (.windowEvents fun | .resized s => s.w.units.toNat | _ => 0)]}
  let some initial := panels fonts none p | return false
  let some moved := step initial.state (.display (move initial.state 1000)) | return false
  let some still := step moved.state (.display (move moved.state 1010)) | return false
  let some wide := step still.state (.display (move still.state 1010 48 40)) | return false
  let some back := step wide.state (.display (move wide.state 0 48 40)) | return false
  return initial.model == some 4 && density moved.state b (3/2) 24 20 &&
    moved.model == some 4_1024_0006 && still.model == moved.model &&
    wide.model.map (· % 10000) == some 2048 && wide.model.map (· / 10000) == moved.model &&
    back.model.map (· % 10000_0000) == some 3072_0004 && density back.state b 1 48 40

private def reparent (fonts : Fonts) : Bool := Id.run do
  let some r := panels fonts | return false
  let event := frame #[21,0,serial r.state,0,2,0,32,0,2,0,32,0,100,0,0,0]
  let some t := step r.state (.display event) | return false
  let some u := step t.state (.display (move t.state 5)) | return false
  let reply := fun s => frame #[1,1,serial s,0,0,0,0,0,0,0,0,0,232,3]
  let some stale := step u.state (.display (reply u.state)) | return false
  let some resolved := step stale.state (.display (reply stale.state)) | return false
  let change := frame #[91,5,serial resolved.state,0,0,0,0,0,42]
  let some query := step resolved.state (.display change) | return false
  let some empty := step query.state (.display (frame #[1,0,serial query.state])) | return false
  return t.wire[0]? == some 40 && u.wire.isEmpty && stale.wire[0]? == some 40 &&
    density stale.state b 1 24 20 && density resolved.state b (3/2) 24 20 &&
    query.wire[0]? == some 140 && query.wire[1]? == some 42 &&
    density empty.state b (5/4) 24 20 && density empty.state a (5/4) 32 32

-- Real X11 and EXTERNAL/D-Bus transcripts on two independently fragmented
-- streams, with one message per runtime budget. 1 = local a, 2 = IME á,
-- 3 = initial entry into the secure field. Other updates flag duplication.
private def fields : App where
  init := (0,[])
  update msg n := (if n == 0 then msg else 9,[])
  scene n := Window "Fields" (VStack do
    TextField "Public" ⟨if n == 1 then "a" else if n == 2 then "á" else "",
      fun v => if v == "a" then 1 else if v == "á" then 2 else 9⟩
    SecureField "Secret" ⟨if n == 3 then "b" else "",fun v => if v == "b" then 3 else 9⟩)

private def fieldKey (s : S) (code : UInt8) (down := true) (time : UInt8 := 2) :=
  frame #[if down then 2 else 3,code,serial s,0,time,0,0,0,42,0,0,0,
    0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

private def contextPath := "/org/freedesktop/IBus/InputContext_1"
private def peer := ":1.2"
private def str (s : String) := DBus.Wire.Value.atom (.string s)
private abbrev Message := DBus.Wire.Message

private def flush (s : S) : Option S := do
  let (bytes,0) ← s.inputWrite? | none
  let half := bytes.size/2
  let mid ← step s (.inputMethod (.written half))
  guard (mid.state.inputWrite? == some (bytes,half))
  return (← step mid.state (.inputMethod (.written (bytes.size-half)))).state

private def replyBytes (sender : String) (serial : UInt32) (sig : String)
    (args : List DBus.Wire.Value) : Option ByteArray := do
  let header := [DBus.Wire.Message.field 5 "u" (.atom (.uint32 serial)),
    DBus.Wire.Message.field 7 "s" (str sender),DBus.Wire.Message.field 6 "s" (str ":1.4")]
  (DBus.Wire.Message.encode lim ⟨.little,2,1,serial+20,DBus.Export.withSignature sig header,args⟩).toOption

private def request (s : S) (member : String) : Option Message := do
  let (bytes,0) ← s.inputWrite? | none
  let msg ← (DBus.Wire.Message.decode lim bytes).toOption
  guard (DBus.Export.text msg 3 == some member)
  return msg

private def answer (s : S) (member : String) (sig := "") (args : List DBus.Wire.Value := []) :
    Option Round := do
  let msg ← request s member
  let bytes ← replyBytes (← DBus.Export.text msg 6) msg.serial sig args
  let openSocket ← flush s
  guard (openSocket.inputReadLimit ≥ bytes.size)
  let partialReply ← step openSocket (.inputMethod (.read (bytes.extract 0 11)))
  step partialReply.state (.inputMethod (.read (bytes.extract 11 bytes.size)))

private def imeStart (fonts : Fonts) : Option S := do
  let cfg := {(config fonts) with startup.size := ⟨88,80⟩}
  let (s,out) ← (X11.Multi.startWithInputMethod fields cfg
    ⟨.path "/tmp/ibus".toUTF8,none⟩ 1000 (now := 1000) (timeout := 10)).toOption
  guard (!out.more && out.wakeAt.isSome && !s.inputRetired)
  let opened ← step s (.display (keyboardSetup [97,65,0xff09,0]))
  let s := opened.state
  let focused ← step s (.display (frame #[9,0,serial s,0,0,0,32] ++
    fieldKey s 9 true 1 ++ fieldKey s 9 false 1))
  let auth ← flush focused.state
  let hello ← step auth (.inputMethod (.read "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8))
  let bytes ← replyBytes DBus.Client.bus 1 "s" [str ":1.4"]
  let watch ← step (← flush hello.state) (.inputMethod (.read bytes))
  let resolve ← answer watch.state "AddMatch"
  let mut next ← answer resolve.state "GetNameOwner" "s" [str peer]
  for _ in [:6] do next ← answer next.state "AddMatch"
  let caps ← answer next.state "CreateInputContext" "o" [.atom (.objectPath contextPath)]
  let focus ← answer caps.state "SetCapabilities"
  let live ← answer focus.state "FocusIn"
  guard (!live.state.inputRetired && live.state.inputWrite?.isNone)
  return live.state

private def keyCall (s : S) (symbol code mask : UInt32) : Option Message := do
  let m ← request s "ProcessKeyEvent"
  guard (DBus.Export.text m 6 == some peer && DBus.Export.text m 1 == some contextPath)
  let [.atom (.uint32 x),.atom (.uint32 y),.atom (.uint32 z)] := m.body | none
  guard (x == symbol && y == code && z == mask)
  return m

private def Round.raw (r : Round) : List RawEvent :=
  (r.outputs.toList.flatMap (·.events)).map (·.2.raw)

private def imePair (s : S) : Option Unit := do
  let held ← step s (.display (fieldKey s 8 ++ fieldKey s 8 false))
  guard (held.raw.isEmpty && held.state.inputWaiting && held.wake == some 1010)
  let _ ← keyCall held.state 97 0 0
  guard (!(LeanGtk.X11.Multi.step held.state (.display (fieldKey s 8))).isOk)
  let early ← step held.state (.clock 1009)
  guard (early.state.inputWaiting && early.model == some 0 && early.wake == some 1010)
  let fallback ← answer early.state "ProcessKeyEvent" "b" [.atom (.boolean false)]
  let [.key k,.text (.commit "a")] := fallback.raw | none
  guard (k.down && k.physical == 8 && fallback.model == some 1)
  let _ ← keyCall fallback.state 97 0 0x40000000
  let done ← answer fallback.state "ProcessKeyEvent" "b" [.atom (.boolean true)]
  guard (done.raw.isEmpty && done.model == some 1 && !done.state.inputWaiting)
  let expired ← step early.state (.clock 1010)
  let [.key _,.text (.commit "a"),.key up] := expired.raw | none
  guard (!up.down && expired.model == some 1 && expired.state.inputRetired &&
    expired.state.inputError.isSome && expired.state.inputWrite?.isNone)
  let lost ← step held.state .disconnected
  guard (lost.state.inputRetired && lost.exit == some 1 && lost.model == some 0)

private def imeSignal : Option ByteArray := do
  let (name,sig,body) ← (IBus.Wire.Signal.encode lim (.commit ⟨"á",[]⟩)).toOption
  let header := [DBus.Wire.Message.field 1 "o" (.atom (.objectPath contextPath)),
    DBus.Wire.Message.field 2 "s" (str IBus.Wire.inputContext),DBus.Wire.Message.field 3 "s" (str name),
    DBus.Wire.Message.field 7 "s" (str peer),DBus.Wire.Message.field 6 "s" (str ":1.4")]
  (DBus.Wire.Message.encode lim ⟨.little,4,0,98,DBus.Export.withSignature sig header,body⟩).toOption

private def imeFocus (s : S) : Option Unit := do
  let held ← step s (.display (fieldKey s 8))
  let m ← keyCall held.state 97 0 0
  let waiting ← flush held.state
  let reply ← replyBytes peer m.serial "b" [.atom (.boolean true)]
  let committed ← step waiting (.inputMethod (.read ((← imeSignal) ++ reply)))
  guard (committed.raw == [.text (.commit "á")] && committed.model == some 2)
  let lost ← step waiting (.inputMethod .eof)
  guard (lost.state.inputRetired && lost.model == some 1)
  -- Loss of native focus crosses a read boundary before the old reply.
  let bytes := frame #[10,0,serial waiting,0,0,0,32]
  let first ← step waiting (.display (bytes.extract 0 7))
  let blur ← step first.state (.display (bytes.extract 7 bytes.size))
  guard (blur.raw == [.window (.focus false)] && blur.state.inputWrite?.isSome)
  let gone ← flush blur.state
  let late ← step gone (.inputMethod (.read ((← imeSignal) ++ reply)))
  guard (late.model == some 0 && late.raw.isEmpty && !late.state.inputWaiting &&
    !late.state.inputRetired && late.state.inputReadLimit != 0)

/-- Repaint the window until one request fits before the reserved sequence slot, however many
requests the earlier paints took. -/
private def nearlyFull (s : S) : Option S := do
  let mut s := s
  for _ in [:2*lim.eventQueue] do
    if (← s.session).client.seq.count + 2 == lim.eventQueue then return s
    s := (← step s (.display (frame #[12,0,serial s,0,0,0,32,0,0,0,0,0,88,0,80,0]))).state
  none

private def imeReplay (s : S) : Option Unit := do
  let s ← nearlyFull s
  -- Remap 8 from a to b. Tab and the next physical press arrive while
  -- waiting for mapping replies. The producer must not speculate on b.
  let mapping := frame #[34,0,serial s,0,1,8,2]
  let pending ← send s (.display (mapping ++ fieldKey s 9 ++ fieldKey s 8))
  guard (pending.raw.isEmpty && pending.state.inputWrite?.isNone)
  let n := serial pending.state
  let keys := frame #[1,2,n-1,0,4] ++ (Wire.Values.ofList 0 [98,66,0xff09,0]).words
  -- The small sequence budget forced a GetInputFocus fence between
  -- GetKeyboardMapping and GetModifierMapping. Answer in wire order.
  guard (pending.wire[0]? == some 101 && pending.wire[8]? == some 43)
  let mid ← step pending.state (.display (keys ++ frame #[1,0,n]))
  guard (mid.wire[0]? == some 119 && mid.raw.isEmpty)
  let replay ← step mid.state (.display (frame #[1,0,serial mid.state]))
  let _ ← keyCall replay.state 0xff09 1 0
  guard (replay.state.inputWaiting && replay.raw.isEmpty)
  let localOnly ← answer replay.state "ProcessKeyEvent" "b" [.atom (.boolean false)]
  let [.key tab,.key letter,.text (.commit "b")] := localOnly.raw | none
  guard (tab.logical == .tab && letter.logical == .character 'b' && localOnly.model == some 3)
  -- Only context teardown may leave the process for the secret field.
  let (bytes,0) ← localOnly.state.inputWrite? | none
  let .done out i ← (DBus.Wire.Message.scan lim bytes).toOption | none
  let .done destroy n ← (DBus.Wire.Message.scan lim bytes i).toOption | none
  guard (n == bytes.size && DBus.Export.text out 3 == some "FocusOut" &&
    DBus.Export.text destroy 3 == some "Destroy" && out.body.isEmpty && destroy.body.isEmpty)
  let gone ← flush localOnly.state
  guard (gone.inputWrite?.isNone && !gone.inputWaiting && !gone.inputRetired)

namespace FilePeer
open LeanGtk.Bytes

-- Leave space for the startup and XDND atoms. The smaller queue in the
-- fragmentation fixture would rule out discovery even with permission.
private def limits := {Limits.default with eventQueue := 64, clipboard := 48}
private abbrev ClientState := X11.Multi.State Nat Nat Nat Nat limits
private abbrev Report := X11.Multi.Output Nat Nat
private def source : UInt32 := 0x400010
private def window : UInt32 := 0x200000

private def app (handler : Bool) : App where
  init := (0,[])
  update msg n := (n+msg,[])
  scene _ := Window "Files" (if handler then
    (Spacer : View Nat).onDropFiles fun files => if files.map (·.path) == #["/a b"] then 7 else 99
    else Spacer)

private def number (s : ClientState) : UInt16 :=
  (s.session.map fun w => (w.client.seq.next-1).toUInt16).getD 0

-- Each server response fits one full transport budget. Fail on an
-- unfinished turn so a hidden suffix cannot escape the observation.
private def receive (s : ClientState) (bytes : ByteArray) : Option (ClientState × Report) := do
  let (t,out) ← (LeanGtk.X11.Multi.step s (.display bytes)).toOption
  guard (!out.more && out.exit.isNone && out.refused.isEmpty &&
    out.outputs.all fun o => o.errors.isEmpty && o.records.isEmpty)
  return (t,out)

private def start (fonts : LayoutFonts limits) (policy : Windows.Restricted.Profile)
    (handler : Bool) : Option (ClientState × Report) := do
  let cfg : X11.Backend.Config Nat limits :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts,quantum := 64}
  let (s,_) ← (X11.Multi.startRestricted policy (app handler) cfg (now := 1000)).toOption
  let (t,out) ← receive s handshake
  guard (out.uploadedOwners == #[a] && t.runtime.any (·.state.model == 0))
  return (t,out)

private def message (s : ClientState) (ty x y z v : UInt32) : ByteArray :=
  ((Writer.empty 32).u8 161 |>.u8 32 |>.u16le (number s)
    |>.u32le window |>.u32le ty |>.u32le source |>.u32le x |>.u32le y |>.u32le z |>.u32le v).bytes

private def notify (s : ClientState) (id : UInt32) : ByteArray :=
  ((Writer.empty 32).u8 159 |>.u8 0 |>.u16le (number s) |>.u32le 25 |>.u32le id
    |>.u32le 208 |>.u32le 210 |>.u32le 213 |>.zeros 8).bytes

private def idle (s : ClientState) : Bool := Id.run do
  let some w := s.session | return false
  let some slot := w.lookup a | return false
  let some rt := s.runtime | return false
  return !w.drops.enabled slot.window && w.xdndOwner?.isNone && w.xdndDeadline.isNone &&
    w.drops.requestor?.isNone && !w.xdndWritable && rt.state.model == 0 && !rt.busy

private def denied (fonts : LayoutFonts limits) : Option Unit := do
  let (_,reference) ← start fonts Hello.profile false
  let (s,out) ← start fonts Hello.profile true
  let rt ← s.runtime
  let root ← (← rt.state.lookup a.key).host.route.root
  guard ((HitTarget.frontToBack root).any fun hit => hit.handlers.onFileDrop.isSome)
  guard (idle s && out.display == reference.display)
  -- Send the same Enter/Position/Drop words used by the positive peer,
  -- then an unsolicited conversion notification to the application window.
  let mut s := s
  for bytes in [message s 201 0x05000000 210 0 0,message s 203 0 0x320028 21 209,
      message s 206 0 25 0 0,notify s window] do
    let (t,out) ← receive s bytes
    guard (idle t && out.display.isEmpty && out.outputs.all (·.processed.isEmpty))
    s := t

private def request (s : ClientState) (bytes : ByteArray) : Option Wire.WindowRequest := do
  (Wire.WindowRequest.decode limits (← s.session).client.caps bytes).toOption

private def announced (fonts : LayoutFonts limits) : Option ClientState := do
  let profile ← (Windows.Restricted.profile ⟨.dragDrop :: Hello.profile.policy.grants⟩).toOption
  let (_,base) ← start fonts profile false
  let (s,out) ← start fonts profile true
  guard (out.display.extract 0 base.display.size == base.display)
  let mut bytes := out.display.extract base.display.size out.display.size
  let mut s := s
  for (name,atom) in XdndWire.names.zipIdx 200 do
    let .internAtom false actual ← request s bytes | none
    guard (actual == name)
    let (t,o) ← receive s (frame #[1,0,(number s).toUInt8,0,0,0,0,0,atom.toUInt8])
    s := t
    bytes := o.display
  let .changeProperty 0 id 200 4 32 version ← request s bytes | none
  let w ← s.session
  let slot ← w.lookup a
  guard (id == window && id == slot.window.id && version == Wire.Fields.w32 5 &&
    w.drops.enabled slot.window)
  return s

private def ownerReply (s : ClientState) : ByteArray :=
  ((Writer.empty 32).u8 1 |>.u8 0 |>.u16le (number s) |>.zeros 4 |>.u32le source |>.zeros 20).bytes

private def delivered (s : ClientState) : Option Unit := do
  let (s,enter) ← receive s (message s 201 0x05000000 210 0 0)
  guard (enter.display.isEmpty && (← s.session).xdndOwner? == some a)
  let (s,pos) ← receive s (message s 203 0 0x320028 21 209)
  let .translateCoordinates 42 dst 50 40 ← request s pos.display | none
  guard (dst == window)
  let (s,result) ← receive s ((Writer.empty 32).u8 1 |>.u8 1 |>.u16le (number s)
    |>.zeros 8 |>.u16le 8 |>.u16le 8 |>.zeros 16).bytes
  let .sendEvent false toPeer 0 status ← request s result.display | none
  guard (toPeer == source && status[8]? == some 204 && status[16]? == some 3)
  let (s,drop) ← receive s (message s 206 0 25 0 0)
  let .getSelectionOwner 208 ← request s drop.display | none
  let (s,convert) ← receive s (ownerReply s)
  let data := convert.display
  let splitAt := 4 * ((← data[2]?).toNat + 256*(← data[3]?).toNat)
  let .createWindow 0 id 42 0 0 1 1 0 2 0 _ ← request s (data.extract 0 splitAt) | none
  let .convertSelection req 208 210 213 25 ← request s (data.extract splitAt data.size) | none
  guard (id == req && id != window && (← s.session).drops.requestor?.any (·.id == id))
  let (s,read) ← receive s (notify s id)
  let .getProperty true who 213 0 0 12 ← request s read.display | none
  guard (who == id)
  let path := "file:///a%20b".toUTF8
  let header := ((Writer.empty 32).u8 1 |>.u8 8 |>.u16le (number s) |>.u32le 4
    |>.u32le 210 |>.zeros 4 |>.u32le path.size.toUInt32 |>.zeros 12).bytes
  let (s,check) ← receive s (header ++ path ++ ⟨Array.replicate (16-path.size) 0⟩)
  let .getSelectionOwner 208 ← request s check.display | none
  guard ((← s.runtime).state.model == 0)
  let (s,done) ← receive s (ownerReply s)
  -- SendEvent (44 bytes), DestroyWindow (8), then the retirement fence.
  let .sendEvent false peer 0 finished ← request s (done.display.extract 0 44) | none
  let .destroyWindow released ← request s (done.display.extract 44 52) | none
  let .getInputFocus ← request s (done.display.extract 52 done.display.size) | none
  guard (released == id)
  guard (peer == source && finished[8]? == some 207 && finished[16]? == some 1 &&
    done.outputs.toList.flatMap (·.processed) == [(a,7)] && (← s.runtime).state.model == 7 &&
    (← s.session).xdndOwner?.isNone)
  let (s,after) ← receive s (frame #[1,0,(number s).toUInt8])
  let w ← s.session
  guard (after.display.isEmpty && after.outputs.all (·.processed.isEmpty) &&
    (← s.runtime).state.model == 7 && !w.client.ids.rows.any (·.handle.id == id))

private def test (bytes : ByteArray) (allowed : Bool) : Bool := Id.run do
  let .ok face := Face.parse limits bytes | return false
  let fonts := LayoutFonts.single face
  return (if allowed then announced fonts >>= delivered else denied fonts).isSome

end FilePeer

/-! ## Scoped transfers

A small server answers the selection requests of the backend in wire order. It can keep the answer
to a conversion back, which is how these tests stall the wire. -/

namespace ScopedPeer
open LeanGtk.Bytes Windows.Restricted

private structure Peer where
  state : S
  text : String := "v"
  /-- Do not answer a conversion. -/
  hold : Bool := false
  /-- Refuse the first byte of every claim, as the host does after a late sample. -/
  refuse : Bool := false
  atoms : UInt32 := 120
  time : UInt32 := 50
  owner : UInt32 := 0
  target : UInt32 := 0
  conversions : Nat := 0
  claims : Nat := 0
  denials : List (Owner × Error) := []
  permits : List (Bool × Bool) := []
  /-- The wire tag and the typed ID of every transfer in progress, in order. -/
  sent : List (Nat × Option Scoped.TransferId) := []
  late : ByteArray := {}
  wake : Option Instant := none

private def packets (bytes : ByteArray) : Option (List ByteArray) := do
  let mut pos := 0
  let mut found := []
  for _ in [:bytes.size/4+1] do
    if pos == bytes.size then return found.reverse
    let size := 4*((← bytes[pos+2]?).toNat + 256*(← bytes[pos+3]?).toNat)
    guard (size > 0 && pos+size ≤ bytes.size)
    found := bytes.extract pos (pos+size) :: found
    pos := pos+size
  none

private def head (op detail : UInt8) (n : Nat) : Writer :=
  (Writer.empty 32).u8 op |>.u8 detail |>.u16le n.toUInt16

-- Answer one request, given its sequence number.
private def Peer.answer (p : Peer) (n : Nat) (bytes : ByteArray) : Peer × ByteArray := Id.run do
  let some wire := p.state.session | return (p,{})
  let .ok r := Wire.WindowRequest.decode lim wire.client.caps bytes | return (p,{})
  match r with
  | .internAtom _ _ => return ({p with atoms := p.atoms+1},((head 1 0 n).zeros 4 |>.u32le p.atoms |>.zeros 20).bytes)
  | .getInputFocus => return (p,((head 1 0 n).zeros 28).bytes)
  | .changeProperty _ w atom 31 8 data =>
    if !data.isEmpty then return (p,{})
    return ({p with time := p.time+1},((head 28 0 n).u32le w |>.u32le atom |>.u32le (p.time+1) |>.zeros 16).bytes)
  | .setSelectionOwner w _ _ => return ({p with owner := w,claims := p.claims+1},{})
  | .getSelectionOwner _ => return (p,((head 1 0 n).zeros 4 |>.u32le p.owner |>.zeros 20).bytes)
  | .convertSelection w selection target property time =>
    let note := ((head 31 0 n).u32le time |>.u32le w |>.u32le selection |>.u32le target
      |>.u32le property |>.zeros 8).bytes
    let p := {p with target,conversions := p.conversions+1}
    return if p.hold then ({p with late := note},{}) else (p,note)
  | .getProperty .. =>
    let data := p.text.toUTF8
    let words := (data.size+3)/4
    return (p,((head 1 8 n).u32le words.toUInt32 |>.u32le p.target |>.zeros 4
      |>.u32le data.size.toUInt32 |>.zeros 12).bytes ++ data ++ ⟨Array.replicate (4*words-data.size) 0⟩)
  | _ => return (p,{})

private def deadline (lim : Limits) : Nat := lim.activationWindow+1

/-- One input, then the server until it has nothing more to say. At each claim, record what the host
would be told now and after every grant of this moment has lapsed. -/
private def Peer.step (p : Peer) (input : X11.Multi.Input Nat Nat) : Option Peer := do
  let mut p := p
  let mut event := input
  let mut back := ByteArray.empty
  for _ in [:400] do
    let (state,out) ← (LeanGtk.X11.Multi.step p.state event).toOption
    guard (out.exit.isNone && out.outputs.all (·.errors.isEmpty))
    p := {p with state,wake := out.wakeAt
                 denials := p.denials ++ out.outputs.toList.flatMap fun x =>
                   x.records.toList.filterMap fun (o,x) => match x.request with
                     | .denied e => some (o,e)
                     | _ => none}
    if state.awaiting then
      let entry := (state.selectionTag,state.transfer?)
      if p.sent.getLast? != some entry then p := {p with sent := p.sent ++ [entry]}
    let mut bytes := out.display
    let mut denied := none
    if let some f := out.claim then
      let now := state.permitClaim f state.now
      p := {p with permits := p.permits ++ [(now,state.permitClaim f (state.now+deadline lim))]}
      if p.refuse then
        bytes := (out.withdraw f).display
        denied := some f.serial
    let sent ← packets bytes
    let last := (← state.session).client.seq.next-1
    for (packet,i) in sent.zipIdx do
      let (next,reply) := p.answer (last+1+i-sent.length) packet
      p := next
      back := back ++ reply
    if let some serial := denied then event := .withdrawn serial
    else if out.more then event := .pump
    else if back.isEmpty then return p
    else
      event := .display back
      back := {}
  none

private def Peer.model (p : Peer) := p.state.runtime.map (·.state.model)
private def Peer.idle (p : Peer) : Bool :=
  !p.state.awaiting && p.state.transfer?.isNone && p.state.runtime.any fun m => m.clipboard.isNone

private def granting (classes : List Capability) : Option Profile :=
  (Windows.Restricted.profile ⟨classes ++ Hello.profile.policy.grants⟩).toOption

private def grants : Option Profile := granting [.fieldPaste,.clipboardWrite,.clipboardRead]

/-- The first window has a button for `1`, the second a text field. Its texts are messages. -/
private def program (update : Nat → Nat → Nat × List (Cmd Nat Nat)) : App where
  init := (0,[])
  update
  scene n := (Window (toString n) (Button (toString n) 1)).addWindow b.key "Editor"
    (TextField "Text" ⟨if n == 5 then "v" else "",fun s => if s == "v" then 5 else 6⟩)

private def open_ (fonts : Fonts) (update : Nat → Nat → Nat × List (Cmd Nat Nat))
    (profile : Profile) (access : Scoped.Access Nat) : Option Peer := do
  let cfg := {(Multi.config fonts) with startup.size := ⟨88,48⟩}
  let (s,_) ← (X11.Multi.startProfile profile access (program update) cfg (now := 1000)).toOption
  let r ← Multi.step s (.display (keyboardSetup [118,86,0xff09,0]))
  return {state := r.state}

private def launch (fonts : Fonts) (update : Nat → Nat → Nat × List (Cmd Nat Nat))
    (config : Scoped.Config Nat := {reads := .fields}) : Option Peer := do
  open_ fonts update (← grants) (.scoped config)

private def Peer.key (p : Peer) (key mask time : UInt8) : Option Peer :=
  p.step (.display (editorKey p.state key mask time))

/-- Focus the text field of the second window. -/
private def Peer.focus (p : Peer) : Option Peer :=
  p.step (.display (frame #[9,0,serial p.state,0,2,0,32] ++ editorKey p.state 9 0 1))

/-- Press the button of the first window. -/
private def Peer.press (p : Peer) : Option Peer :=
  let pointer := fun tag ms => frame #[tag,1,serial p.state,0,ms,0,0,0,
    42,0,0,0, 0,0,32,0, 0,0,0,0, 44,0,24,0, 44,0,24,0, 0,0,1,0]
  p.step (.display (pointer 4 100 ++ pointer 5 101))

private def Peer.paste (p : Peer) (time : UInt8) : Option Peer := p.key 8 4 time

/-- The answer that was kept back, now. -/
private def Peer.release (p : Peer) : Option Peer := p.step (.display p.late)

private def Peer.wire (p : Peer) (f : MultiSession.State lim → Option (MultiSession.State lim)) :
    Option Peer := do
  let w ← p.state.session
  return {p with state := {p.state with session := some (← f w)}}

/-- Another transaction takes the wire. The backend has no command of its own that could do so. -/
private def Peer.occupy (p : Peer) : Option Peer :=
  p.wire (fun w => (w.submitSelection b 99 .primary (.read .targets)).toOption) >>= (·.step .pump)

private def Peer.vacate (p : Peer) : Option Peer :=
  p.wire fun w => some {w with selections := {now := w.selections.now}}

private def still (m : Nat) (_ : Nat) : Nat × List (Cmd Nat Nat) := (m,[])

/-- A granted paste goes out and its text comes back once. -/
private def reads (fonts : Fonts) : Bool := Id.run do
  let some p := launch fonts still >>= Peer.focus | return false
  let some done := p.paste 2 | return false
  let some again := done.paste 3 | return false
  return p.idle && p.conversions == 0 && done.idle && done.model == some 5 && done.conversions == 1 &&
    done.state.selectionTag == 1 && done.denials.isEmpty && again.conversions == 2 &&
    again.state.selectionTag == 2

/-- The wire is occupied when the grant is due. It waits without an ID, goes out when the wire is
free, and lapses at its own deadline. This fails if the backend submits without asking whether the
wire is free, or if a wait gives the grant more time. -/
private def stalls (fonts : Fonts) : Bool := Id.run do
  let some p := launch fonts still >>= Peer.focus >>= Peer.occupy | return false
  let some waiting := p.paste 2 | return false
  let some early := waiting.step (.clock (waiting.state.now+10)) | return false
  let some sent := early.vacate >>= (·.step .pump) | return false
  let some late := waiting.step (.clock (waiting.state.now+deadline lim)) | return false
  let some never := late.vacate >>= (·.step .pump) | return false
  let waits := fun (p : Peer) => !p.state.awaiting && p.state.transfer?.isNone &&
    p.state.selectionTag == 0 && p.denials.isEmpty &&
    p.state.runtime.any fun m => m.clipboard.any (·.1 == b)
  return waits waiting && waits early && sent.idle && sent.model == some 5 && sent.denials.isEmpty &&
    late.idle && late.denials.map (·.1) == [b] && never.idle && never.model == some 0 &&
    never.conversions == late.conversions

/-- The answer to a transfer that ended never reaches the next one in the same slot. This fails if a
result is taken for whatever the slot has by now. -/
private def reuses (fonts : Fonts) : Bool := Id.run do
  let some p := launch fonts still >>= Peer.focus | return false
  let some first := {p with hold := true}.paste 2 | return false
  let some dead := first.step (.clock (first.state.now+deadline lim)) | return false
  let some quiet := dead.release | return false
  let some second := quiet.paste 3 | return false
  let some same := {second with late := first.late}.release | return false
  let some done := {same with late := second.late}.release | return false
  let some x := first.state.transfer? | return false
  let some y := second.state.transfer? | return false
  return first.state.awaiting && first.state.selectionTag == 0 && first.model == some 0 &&
    dead.idle && dead.denials.map (·.1) == [b] && quiet.model == some 0 && x != y &&
    second.state.selectionTag == 1 && same.state.awaiting && same.state.transfer? == some y &&
    same.model == some 0 && done.idle && done.model == some 5 && done.denials.length == 1

/-- A window that closes ends its transfer. An answer that is under way then reaches nobody. -/
private def revokes (fonts : Fonts) : Bool := Id.run do
  let some p := launch fonts still >>= Peer.focus | return false
  let some asked := {p with hold := true}.paste 2 | return false
  let some control := asked.release | return false
  let close := frame #[161,32,serial asked.state,0,2,0,32,0,101,0,0,0,102]
  let some closed := asked.step (.display close) | return false
  let some late := closed.release | return false
  return control.model == some 5 && control.denials.isEmpty &&
    [closed,late].all fun p => p.idle && p.model == some 0 && p.denials.map (·.1) == [b]

/-- Two copies of one gesture go out in order, each under its own tag and with its own check at the
first byte. A refused first byte sends nothing and lets the next command go on. -/
private def writes (fonts : Fonts) : Bool := Id.run do
  let event : Event := {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}
  let (_,some token) := Activation.State.initial.observe event | return false
  let update := fun m n => if m == 1 then (n,[.clipboardWrite token "x",.clipboardWrite token "v"]) else (m,[])
  let some p := launch fonts update | return false
  let some done := p.press | return false
  let some pasted := done.focus >>= (·.paste 2) | return false
  let some refused := {p with refuse := true}.press | return false
  return done.idle && done.claims == 2 && done.state.selectionTag == 2 && done.denials.isEmpty &&
    done.permits == [(true,false),(true,false)] && pasted.model == some 5 && pasted.conversions == 0 &&
    refused.idle && refused.claims == 0 && refused.state.selectionTag == 2 &&
    refused.denials.map (·.1) == [a,a]

/-- Two copies, a paste of the own text, a paste that times out and a paste again, all through one
slot. Each transfer has one tag and one typed ID, and none comes back. The first write and the first
read have the same number, so this fails if the ID has no direction, or if a retired tag is used
again. -/
private def logged (fonts : Fonts) : Bool := Id.run do
  let event : Event := {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}
  let (_,some token) := Activation.State.initial.observe event | return false
  let update := fun m n => if m == 1 then (n,[.clipboardWrite token "x",.clipboardWrite token "v"]) else (m,[])
  let some p := launch fonts update >>= Peer.press >>= Peer.focus | return false
  let some own := p.paste 2 | return false
  let some held := {own with hold := true}.paste 3 | return false
  let some dead := held.step (.clock (held.state.now+deadline lim)) | return false
  let some last := {dead with hold := false}.paste 4 | return false
  let ids := last.sent.filterMap (·.2)
  let writes := ids.filterMap fun | .write n => some n | _ => none
  let reads := ids.filterMap fun | .read n => some n | _ => none
  return last.idle && ids.length == last.sent.length && ids.eraseDups == ids &&
    (last.sent.map (·.1)).Pairwise (· < ·) && last.state.selectionTag == last.sent.length &&
    writes.length == 2 && reads.length == 3 && writes.head? == reads.head?

/-- The paste chord in the first window, which has no text field. -/
private def Peer.chord (p : Peer) (time : UInt8) : Option Peer :=
  let packet := fun tag => frame #[tag,8,serial p.state,0,time,0,0,0,42,0,0,0,
    0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,1]
  p.step (.display (frame #[9,0,serial p.state,0,0,0,32] ++ packet 2 ++ packet 3))

/-- Text for the application goes to the callback that the host registered, and only there. Without
a recipient, or for a text field that lost the focus while its text was under way, nothing comes. -/
private def recipients (fonts : Fonts) : Bool := Id.run do
  let to := fun s => if s == "v" then 9 else 8
  let own : Scoped.Config Nat := {reads := .application,recipient := some ⟨⟨a,.clipboard,0⟩,1,to⟩}
  let some p := launch fonts still own | return false
  let some none_ := launch fonts still | return false
  let some got := p.chord 2 | return false
  let some no := none_.chord 2 | return false
  let some asked := p.focus >>= fun p => {p with hold := true}.paste 2 | return false
  let some control := asked.release | return false
  let some gone := asked.step (.display (frame #[10,0,serial asked.state,0,2,0,32])) | return false
  let some late := gone.release | return false
  return got.model == some 9 && got.conversions == 1 && got.idle && no.model == some 0 && no.conversions == 0 &&
    control.model == some 5 && late.idle && late.model == some 0 && late.denials.map (·.1) == [b]

/-- The two ways to launch. The standard one lets a text field paste, if the profile grants that,
and refuses the read that the program asks for by itself. The explicit class-only one gives the
program its text, as before. This fails if the standard launch takes the class-only callbacks. -/
private def deployed (fonts : Fonts) : Bool := Id.run do
  let update := fun m n => if m == 1 then (n,[.clipboardRead fun s => if s == "v" then 7 else 8]) else (m,[])
  let some full := grants | return false
  let some bare := granting [] | return false
  let some own := open_ fonts update full (.scoped (.standard full)) | return false
  let some class_ := open_ fonts update full .classOnly | return false
  let some none_ := open_ fonts update bare (.scoped (.standard bare)) | return false
  let some asked := own.press | return false
  let some got := class_.press | return false
  let some field := asked.focus >>= (·.paste 2) | return false
  let some shut := none_.focus >>= (·.paste 2) | return false
  let some typed := shut.key 8 0 3 | return false
  return asked.idle && asked.model == some 0 && asked.conversions == 0 && asked.denials.map (·.1) == [a] &&
    got.model == some 7 && got.conversions == 1 && got.denials.isEmpty &&
    field.model == some 5 && field.conversions == 1 &&
    shut.model == some 0 && shut.conversions == 0 && shut.denials.map (·.1) == [b] &&
    typed.model == some 5 && typed.idle && typed.conversions == 0

end ScopedPeer

/-- Fragmented server streams, application receipts and complete shutdown. -/
def suite : Suite where
  name := "x11.multi"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "multi font" false
    let fonts := LayoutFonts.single face
    let x ← expect "interrupted initial frames and idle" (initial fonts)
    let y ← expect "owner-tagged clicks, effects and task" (updates fonts)
    let z ← expect "WM close, blocked reopen, stale reply and shutdown" (retirement fonts)
    let cy ← expect "a window that closes and opens a hundred times leaves nothing" (cycles fonts 100)
    let t ← expect "shared frame clock, timer and EOF" (clock fonts)
    let u ← expect "budget, fragmented key and ordered command retry" (pressure fonts)
    let v ← expect "single window and explicit continuation" (single fonts)
    let cp ← expect "clipboard timeouts and ordered retry" (clipboardPressure fonts)
    let cc ← expect "clipboard owner closure and late server reply" (clipboardClose fonts)
    let cg ← expect "clipboard unissued activation" (clipboardGuard fonts)
    let m ← expect "per-owner monitor crossing, scaled click, Xft and override" (crossings fonts)
    let n ← expect "reparented root placement, stale query and monitor removal" (reparent fonts)
    let sizes ← expect "a new monitor scale tells its window the logical size, once" (resizes fonts)
    let denied ← expect "Hello policy denies startup read and second-window paste, editing continues"
      (restrictedFields fonts)
    let allowed ← expect "field-only permission starts a transfer for the second window" (allowedField fonts)
    let noDrop ← expect "restricted XDND refuses advertising and unsolicited offers" (FilePeer.test bytes false)
    let drop ← expect "drag grant advertises, converts and delivers one file" (FilePeer.test bytes true)
    let sr ← expect "scoped paste crosses the wire once" (ScopedPeer.reads fonts)
    let ss ← expect "scoped grant waits for an occupied wire and lapses" (ScopedPeer.stalls fonts)
    let su ← expect "scoped slot reuse ignores the earlier answer" (ScopedPeer.reuses fonts)
    let sv ← expect "scoped transfer ends with its window" (ScopedPeer.revokes fonts)
    let sw ← expect "scoped copies in order, checked at each first byte" (ScopedPeer.writes fonts)
    let sl ← expect "scoped transfers through one slot have their own tag and ID" (ScopedPeer.logged fonts)
    let sc ← expect "scoped text reaches only its recipient" (ScopedPeer.recipients fonts)
    let sd ← expect "standard and class-only restricted launches" (ScopedPeer.deployed fonts)
    let initialFailures := cy+x+y+z+t+u+v+cp+cc+cg+m+n+sizes+denied+allowed+noDrop+drop+sc+sl+sd+sr+ss+su+sv+sw
    let some ime := imeStart fonts | return initialFailures + (← expect "Multi IBus setup" false)
    let a ← expect "IBus short writes, key order, stall timeout and teardown" (imePair ime).isSome
    let b ← expect "IBus signal, EOF fallback and split focus barrier" (imeFocus ime).isSome
    let c ← expect "IBus deferred replay across Tab to secret editor" (imeReplay ime).isSome
    return initialFailures+a+b+c

end Tests.X11.Multi

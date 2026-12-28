import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Wayland.Loop
import LeanGtk.Backend.Win.Loop
import LeanGtk.Backend.X11.Host
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Primitives
import Tests.Win.Event

/-! # Refused commands in the native loops (Plan.md §3.4, §3.7, §4.11 C-1)

The same small program runs in the four loops against scripted hosts, without a display. It gives
one command, or a few, and then an application effect, a timer, a second effect and `quit`. A
command that is refused, or that a backend cannot carry out, must not keep the loop from getting to
the end, and the statistics of the run must name it. A frame that cannot be made still ends the run.
-/

namespace Tests.Backend.Refusal
open LeanGtk LeanGtk.Backend

private abbrev lim : Limits := .default
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000

private inductive Msg where
  | gesture (token : UserActivation)
  | timer
  | gone
  | other

private def tooLong := String.ofList (List.replicate (lim.paragraphBytes+1) 'a')

private abbrev App := Program Nat Msg Nat Nat
private abbrev C := Cmd Msg Nat

private def tail : List C := [.app 41,.after 3000000 .timer]

/-- Commands of the start, or commands that answer a key press with its live token. -/
private inductive Script where
  | start (cmds : List C)
  | press (cmds : UserActivation → List C)
  /-- The timer closes the window, and these commands answer its departure. -/
  | leave (cmds : List C)
  /-- As `start`, with a second frame that breaks a limit. -/
  | broken (cmds : List C)

private def Script.pressed : Script → Bool
  | .press _ => true
  | _ => false

private def program (script : Script) : App where
  init := (0,match script with
    | .start cs | .broken cs => cs ++ tail
    | .press _ => []
    | .leave _ => tail)
  scene n := match script with
    | .broken _ => Window "Refusal" (Text (if n == 0 then "x" else tooLong))
    | .leave _ => Window "Refusal" (.emit {kind := .button,handlers := {onDisappear := some .gone}})
    | _ => Window "Refusal" (Text "x")
  subscriptions _ := [.activated fun _ t => .gesture t]
  update msg n := match script,msg with
    | .press f,.gesture t => (n+1,if n == 0 then f t ++ tail else [])
    | .broken _,.timer => (1,[])
    | .leave _,.timer => (n,[.quit])
    | .leave cs,.gone => (n,cs ++ [.app 42])
    | _,.timer => (n,[.app 42,.quit])
    | _,_ => (n,[])

/-- What a run did: its effects, and its end with the count and first reason of refusals. -/
private structure Ran where
  effects : List Nat
  code : Except Error (UInt32 × Nat × Option Error)
  deriving Repr

private instance : ToString Ran := ⟨fun r => match r.code with
  | .ok (c,n,e) => s!"effects {r.effects}, exit code {c}, {n} refused, {e.map (·.toMessage)}"
  | .error e => s!"effects {r.effects}, ended by error: {e.toMessage}"⟩

private def Ran.complete (r : Ran) (refused : List Error) : Bool :=
  r.effects == [41,42] && match r.code with
    | .ok (code,n,e) => code == 0 && n == refused.length && e == refused.head?
    | .error _ => false

private def unfinished : Error := .protocol "test" "script did not end"

/-! ## AppKit -/

private def record (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0)
    (label := "") : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  let w := w.zeros 8 |>.u32le scale |>.u32le 0 |>.u32le label.utf8ByteSize.toUInt32 |>.u32le 0
  ((w.append label.toUTF8).zeros (80 - label.utf8ByteSize)).bytes

private structure Host where
  now : Nat := epoch
  input : List ByteArray := []
  effects : List Nat := []

private def effect {m : Type → Type} [Monad m] [MonadStateOf Host m] (n : Nat) : m (Option Nat) := do
  modify fun s => {s with effects := s.effects ++ [n]}
  return none

private def jobs {m : Type → Type} [Monad m] [MonadStateOf Host m] : Jobs.Ops m Msg Nat Nat Nat where
  effect := effect
  launch _ := pure 0
  check _ := pure none
  cancel _ := pure ()

private def macOps : Mac.Loop.Ops (StateM Host) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  closeWindow := pure ()
  configure _ := pure ()
  next ms := do
    let s ← get
    match s.input with
    | b :: rest => set {s with input := rest}; return some b
    | [] => set {s with now := s.now + ms.toNat*1000000}; return none
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  jobs := jobs

private def mac (fonts : LayoutFonts lim) (script : Script) : Ran := Id.run do
  let cfg : Mac.Loop.Config Msg lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩}
  match (Mac.Loop.start (program script) cfg :
      Result (Mac.Loop.State Nat Msg Nat Nat Nat lim)) with
  | .error e => return ⟨[],.error e⟩
  | .ok first =>
    let mut s := first
    let key := if script.pressed then [record 14 (label := "a")] else []
    let mut h : Host := {input := record 1 2048 2048 64 :: key}
    for _ in [:200] do
      let (turn,next) := (Mac.Loop.perform macOps s).run h
      h := next
      match turn with
      | .error e => return ⟨h.effects,.error e⟩
      | .ok (.inl stats) => return ⟨h.effects,.ok (stats.code,stats.refused,stats.refusal)⟩
      | .ok (.inr t) => s := t
    return ⟨h.effects,.error unfinished⟩

/-! ## Win32 -/

private def winOps : Win.Loop.Ops (StateM Host) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  copy _ _ := pure true
  paste _ := pure none
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | b :: rest => set {s with input := rest}; return some b
    | [] => set {s with now := s.now + ns.toNat}; return none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  jobs := jobs

private def win (fonts : LayoutFonts lim) (script : Script) : Ran := Id.run do
  let cfg : Win.Loop.Config Msg lim := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩}
  match (Win.Loop.start (program script) cfg :
      Result (Win.Loop.State Nat Msg Nat Nat Nat lim)) with
  | .error e => return ⟨[],.error e⟩
  | .ok first =>
    let mut s := first
    let key := if script.pressed then
      [Tests.Win.Event.record 14 0x1E (virtual := 0x41) (text := [0x61])] else []
    let mut h : Host := {input := Tests.Win.Event.record 1 (x := 32) (y := 32) (dpi := 96) :: key}
    for _ in [:200] do
      let (turn,next) := (Win.Loop.perform winOps s).run h
      h := next
      match turn with
      | .error e => return ⟨h.effects,.error e⟩
      | .ok (.inl stats) => return ⟨h.effects,.ok (stats.code,stats.refused,stats.refusal)⟩
      | .ok (.inr t) => s := t
    return ⟨h.effects,.error unfinished⟩

/-! ## Wayland -/

section Wayland
open LeanGtk.Wayland.Wire

private def message (s : Schema) (args : List Arg) := (Arguments.encode lim .little s args).toOption
private def word (id n : UInt32) := message ⟨id,0,[.uint]⟩ [.uint n]
private def keymap :=
  "xkb_keymap { xkb_keycodes { <AC01>=38; }; xkb_symbols { key <AC01> {[a,A]}; }; };".toUTF8.push 0

-- The object numbers are those of `Tests.Wayland.Loop`.
private def packets : Option (List ByteArray) := do
  let mut globals := ByteArray.empty
  for (id,name) in [(41,"wl_compositor"),(42,"xdg_wm_base"),(43,"wl_shm"),(44,"wl_seat")] do
    globals := globals ++ (← message ⟨2,0,[.uint,.string false,.uint]⟩ [.uint id,.string (some name),.uint 6])
  let configure := (← word 6 0) ++ (← word 7 3) ++ (← word 9 27)
  let header ← message ⟨12,0,[.uint,.fd,.uint]⟩ [.uint 1,.fd 0,.uint keymap.size.toUInt32]
  let enter ← message ⟨12,1,[.uint,.object false,.array]⟩ [.uint 2,.object 8,.array {}]
  let key ← message ⟨12,3,[.uint,.uint,.uint,.uint]⟩ [.uint 3,.uint 4,.uint 30,.uint 1]
  return [globals ++ (← word 3 100),configure,header,enter ++ key]

private def waylandOps : Wayland.Loop.Ops (StateM Host) Msg Nat Nat Nat Nat where
  now := return (← get).now
  connect _ _ := pure 0
  close _ := pure ()
  poll _ writing ms := do
    if writing then return 2
    let s ← get
    if !s.input.isEmpty then return 1
    set {s with now := s.now + ms.toNat*1000000}
    return 0
  recv _ _ := do
    let s ← get
    let b :: rest := s.input | return none
    set {s with input := rest}
    -- The third packet carries the keymap's descriptor.
    return some (b,if rest.length == 1 then 1 else 0)
  take _ _ := pure keymap
  alloc _ _ _ := pure ()
  write _ _ _ _ := pure ()
  dispose _ _ := pure ()
  send _ _ _ length _ := pure length
  jobs := jobs
  -- This compositor has no clipboard.
  pipe _ _ := pure ()
  pipeRead _ _ _ := pure (.ok none)
  pipeDrop _ _ := pure ()
  sink _ _ := pure (.error 9)
  sinkWrite _ _ _ _ _ := pure (.error 9)
  sinkClose _ _ := pure ()

private def wayland (fonts : LayoutFonts lim) (script : Script) : Ran := Id.run do
  let cfg : Wayland.Loop.Config Msg lim := {
    backend := {fonts,width := 32,height := 32,controlMotion := false}
    path := "/tmp/wayland-test",poolBudget := 8192}
  let some input := packets | return ⟨[],.error unfinished⟩
  match (Wayland.Loop.start (program script) cfg :
      Result (Wayland.Loop.State Nat Msg Nat Nat Nat Nat lim)) with
  | .error e => return ⟨[],.error e⟩
  | .ok first =>
    let mut s := first
    let mut h : Host := {input}
    for _ in [:400] do
      let (turn,next) := (Wayland.Loop.perform waylandOps s).run h
      h := next
      match turn with
      | .error e => return ⟨h.effects,.error e⟩
      | .ok (.inl stats) => return ⟨h.effects,.ok (stats.code,stats.refused,stats.refusal)⟩
      | .ok (.inr t) => s := t
    return ⟨h.effects,.error unfinished⟩

end Wayland

/-! ## X11 -/

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

/-- A small X server. After the first quiet wait it may send one key press. -/
private structure Server extends Host where
  greeted : Bool := false
  serial : Nat := 0
  window : ByteArray := .empty
  output : ByteArray := .empty
  press : Bool := false
  registry : Driver.XHost.Registry Msg Nat Nat := {}

private abbrev X := ExceptT Error (StateM Server)

private instance : MonadStateOf Host X where
  get := return (← getThe Server).toHost
  set h := modifyThe Server fun s => {s with toHost := h}
  modifyGet f := do
    let s ← getThe Server
    let (a,h) := f s.toHost
    set {s with toHost := h}
    return a

private def Server.request (s : Server) (b : ByteArray) : Server :=
  let n := s.serial + 1
  let s := {s with serial := n}
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let reply := fun xs : Array UInt8 => {s with output := s.output ++ packet (#[1,0,lo,hi] ++ xs)}
  match b[0]?.getD 0 with
  | 1 => if s.window.isEmpty then {s with window := b.extract 4 8} else s
  | 16 => reply #[0,0,0,0,100+lo]
  | 20 | 43 | 98 | 119 => reply #[]
  | 101 => {s with output := s.output ++ packet #[1,2,lo,hi,4] ++
      (X11.Wire.Values.ofList 0 [0xff09,0xff09,32,32]).words}
  | _ => s

private def Server.accept (s : Server) (b : ByteArray) : Server := Id.run do
  if !s.greeted then return {s with greeted := true,output := hello}
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    let size := 4*((b[pos+2]?.getD 0).toNat + 256*(b[pos+3]?.getD 0).toNat)
    if pos ≥ b.size || size == 0 then return s
    s := s.request (b.extract pos (pos+size))
    pos := pos + size
  return s

private def Server.key (s : Server) : ByteArray :=
  let zero : ByteArray := ⟨#[0,0,0,0]⟩
  let head : ByteArray := ⟨#[2,8,s.serial.toUInt8,(s.serial/256).toUInt8,1,0,0,0,42,0,0,0]⟩
  packet (head ++ s.window ++ zero ++ ⟨#[1,0,1,0,1,0,1,0,0,0,1]⟩).data

private def x11Ops : Driver.XHost.Ops X Unit Msg Nat Nat Nat where
  checked r := match r with | .ok a => pure a | .error e => throw e
  attempt act := do try return .ok (← act) catch e => return .error e
  defaultDisplay := pure ""
  credentials _ _ := pure (.empty,.empty)
  startupFonts _ := throw unfinished
  display _ k := k ()
  clock := return (← getThe Server).now
  entropy := pure .empty
  read _ n := do
    let s ← getThe Server
    set {s with output := s.output.extract n s.output.size}
    return if s.output.isEmpty then none else some (s.output.extract 0 n)
  write _ b off := do
    let bytes := b.extract off b.size
    modifyThe Server (·.accept bytes)
    return bytes.size
  checkedWrite _ _ _ _ := throw unfinished
  poll _ _ _ := throw unfinished
  pair _ _ _ _ _ := throw unfinished
  wait _ writing ns := do
    let s ← getThe Server
    if writing then return .decode 2
    if !s.output.isEmpty then return .decode 1
    if s.press && !s.window.isEmpty then
      set {s with press := false,output := s.key}
      return .decode 1
    let some ns := ns | throw unfinished
    set {s with now := s.now + ns}
    return .decode 0
  close _ := pure ()
  peer _ _ := throw unfinished
  jobs := jobs
  get := return (← getThe Server).registry
  save r := modifyThe Server fun s => {s with registry := r}
  drive initial step := do
    let mut s := initial
    for _ in [:2000] do
      match ← step s with
      | .inl stats => return stats
      | .inr next => s := next
    throw unfinished

private def x11 (fonts : LayoutFonts lim) (script : Script) : Ran :=
  let cfg : X11.Backend.Config Msg lim :=
    {startup := {title := "Refusal",size := ⟨32,32⟩},fonts,controlMotion := false}
  let run : X Driver.Stats := Driver.XHost.run x11Ops () (program script) cfg .empty .empty
    .ordinary none .display
  let (result,s) := run.run {press := script.pressed}
  ⟨s.effects,result.map fun s => (s.code,s.refused,s.refusal)⟩

/-! ## Cases -/

/-- A token that the runtimes of this test have not issued. -/
private def forged : Option UserActivation :=
  (Activation.State.initial.observe
    {raw := .pointer {action := .down 1,position := ⟨1,1⟩}}).2

private def note : NotificationRequest := {id := "n",title := "t"}

private def dialog : DialogRequest := {id := 1,mode := .openFile}
private def unheld : Error := .invalidArgument "drag requires a live press"
private def absent : Error := .notFound "scroll owner"

/-- Commands that every backend refuses in the same way, with the reasons. -/
private def common (t : UserActivation) : List (String × Script × List Error) := [
  ("nothing refused",.start [],[]),
  ("nothing refused, after a key",.press fun _ => [],[]),
  ("openURI, unknown token",.start [.openURI t "https://example.org"],[Cmd.denied]),
  ("notify, unknown token",.start [.notify t note],[Cmd.denied]),
  ("removeNotification, unknown token",.start [.removeNotification t "n"],[Cmd.denied]),
  ("openDialog, unknown token",.start [.openDialog t dialog],[Cmd.denied]),
  ("startDrag, unknown token",.start [.startDrag t "x"],[Cmd.denied]),
  ("clipboardWrite, unknown token",.start [.clipboardWrite t "x"],[Cmd.denied]),
  ("startDrag, no button held",.press fun live => [.startDrag live "x"],[unheld]),
  ("scrollTo, no such node",.start [.scrollTo {path := default,kind := .scrollView} 0],[absent]),
  ("several",.start [.openURI t "x",.scrollTo {path := default,kind := .scrollView} 0,.notify t note],
    [Cmd.denied,Cmd.denied,absent])]

private def check (backend : String) (run : Script → Ran)
    (cases : List (String × Script × List Error)) (t : UserActivation) : IO Nat := do
  let mut failed := 0
  for (name,script,reasons) in cases do
    let r := run script
    failed := failed + (← expect s!"{backend}: {name} ({r})" (r.complete reasons))
  for (name,cmds) in [("",[]),(" after a refusal",[.openURI t "x"])] do
    let r := run (.broken cmds)
    failed := failed + (← expect s!"{backend}: a failed frame ends the run{name} ({r})"
      (r.effects == [41] && r.code matches .error (.limitExceeded .paragraphBytes ..)))
  return failed

/-- Refused commands leave the X11, AppKit, Wayland and Win32 loops running. -/
def suite : Suite where
  name := "backend.refusal"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "refusal font" false
    let some t := forged | return ← expect "forged token" false
    let fonts := LayoutFonts.single face
    let desktop := fun live => [.openURI live "x",.notify live note,.removeNotification live "n"]
    let common := common t
    let gone := Error.notFound "retired command window"
    let a ← check "x11" (x11 fonts) (common ++ [
      ("announce",.start [.announce "hello"],[.unsupported "X11 announcements"]),
      ("file dialog",.press fun live => [.openDialog live dialog],[.unsupported "X11 file dialogs"]),
      ("closed window",.leave [.openURI t "x",.task ⟨fun _ => .other⟩],[gone,gone])]) t
    let service := Error.unsupported "AppKit desktop services"
    let b ← check "appkit" (mac fonts) (common ++ [
      ("announce",.start [.announce "hello"],[service]),
      ("not carried out",.press desktop,[service,service,service]),
      ("no pasteboard and no panel",.press fun live =>
          [.clipboardWrite live "x",.clipboardRead fun _ => .other,.openDialog live dialog],
        [.unsupported "AppKit pasteboard",.unsupported "AppKit pasteboard",
         .unsupported "AppKit panels"])]) t
    let service := Error.unsupported "Wayland desktop services"
    let c ← check "wayland" (wayland fonts) (common ++ [
      ("announce",.start [.announce "hello"],[service]),
      ("not carried out",.press fun live => desktop live ++
          [.clipboardWrite live "x",.clipboardRead fun _ => .other,.openDialog live dialog],
        List.replicate 2 (.unsupported "Wayland clipboard without a data device") ++
          List.replicate 4 service)]) t
    let service := Error.unsupported "Win32 desktop services"
    let d ← check "win32" (win fonts) (common ++ [
      ("announce",.start [.announce "hello"],[service]),
      ("copy and paste",.press fun live => [.clipboardWrite live "x",.clipboardRead fun _ => .other],[]),
      ("not carried out",.press fun live => desktop live ++ [.openDialog live dialog],
        List.replicate 3 service ++ [.unsupported "Win32 file dialogs"])]) t
    return a+b+c+d

end Tests.Backend.Refusal

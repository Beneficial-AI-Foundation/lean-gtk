import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # The mouse pointer in the X11 loop against a scripted server (Plan.md §4.10 B-3 to B-5;
docs/requests-plan.md §5.4)

The server executes the client's bytes. It keeps fonts, cursors and the cursor attribute of each
window, answers a wrong ID with an error as a real one does, and refuses what the test says. The
checks name what `Spec/Correctness/X11Cursor.lean` states and run it on the loop of the driver.
-/

namespace Tests.X11.PointerLoop
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire
open LeanGtk.X11.Cursor (Shape)

/-- A short queue, so that the tests can fill it. -/
private def lim : Limits := {Limits.default with eventQueue := 128}

private structure Model where
  main : PointerShape := .arrow
  aux : PointerShape := .arrow
  auxiliary : Bool := false

private inductive Msg where
  | main (x : PointerShape) | aux (x : PointerShape) | auxiliary (on : Bool)

private abbrev S := X11.Multi.State Model Msg Nat Nat lim

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

private def app : Program Model Msg Nat Nat where
  init := ({},[])
  update msg m := match msg with
    | .main x => ({m with main := x},[])
    | .aux x => ({m with aux := x},[])
    | .auxiliary on => ({m with auxiliary := on},[])
  scene m :=
    let main := Window "A" (Spacer |>.pointer m.main)
    if m.auxiliary then main.addWindow (.named "aux") "B" (Spacer |>.pointer m.aux) {initial := some ⟨24,20⟩}
    else main

/-- What this server refuses. -/
private inductive Refusal where
  | none | font | cursor (shape : Shape) | attribute
  deriving BEq

private structure World where
  refusal : Refusal := .none
  client : S
  serial : Nat := 0
  windows : List UInt32 := []
  fonts : List UInt32 := []
  /-- Cursors with their glyphs. -/
  cursors : List (UInt32 × UInt16) := []
  /-- The glyph over each window, if it has a cursor of its own. -/
  shown : List (UInt32 × UInt16) := []
  /-- Requests about cursors and fonts, by opcode. -/
  log : Array UInt8 := #[]
  output : Array ByteArray := #[]
  sent : Nat := 0
  refused : List Error := []
  errors : Nat := 0
  wake : Option Nat := none
  exit : Option UInt32 := none

private def World.request (s : World) (b : ByteArray) : Option World := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let op ← b[0]?
  let s := {s with serial := n,sent := s.sent + 1}
  let caps : Request.Caps := ⟨65535,none⟩
  let say := fun (s : World) b => {s with output := s.output.push b}
  let reply := fun xs : Array UInt8 => say s (packet (#[1,0,lo,hi] ++ xs))
  let note := {s with log := s.log.push op}
  let fail := fun (code : UInt8) (id : UInt32) =>
    say {note with errors := s.errors + 1} (packet (#[0,code,lo,hi] ++ (Fields.w32 id).data ++ #[0,0,op]))
  match op with
  | 1 =>
    let .createWindow _ id .. ← (WindowRequest.decode lim caps b).toOption | none
    return {s with windows := id :: s.windows}
  | 2 =>
    let .changeWindowAttributes w attrs ← (WindowRequest.decode lim caps b).toOption | none
    guard (s.windows.contains w)
    if attrs.mask != 0x4000 then return s
    let (id,_) ← (Reader.ofBytes attrs.words).u32le.toOption
    if s.refusal == .attribute && id != 0 then return fail 11 id
    let rest := note.shown.filter (·.1 != w)
    if id == 0 then return {note with shown := rest}
    let some glyph := s.cursors.lookup id | return fail 6 id
    return {note with shown := (w,glyph) :: rest}
  | 4 =>
    let .destroyWindow id ← (WindowRequest.decode lim caps b).toOption | none
    guard (s.windows.contains id)
    return {s with windows := s.windows.erase id,shown := s.shown.filter (·.1 != id)}
  | 45 =>
    let .openFont id name ← (GraphicsRequest.decode lim caps b).toOption | none
    guard (name == "cursor".toUTF8)
    if s.refusal == .font then return fail 15 id
    return {note with fonts := id :: note.fonts}
  | 46 =>
    let .closeFont id ← (GraphicsRequest.decode lim caps b).toOption | none
    if !s.fonts.contains id then return fail 7 id
    return {note with fonts := note.fonts.erase id}
  | 94 =>
    let .createGlyphCursor id font mask glyph under .. ← (GraphicsRequest.decode lim caps b).toOption
      | none
    guard (font == mask && under == glyph + 1)
    if !s.fonts.contains font then return fail 7 font
    if let .cursor x := s.refusal then
      if x.glyph == glyph then return fail 11 id
    return {note with cursors := (id,glyph) :: note.cursors}
  | 95 =>
    let .freeCursor id ← (GraphicsRequest.decode lim caps b).toOption | none
    if !s.cursors.any (·.1 == id) then return fail 6 id
    return {note with cursors := note.cursors.filter (·.1 != id)}
  | 16 => return reply #[0,0,0,0,100+lo]
  | 20 | 43 | 98 | 119 => return reply #[]
  | 101 => return say s (packet #[1,2,lo,hi,4] |>.append (Values.ofList 0 [97,65,98,66]).words)
  | _ => return s

private def World.batch (s : World) (b : ByteArray) : Option World := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*((← b[pos+2]?).toNat + 256*(← b[pos+3]?).toNat)
    guard (pos < stop && stop ≤ b.size)
    s ← s.request (b.extract pos stop)
    pos := stop
  return s

/-- One input and all its continuations. The server's answers wait in `output`. -/
private def World.input (s : World) (e : X11.Multi.Input Msg Nat) : Option World := do
  let mut s := s
  let mut e := e
  for _ in [:400] do
    let (client,o) ← (X11.Multi.step s.client e).toOption
    guard (o.outputs.all (·.errors.isEmpty))
    s ← World.batch {s with client,refused := s.refused ++ o.refused} o.display
    e := .pump
    if !o.more then return {s with exit := o.exit,wake := o.wakeAt}
  none

private def World.settle (s : World) : Option World := do
  let mut s := s
  for _ in [:200] do
    if s.output.isEmpty || s.exit.isSome then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  none

private abbrev Fonts := LayoutFonts lim

private def World.owner (s : World) (key : WindowKey) : Option WindowRoster.Owner :=
  s.client.runtime.bind (·.state.roster.owner? key)

/-- The program changes something by itself. -/
private def World.tell (s : World) (msg : Msg) : Option World := do
  s.input (.service (← s.owner .main) msg)

private def crossing (s : World) (w : UInt32) : ByteArray :=
  packet (#[7,0,s.serial.toUInt8,(s.serial/256).toUInt8,0,0,0,1] ++ (Fields.w32 42).data ++
    (Fields.w32 w).data ++ #[0,0,0,0, 0,0,0,0, 5,0,5,0, 0,0,0,2])

private def World.xid (s : World) (key : WindowKey) : Option UInt32 := do
  let w ← (← s.client.session).windowOf (← s.owner key)
  return w.id

/-- The pointer moves into a window. -/
private def World.enter (s : World) (key : WindowKey) : Option World := do
  s.input (.display (crossing s (← s.xid key)))

private def opening (fonts : Fonts) (refusal : Refusal := .none) : Option World := do
  let cfg : X11.Backend.Config Msg lim := {startup := {title := "Test",size := ⟨32,32⟩},fonts}
  let (client,_) ← (X11.Multi.start app cfg).toOption
  let s ← (← World.input {refusal,client} (.display hello)).settle
  guard (s.windows.length == 1 && s.log.isEmpty)
  s.enter .main

private def quit (s : World) (held : Nat := 0) : Option World := do
  let t ← (← s.input .quit).settle
  guard (t.exit == some 0 && t.windows.isEmpty && t.fonts.isEmpty && t.cursors.length == held)
  guard (t.refusal != .none || t.errors == 0)
  return t

private def World.glyph (s : World) (key : WindowKey) : Option (Option UInt16) := do
  return s.shown.lookup (← s.xid key)

/-- The window shows this shape. The arrow is the cursor of the parent. -/
private def World.shows (s : World) (key : WindowKey) (x : Shape) : Bool :=
  s.glyph key == some (if x == .arrow then none else some x.glyph)

/-- A program that names only the arrow sends nothing, from the start to the end. -/
private def plain (fonts : Fonts) : Option Unit := do
  let s ← (← (← opening fonts).tell (.auxiliary true)).settle
  let s ← (← s.enter (.named "aux")).tell (.aux .arrow)
  guard (s.wake.isNone && (← quit s).log.isEmpty)

/-- The font and a cursor on first use, then only attributes, each on a change. -/
private def reuse (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts).tell (.main .pointer)
  guard (s.log == #[45,94,2] && s.shows .main .pointer && s.wake.isNone)
  let s ← s.tell (.main .pointer)
  let s ← s.enter .main
  guard (s.log.size == 3)
  let s ← s.tell (.main .arrow)
  guard (s.log == #[45,94,2,2] && s.shows .main .arrow)
  let s ← s.tell (.main .text)
  let s ← s.tell (.main .pointer)
  guard (s.log == #[45,94,2,2,94,2,2] && s.shows .main .pointer && s.refused.isEmpty)
  -- Two cursors, then the font, before the window.
  let t ← quit s
  guard (t.log.extract 7 == #[95,95,46])

/-- Every shape has its own cursor, made once. -/
private def all (fonts : Fonts) : Option Unit := do
  let shapes : List PointerShape := [.arrow,.pointer,.text,.crosshair,.move,.wait,.help,.horizontal,
    .vertical,.northWest,.northEast,.southWest,.southEast]
  let mut s ← opening fonts
  for x in shapes ++ shapes.reverse do
    s ← s.tell (.main x)
    guard (s.shows .main (.ofPointer x))
  guard ((s.log.filter (· == 94)).size == 12 && (s.log.filter (· == 45)).size == 1)
  discard <| quit s

/-- Two windows share the cursors. The second closes, and one with its name opens as an arrow. -/
private def windows (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts).tell (.main .text)
  let s ← (← s.tell (.auxiliary true)).settle
  guard (s.windows.length == 2 && s.shows (.named "aux") .arrow && s.shows .main .text)
  let s ← (← s.enter (.named "aux")).tell (.aux .text)
  guard (s.log == #[45,94,2,2] && s.shows (.named "aux") .text && s.shows .main .text)
  let s ← (← s.tell (.auxiliary false)).settle
  guard (s.windows.length == 1 && s.shows .main .text)
  let s ← (← s.tell (.auxiliary true)).settle
  guard (s.windows.length == 2 && s.shows (.named "aux") .arrow && s.log.size == 4)
  let s ← s.enter (.named "aux")
  guard (s.log.size == 5 && s.shows (.named "aux") .text)
  discard <| quit s

/-- A refusal has one reason, ends nothing and is not tried again. -/
private def refusals (fonts : Fonts) : Option Unit := do
  let changes : List PointerShape := [.pointer,.text,.pointer,.wait,.arrow,.pointer]
  let mut s ← opening fonts
  -- No font. The two requests that were already on the way fail too.
  s ← (← (← opening fonts .font).tell (.main .pointer)).settle
  guard (s.log == #[45,94,2] && s.refused.length == 1 && s.shows .main .arrow)
  for x in changes do s ← (← s.tell (.main x)).settle
  guard (!s.log.contains 95 && (s.log.filter (· == 94)).size == 1 && s.refused.length == 1 &&
    (s.log.filter (· == 45)).size == 1 && s.shows .main .arrow)
  guard ((← quit s).log == s.log)
  -- One shape. The pointer stays as it was, and the others go on.
  s ← (← opening fonts (.cursor .pointer)).tell (.main .text)
  s ← (← s.tell (.main .pointer)).settle
  guard (s.shows .main .text && s.refused.length == 1)
  for x in changes do s ← (← s.tell (.main x)).settle
  guard ((s.log.filter (· == 94)).size == 3 && s.refused.length == 1 && s.shows .main .arrow)
  s ← s.tell (.main .wait)
  guard (s.shows .main .wait)
  discard <| quit s
  -- The attribute itself. The cursor exists and is given up, so the server frees it at the end.
  s ← (← (← opening fonts .attribute).tell (.main .pointer)).settle
  guard (s.refused.length == 1 && s.shows .main .arrow)
  let t ← (← s.tell (.main .arrow)).tell (.main .pointer)
  guard ((t.log.filter (· == 94)).size == 1 && t.refused.length == 1)
  discard <| quit t 1

/-- An error with the same opcode for another request still closes the connection. -/
private def strict (fonts : Fonts) : Option Unit := do
  let s ← (← (← opening fonts).tell (.main .pointer)).settle
  let n := s.serial
  let error := fun (n : Nat) (code op : UInt8) =>
    packet #[0,code,n.toUInt8,(n/256).toUInt8,0,0,0,0,0,0,op]
  guard (X11.Multi.step s.client (.display (error n 6 2))).isOk
  -- The request before the font is a picture.
  guard !(X11.Multi.step s.client (.display (error (n-3) 9 72))).isOk
  guard !(X11.Multi.step s.client (.display (error n 6 94))).isOk

/-- The server stops answering. The queue fills up to its last place, and from then on only the
newest shape waits. A window that closes meanwhile gets nothing. -/
private def blocked (fonts : Fonts) : Option Unit := do
  let two ← (← (← opening fonts).tell (.auxiliary true)).settle
  let mut s ← (← two.enter (.named "aux")).tell (.aux .help)
  for i in [:300] do
    s ← s.tell (.main (if i % 2 == 0 then .pointer else .text))
  guard (s.sent < s.serial + 1 && s.client.session.any (·.client.seq.locked))
  let full := s.sent
  s ← s.tell (.main .crosshair)
  s ← s.tell (.aux .wait)
  s ← s.tell (.auxiliary false)
  guard (s.sent == full)
  let shut ← s.xid .main
  let before := s.log.size
  s ← s.settle
  -- The cross is made and shown. Nothing was made for the window that closed.
  guard (s.windows == [shut] && s.shows .main .crosshair)
  guard (s.log.extract before == #[94,2])
  guard (s.refused.isEmpty)
  discard <| quit s

/-- The program ends while the requests are on their way, or the connection is lost. -/
private def early (fonts : Fonts) : Option Unit := do
  for refusal in [Refusal.none,.font,.cursor .pointer] do
    let s ← (← opening fonts refusal).tell (.main .pointer)
    let t ← s.input .quit
    -- It frees resources that were refused before it knows. These errors do not matter either.
    let t ← t.settle
    guard (t.exit == some 0 && t.fonts.isEmpty && t.cursors.isEmpty)
    guard (t.errors == match refusal with | .none => 0 | .font => 5 | _ => 3)
  let s ← (← opening fonts).tell (.main .pointer)
  guard ((← s.input .disconnected).exit == some 1)

/-- Any changes in two windows, with any refusal: the server shows what is wanted or, for a shape that
it refused, what was there before. -/
private def random (fonts : Fonts) (xs : List Nat) : Bool := Option.isSome do
  let shapes : Array PointerShape := #[.arrow,.pointer,.text,.wait,.move]
  let refusal := match xs.headD 0 % 6 with
    | 0 => .font | 1 => .cursor .pointer | 2 => .cursor .wait | _ => .none
  let gone := fun x : PointerShape => x != .arrow &&
    (refusal == .font || refusal == .cursor (.ofPointer x))
  let mut s ← (← (← opening fonts refusal).tell (.auxiliary true)).settle
  s ← s.enter (.named "aux")
  let mut main := PointerShape.arrow
  let mut aux := PointerShape.arrow
  for x in xs do
    let shape := shapes[x / 3 % shapes.size]?.getD .arrow
    match x % 3 with
    | 0 => s ← s.tell (.main shape); if !gone shape then main := shape
    | 1 => s ← s.tell (.aux shape); if !gone shape then aux := shape
    | _ => pure ()
    if x % 2 == 0 then
      s ← s.settle
      guard (s.shows .main (.ofPointer main) && s.shows (.named "aux") (.ofPointer aux))
  s ← s.settle
  guard ((s.log.filter (· == 45)).size ≤ 1 && (s.log.filter (· == 94)).size ≤ 4)
  guard (s.wake.isNone && s.refused.length ≤ 1)
  let t ← (← s.input .quit).settle
  guard (t.exit == some 0 && t.fonts.isEmpty && t.cursors.isEmpty)

/-- First use, reuse, two windows, refusals, a blocked queue, early ends and the resources. -/
def suite : Suite where
  name := "x11.pointerLoop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "loop font" false
    let fonts := LayoutFonts.single face
    let a ← expect "a program without shapes sends nothing" (plain fonts).isSome
    let b ← expect "font and cursor once, attribute on a change" (reuse fonts).isSome
    let c ← expect "twelve cursors for thirteen shapes" (all fonts).isSome
    let d ← expect "two windows share, close and reopen" (windows fonts).isSome
    let e ← expect "a refusal is reported once and not tried again" (refusals fonts).isSome
    let f ← expect "other errors still close" (strict fonts).isSome
    let g ← expect "only the newest shape waits behind a full queue" (blocked fonts).isSome
    let h ← expect "an early end frees everything" (early fonts).isSome
    let i ← Kit.check "random changes and refusals" (.listOf 40 (.nat 9999)) (random fonts) 60
    return a+b+c+d+e+f+g+h+i

end Tests.X11.PointerLoop

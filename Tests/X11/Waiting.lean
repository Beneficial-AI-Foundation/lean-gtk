import LeanGtk.Backend.X11.Host
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import Tests.Kit.Suite

/-! # Bytes that wait in an X11 connection (Plan.md §4.1 S-7, review/PLAN.md §7b)

Each limit is met one below, exactly, and one above it. The first part drives a session against a server that
answers each request, the second one the whole loop. The statements are in `Spec/Stability/X11Waiting.lean`. -/

namespace Tests.X11.Waiting
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire
open WindowRoster (Owner)

variable {lim : Limits}

private def packet (p : Array UInt8) : ByteArray := ⟨p ++ Array.replicate (32-p.size) 0⟩

/-! ## A session -/

private def screen : Setup.Screen :=
  ⟨42,44,0xffffff,0,0,320,240,100,80,1,1,53,0,false,24,
    #[⟨24,#[⟨53,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,0x200000,0x1fffff,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[screen]⟩

private def reply (op lo hi : UInt8) : Option ByteArray :=
  match op with
  | 16 => some (packet #[1,0,lo,hi,0,0,0,0,100+lo])
  | 101 => some (packet #[1,2,lo,hi,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 20 | 43 | 98 | 119 => some (packet #[1,0,lo,hi])
  | _ => none

/-- Send all requests and take all answers. -/
private def pump (s : MultiSession.State lim) : Option (MultiSession.State lim) := do
  let mut state := s
  for _ in [:200] do
    let some w ← state.poll.toOption | do
      guard (state.pending == 0 && state.pendingBytes == 0)
      return state
    state := w.state
    if let some bytes := reply (← w.bytes[0]?) w.serial.toUInt8 (w.serial/256).toUInt8 then
      let .ready t _ _ next ← (state.receiveBatches (Reader.ofBytes bytes)).toOption | none
      guard next.atEnd
      state := t
  none

private def launch (lim : Limits) : Option (MultiSession.State lim) := do
  pump (← (MultiSession.start {title := "",size := ⟨20,10⟩} (← (Client.start lim info).toOption)).toOption)

private def owner (n : Nat) : Owner := ⟨.number n,n+1⟩

private def text (n : Nat) : String := String.ofList (List.replicate n 'a')

private def opened (s : MultiSession.State lim) : Nat → Option (MultiSession.State lim)
  | 0 => some s
  | n+1 => do pump (← ((← opened s n).openWindow (owner n) "W" {}).toOption)

/-- A request with its header of 24 bytes has at most `displayReply` bytes. The title is the largest one here,
and it stands in two properties. -/
private def requests : Bool := Option.isSome do
  let s ← opened (← launch {Limits.default with displayReply := 1000}) 1
  let below ← (s.update (owner 0) (text 975) {}).toOption
  let exact ← (s.update (owner 0) (text 976) {}).toOption
  guard (s.pendingBytes == 0 && below.pendingBytes == 2*975 && exact.pendingBytes == 2*976)
  guard (exact.pendingBytes ≤ exact.pending*1000)
  let .error (.limitExceeded .displayReply _ 1000) := s.update (owner 0) (text 977) {} | none

/-- With `children` 3 a session has place for six windows. -/
private def windows : Bool := Option.isSome do
  let s ← launch {Limits.default with children := 3}
  let below ← opened s 5
  let exact ← opened s 6
  guard (below.slots.length == 5 && exact.slots.length == 6)
  let .error (.limitExceeded .children 7 6) := exact.openWindow (owner 6) "W" {} | none

/-! ## The loop -/

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def still : Program Unit Unit Unit Unit where
  init := ((),[])
  update _ _ := ((),[])
  scene _ := Window "A" (Spacer.onTap ())

private structure World (lim : Limits) where
  client : X11.Multi.State Unit Unit Unit Unit lim
  serial : Nat := 0
  output : Array ByteArray := #[]
  /-- The most bytes of pixels in waiting frames, and of requests in the session. -/
  staged : Nat := 0
  requests : Nat := 0

private def World.batch (s : World lim) (b : ByteArray) : Result (World lim) := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*(((b[pos+2]?).getD 0).toNat + 256*((b[pos+3]?).getD 0).toNat)
    if stop ≤ pos || stop > b.size then throw (.notFound "request")
    let n := s.serial+1
    s := {s with serial := n}
    if let some r := reply ((b[pos]?).getD 0) n.toUInt8 (n/256).toUInt8 then s := {s with output := s.output.push r}
    pos := stop
  return s

private def World.input (s : World lim) (e : X11.Multi.Input Unit Unit) : Result (World lim) := do
  let mut s := s
  let mut e := e
  for _ in [:2000] do
    let (client,o) ← X11.Multi.step s.client e
    s ← World.batch {s with
      client,staged := max s.staged client.stagedPixels
      requests := max s.requests (client.session.elim 0 (·.pendingBytes))} o.display
    e := .pump
    if !o.more then return s
  throw (.notFound "end of the input")

private def begun (lim : Limits) (font : Face lim) (side : Len) : Result (World lim) := do
  let cfg : X11.Backend.Config Unit lim :=
    {startup := {title := "Test",size := ⟨side,side⟩},fonts := .single font,quantum := 1}
  let (client,_) ← X11.Multi.start still cfg
  let mut s ← World.input {client} (.display hello)
  for _ in [:200] do
    if s.output.isEmpty then return s
    s ← World.input {s with output := #[]} (.display (s.output.foldl (· ++ ·) .empty))
  throw (.notFound "end of the answers")

private def least (side reply : Nat) : Limits := {Limits.default with side,displayReply := reply}

/-- The first frame of a window that has the largest side waits as one full surface, and then as a request.
One row or column more is refused. -/
private def frames (bytes : ByteArray) : Bool := Option.isSome do
  let font ← (Face.parse (least 32 65536) bytes).toOption
  let below ← (begun _ font 31).toOption
  guard (below.staged == 4*(31*31) && below.requests ≥ 4*(31*31))
  let exact ← (begun _ font 32).toOption
  guard (exact.staged == 4*(32*32) && exact.requests ≥ 4*(32*32))
  guard (exact.client.stagedPixels == 0 && exact.client.copyingPixels == 0)
  let .error (.limitExceeded .side 33 32) := begun _ font 33 | none

/-- `n` bytes of events that nobody asked for. The loop decodes one in each step. -/
private def flood (n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => if i.val % 32 == 0 then 34 else 0⟩

/-- All bytes that the server sent wait in the reader, up to `displayReply`. Each event that is decoded leaves
32 bytes less, and new input has place only then. -/
private def unread (bytes : ByteArray) : Bool := Option.isSome do
  let font ← (Face.parse (least 32 8192) bytes).toOption
  let s := (← (begun _ font 32).toOption).client
  guard (s.buffered == 0)
  let below ← (X11.Multi.step s (.display (flood 8191))).toOption
  let exact ← (X11.Multi.step s (.display (flood 8192))).toOption
  guard (below.1.buffered == 8159 && exact.1.buffered == 8160 && exact.2.more)
  let .error (.limitExceeded .displayReply 8193 8192) := X11.Multi.step s (.display (flood 8193)) | none
  -- An event that is not complete stays whole, and what is left counts with what comes.
  let part ← (X11.Multi.step s (.display (flood 31))).toOption
  guard (part.1.buffered == 31 && !part.2.more)
  let more ← (X11.Multi.step part.1 (.display (flood 8161))).toOption
  guard (more.1.buffered == 8160)
  let .error (.limitExceeded .displayReply 8193 8192) := X11.Multi.step part.1 (.display (flood 8162)) | none
  -- The end of the connection drops everything.
  let last ← (X11.Multi.step exact.1 .disconnected).toOption
  guard (last.1.buffered == 0 && last.1.stagedPixels == 0 && last.1.session.isSome)

/-- Bytes of requests, windows, pixels and input at their limits. -/
def suite : Suite where
  name := "x11.waiting"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    return (← expect "a request of displayReply bytes" requests) +
      (← expect "twice children windows" windows) +
      (← expect "a frame of the largest side" (frames bytes)) +
      (← expect "input that was not decoded" (unread bytes))

end Tests.X11.Waiting

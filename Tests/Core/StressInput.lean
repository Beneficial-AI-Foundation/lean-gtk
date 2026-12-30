import LeanGtk.App.Route
import LeanGtk.Audio.Clip
import LeanGtk.Audio.Voices
import LeanGtk.Audio.Wav
import LeanGtk.Backend.AtSpi.Accessible
import LeanGtk.Backend.DBus.Wire.Message
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Pulse.Client
import LeanGtk.Backend.Win.Clipboard
import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.XSettings

/-! # Crafted messages and sound files on a small stack (Plan.md §4.1 S-4, review/PLAN.md §7c)

Cases for `Tests/Core/Stress.lean`: a name, the size of the ordinary run, the full size and the check. Each input
has one kind of part as often as possible. They run in a child process with a stack of 1 MiB. -/

namespace Tests.Core.StressInput
open LeanGtk LeanGtk.Audio

/-- One payload loop with the count of the ordinary run and of the full run. -/
abbrev Entry := String × Nat × Nat × (Nat → IO Bool)

/-- `n` copies of the same bytes. -/
private def times (n : Nat) (part : ByteArray) : ByteArray :=
  n.fold (fun _ _ out => out ++ part) (ByteArray.emptyWithCapacity (n * part.size))

private def fails {α : Type} (r : Result α) (test : Error → Bool) : Bool :=
  match r with
  | .ok _ => false
  | .error e => test e

/-! ## Sound -/

private def wide : Limits := {Limits.default with audioReply := 1000000000, audioClip := 1000000000}

/-- A wave file with `n` empty chunks of an unknown name before the sound. -/
private def wave (n : Nat) (last : ByteArray) : Option (Pcm × Result Pcm) := do
  let p := Pcm.ofFn {} 3 fun f _ => f
  let file ← (Wav.encode wide p).toOption
  let body := "WAVE".toUTF8 ++ times n ("junk".toUTF8 ++ ⟨#[0,0,0,0]⟩) ++ file.extract 12 file.size ++ last
  let size := ((Bytes.Writer.empty 4).u32le body.size.toUInt32).bytes
  return (p,Wav.decode wide ("RIFF".toUTF8 ++ size ++ body))

private def sound : List Entry := [
  ("sound, empty chunks of a wave file",100000,3000000,fun n => do
    let some (p,.ok back) := wave n .empty | return false
    let some (_,cut) := wave n ⟨#[1]⟩ | return false
    return back == p && !cut.isOk),
  ("sound, voices that repeat one frame",20000,262144,fun n => do
    let s : Audio.Spec := {}
    let some (clip,pool) := show Option _ from do
      let clip ← (Clip.ofPcm .default (Pcm.ofFn s 1 fun _ _ => 100)).toOption
      let mut pool ← (Voices.create .default s).toOption
      for _ in [0:4] do pool := (← (pool.play clip {speed := ⟨64,1,by decide,by decide⟩, looping := true}).toOption).2
      return (clip,pool)
      | return false
    let .ok (out,next) := pool.render n | return false
    return clip.frames == 1 && out.frames == n && next.count == 4 && out.sample (n - 1) 0 == 400),
  ("sound, small packets of the server",100000,3000000,fun n => do
    let .ok one := Pulse.Wire.Frame.encodeAudio wide 7 ⟨#[1,2,3,4]⟩ | return false
    let (found,rest) := Pulse.Client.scanFrom wide (times n one ++ one.extract 0 9) 0 []
    let .ok (s,_) := Pulse.Client.start (κ := Nat) wide "stress" .zero | return false
    let step := s.receive (times n one ++ one.extract 0 9)
    return found.length == n && rest.toOption.any (·.size == 9) && step.events.isEmpty &&
      step.state.buffer.size == 9),
  ("sound, one packet in many parts",20000,65000,fun n => do
    -- The payload is one block of bytes, and each byte of the packet comes alone.
    let .ok data := Pulse.Wire.Value.encodeAll wide [.bytes ⟨Array.replicate n 1⟩] | return false
    let .ok packet := Pulse.Wire.Frame.encodeControl wide data | return false
    let .ok (s,_) := Pulse.Client.start (κ := Nat) wide "stress" .zero | return false
    let s := (packet.extract 0 (packet.size - 1)).foldl (fun s b => (s.receive ⟨#[b]⟩).state) s
    return s.buffer.size == packet.size - 1 && (s.receive ⟨#[1]⟩).events.size == 1),
  ("sound, values of a packet",100000,10000000,fun n => do
    let .ok vs := Pulse.Wire.Value.decodeAll wide (times n ⟨#[0x4E]⟩) | return false
    return vs.length == n && !(Pulse.Wire.Value.decodeAll wide (times n ⟨#[0x4E]⟩ ++ ⟨#[0]⟩)).isOk),
  ("sound, entries of a property list",100000,1000000,fun n => do
    let entry : ByteArray := ⟨#[0x74,0,0x4C,0,0,0,0,0x78,0,0,0,0]⟩
    let .ok vs := Pulse.Wire.Value.decodeAll wide (⟨#[0x50]⟩ ++ times n entry ++ ⟨#[0x4E]⟩) | return false
    let .ok again := Pulse.Wire.Value.encodeAll wide vs | return false
    return again.size == 12 * n + 2 && !(Pulse.Wire.Value.decodeAll wide (⟨#[0x50]⟩ ++ times n entry)).isOk)]

/-! ## Messages of a bus -/

section
open DBus.Wire (Signature Message)

private def many : Limits := {Limits.default with displayReply := 1000000000, nodes := 10000000, children := 10000000}

private def le32 (n : Nat) : ByteArray := ((Bytes.Writer.empty 4).u32le n.toUInt32).bytes

private def body (lim : Limits) (signature : String) (data : ByteArray) : Result (List DBus.Wire.Value) := do
  DBus.Wire.Value.decode lim .little (← Signature.ofString signature) data

/-- A body that is read and written back. `parts` is what each element gives. -/
private def both (signature : String) (data : ByteArray) (nodes : Nat) : Bool :=
  match Signature.ofString signature, body many signature data with
  | .ok s,.ok vs => DBus.Wire.Value.nodesAll vs == nodes &&
    (DBus.Wire.Value.encode many .little s vs).toOption == some data &&
    fails (body {many with nodes := nodes - 1} signature data) (· matches .limitExceeded .nodes ..)
  | _,_ => false

private def nestedKey (n : Nat) : LeanGtk.Value :=
  n.fold (fun i _ v => match i % 3 with
    | 0 => .list [v]
    | 1 => .record [("a",v)]
    | _ => .variant "b" v) .unit

private def bus : List Entry := [
  ("bus, bytes of an array",100000,1000000,fun n =>
    return both "ay" (le32 n ++ times n ⟨#[7]⟩) (n + 1)),
  ("bus, entries of a dictionary",50000,500000,fun n =>
    -- The last entry has no padding behind it.
    let data := n.fold (fun i _ b => b ++ le32 i ++ ⟨#[5]⟩ ++ (if i + 1 < n then ⟨#[0,0,0]⟩ else .empty))
      (le32 (8 * n - 3) ++ le32 0)
    return both "a{uy}" data (3 * n + 1)),
  ("bus, variants inside each other",100000,3000000,fun n =>
    let data (k : Nat) := times k ⟨#[1,0x76,0]⟩ ++ ⟨#[1,0x79,0,5]⟩
    return both "v" (data 63) 65 && !(body many "v" (data 64)).isOk && !(body many "v" (data n)).isOk),
  ("bus, header fields of a message",50000,500000,fun n =>
    let one (code : UInt8) : ByteArray := ⟨#[code,1,0x79,0,5,0,0,0]⟩
    let last : ByteArray := ⟨#[11,1,0x79,0,5]⟩
    -- A message of an unknown kind needs no field. The same extension twice is refused.
    let read (fields : ByteArray) := Message.unpack many 0 ⟨.little,9,0,1,fields,.empty⟩
    return (read (one 10 ++ last)).isOk && !(read (times n (one 10) ++ last)).isOk &&
      (DBus.Wire.Value.decodeFields many .little (times n (one 10) ++ last)).toOption.any (·.length == n + 1)),
  ("bus, signatures at the limit",300,10000,fun n =>
    let text (s : String) (k : Nat) := String.join (List.replicate k s)
    let bad := [text "a" 255,text "(" 255,text "a" 254 ++ "y",text "(" 127 ++ "y" ++ text ")" 127,text "a{y" 63 ++ "y",
      text "(y)" 85 ++ "y",text "y" 1000000]
    return (List.range n).all (fun i => (Signature.ofString (bad.getD (i % 7) "")).isOk == false) &&
      (Signature.ofString (text "a" 32 ++ text "(" 32 ++ "y" ++ text ")" 32)).isOk &&
      (Signature.ofString (text "(y)" 85)).isOk),
  ("bus, levels inside the key of a view",99999,3000000,fun n =>
    let id (v : LeanGtk.Value) : NodeId := ⟨IdPath.root.child 0 (some v),.text,none⟩
    let start := (AtSpi.parityId (id .unit)).utf8ByteSize
    -- "l1:", "r1:" with "1:a", and "v" with "1:b".
    return (AtSpi.parityId (id (nestedKey n))).utf8ByteSize == start + n / 3 * (3 + 6 + 4))]

end

/-! ## Displays -/

/-- A monitor without outputs. The name is its number. -/
private def monitor (i : Nat) : ByteArray :=
  le32 (i + 1) ++ ⟨#[0,0,0,0, 0,0,0,0, 0x80,7,0x38,4, 0,0,0,0, 0,0,0,0]⟩

/-- A setting with an integer. The name has the letter `n` and seven digits. -/
private def setting (i : Nat) : ByteArray :=
  ⟨#[0,0,8,0]⟩ ++ ("n" ++ (toString (10000000 + i)).drop 1).toUTF8 ++ le32 1 ++ le32 i

private def display : List Entry := [
  -- 699 049 monitors fill the largest reply.
  ("display, monitors of a reply",50000,699049,fun n =>
    let rows := n.fold (fun i _ b => b ++ monitor i) .empty
    let reply (count : Nat) (rows : ByteArray) := ⟨#[1,0,1,0]⟩ ++ le32 (rows.size / 4) ++ le32 5 ++ le32 count ++
      ⟨Array.replicate 16 0⟩ ++ rows
    let read (b : ByteArray) := X11.RandR.decode .default 1 .monitors b
    return (match read (reply n rows) with
        | .ok (.monitors v) => v.monitors.size == n
        | _ => false) &&
      !(read (reply (n + 1) (rows ++ monitor 0))).isOk),
  ("display, settings of a manager",4096,4096,fun n =>
    let read (n : Nat) := X11.XSettings.decode .default
      (n.fold (fun i _ b => b ++ setting i) (⟨#[0,0,0,0]⟩ ++ le32 1 ++ le32 n))
    return (read n).toOption.any (·.entries.size == n) && fails (read (n + 1)) (· matches .limitExceeded .eventQueue ..)),
  ("display, moves that wait on macOS",100000,1000000,fun n => do
    let move : ByteArray := le32 10 ++ ⟨Array.replicate 12 0⟩ ++ le32 64 ++ le32 64 ++ ⟨Array.replicate 16 0⟩ ++ le32 2 ++
      ⟨Array.replicate 84 0⟩
    let asked ← IO.mkRef 0
    let next : IO (Option ByteArray) := do asked.modify (· + 1); return some move
    let most := Limits.default.eventQueue - 1
    let (held,left) ← Mac.Loop.readOn .default next (.start move) (if n == 0 then 0 else most)
    return held.count == most + 1 && left.isNone && (← asked.get) == most),
  ("display, lines of a copied text",100000,3000000,fun n =>
    return (Win.Clipboard.bytes (String.ofList (List.replicate n '\n'))).size == 4 * n)]

private def app : List Entry := [
  ("app, shortcuts of a program",100000,1000000,fun n =>
    let keys := List.replicate n (⟨{key := .character 'a'},0,.window,true,false⟩ : Shortcut.Binding Nat)
    let told := Route.tellKeys none (keys ++ keys) (List.replicate n (some fun _ => 1))
    return told.length == 2 * n && told.all (·.message == 0))]

/-- Every case of this file. -/
def cases : List Entry := sound ++ bus ++ display ++ app

end Tests.Core.StressInput

import LeanGtk.Audio.Clip
import LeanGtk.Audio.Voices
import LeanGtk.Audio.Wav
import LeanGtk.Backend.Pulse.Client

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

/-- Every case of this file. -/
def cases : List Entry := sound

end Tests.Core.StressInput

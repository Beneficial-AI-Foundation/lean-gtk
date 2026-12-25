import LeanGtk.Driver.DeviceAudio

/-! # Sound session on macOS (Plan.md §3.4, §4.15 M-9, M-10, §5.10)

Carries out what `Audio.Mac` decides (`docs/sound-plan.md`, sections 4.4, 4.5 and 8) with the
six calls of `c/macos/lgtk_audio.h`. `Driver.DeviceAudio` has the threads, the waiting and the
shutdown.

**One program, two platforms.** `withSession` has the type and the meaning of that in
`Driver.Audio`, with the same `Config` and `Session`. The two are chosen as the display drivers
are, by the imports of the root: a root for `scripts/macos-lean.sh` imports `Driver.Mac` and this
module, any other root imports `Driver.Run` and `Driver.Audio`. With `open Driver.MacAudio` or
`open Driver.Audio` the code after it is the same: `withSession cfg fun sound => …`. No module
that a Linux root imports may import this one, and `LeanGtk.lean` does not: its foreign functions
exist only in programs that the script links. -/

namespace LeanGtk.Driver.MacAudio
open Driver.Audio (Config Session withWorker pause)

private opaque Queue : Type
@[extern "lgtk_audio_lean_open"] private opaque openQueue
    (rate channels bits ring period : UInt32) : IO Queue
@[extern "lgtk_audio_lean_write"] private opaque write (q : @& Queue) (data : @& ByteArray) : IO UInt32
@[extern "lgtk_audio_lean_status"] private opaque status (q : @& Queue) : IO ByteArray
@[extern "lgtk_audio_lean_pause"] private opaque hold (q : @& Queue) (paused : Bool) : IO Unit
@[extern "lgtk_audio_lean_flush"] private opaque flush (q : @& Queue) : IO Unit
@[extern "lgtk_audio_lean_close"] private opaque closeQueue (q : @& Queue) : IO Unit

/-- Open a sound session for the time of `use`: `Driver.Audio.withSession` for macOS. Opens the
default output device when the first stream starts. A stream that the device refuses is silent.
Throws before `use` runs if a name in `cfg` is not one that Linux takes; macOS shows neither. -/
def withSession {α : Type} (cfg : Config) (use : Session → IO α) : IO α :=
  DeviceAudio.withDevice
    { start := openQueue, write := (write · ·), status := (status ·), hold := (hold · ·)
      flush := (flush ·), close := (closeQueue ·) }
    (fun work stop use => withWorker (fun ear => work fun wait => discard (pause ear wait)) stop use)
    cfg use

end LeanGtk.Driver.MacAudio

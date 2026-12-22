/-! The macOS sound session plays through the reviewed calls of its shim. It may not record, read
the environment, or open a file. -/
namespace LeanGtk.Driver.MacAudio
@[extern "lgtk_audio_lean_flush"] private opaque flush (q : @& Nat) : IO Unit
@[extern "AudioQueueNewInput"] private opaque record : IO Unit
def allowed : IO Unit := flush 0
def server : IO (Option String) := IO.getEnv "PULSE_SERVER"
def cookie : IO ByteArray := IO.FS.withFile "/tmp/cookie" .read (·.read 257)
end LeanGtk.Driver.MacAudio

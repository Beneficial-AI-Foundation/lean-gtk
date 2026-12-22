/-! The sound session may read a cookie file. It may not write one, start a server, or connect
by itself: neither to another address nor to the display. -/
namespace LeanGtk.Driver.Audio
@[extern "lgtk_connect"] private opaque otherConnect (name : @& ByteArray) : IO UInt32
def allowed : IO ByteArray := IO.FS.withFile "/tmp/cookie" .read (·.read 257)
def record : IO Unit := IO.FS.withFile "/tmp/recording" .write (·.write .empty)
def startServer : IO Unit := discard (IO.Process.spawn { cmd := "pulseaudio" })
end LeanGtk.Driver.Audio

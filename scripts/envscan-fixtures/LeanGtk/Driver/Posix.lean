/-! The native bus endpoint and UID do not grant ambient discovery or an alternate connection. The display
has one reviewed foreign name, `openDisplay`: a second name for the same C function is refused. -/
namespace LeanGtk.Driver.Posix
@[extern "lgtk_connect"] private opaque otherConnect : IO UInt32
@[extern "lgtk_connect_display"] private opaque openDisplay (number : UInt32) : IO UInt32
@[extern "lgtk_connect_display"] private opaque otherDisplay (number : UInt32) : IO UInt32
def ambientBus := IO.getEnv "DBUS_SESSION_BUS_ADDRESS"
end LeanGtk.Driver.Posix

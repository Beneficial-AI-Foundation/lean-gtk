/-! The native bus endpoint and UID do not grant ambient discovery or an alternate connection. -/
namespace LeanGtk.Driver.Posix
@[extern "lgtk_connect"] private opaque otherConnect : IO UInt32
def ambientBus := IO.getEnv "DBUS_SESSION_BUS_ADDRESS"
end LeanGtk.Driver.Posix

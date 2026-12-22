/-! Neither the worker nor a forged namespace gets the native grant. -/
namespace LeanGtk.Driver.Mac
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
def clock := IO.monoNanosNow
end LeanGtk.Driver.Mac

namespace LeanGtk.Driver.Wayland
@[extern "lgtk_wl_lean_open"] private opaque connect : IO Unit
end LeanGtk.Driver.Wayland

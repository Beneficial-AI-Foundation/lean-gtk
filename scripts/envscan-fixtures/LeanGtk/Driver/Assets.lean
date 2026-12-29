/-! Even the reviewed names of the UID and of the display are forbidden in another module. -/
namespace LeanGtk.Driver.Posix
@[extern "lgtk_euid"] private opaque effectiveUid : IO UInt32
@[extern "lgtk_connect_display"] private opaque openDisplay (number : UInt32) : IO UInt32
end LeanGtk.Driver.Posix

def LeanGtk.Driver.randomLeak : IO ByteArray := IO.getRandomBytes 16

/-! Even the reviewed UID name is forbidden in another module. -/
namespace LeanGtk.Driver.Posix
@[extern "lgtk_euid"] private opaque effectiveUid : IO UInt32
end LeanGtk.Driver.Posix

def LeanGtk.Driver.randomLeak : IO ByteArray := IO.getRandomBytes 16

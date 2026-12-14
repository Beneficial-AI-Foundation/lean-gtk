/-! The startup font grant does not permit arbitrary file reads or foreign names. -/
namespace LeanGtk.Driver
@[extern "lgtk_read_fonts"] private opaque anotherReader : IO Unit
def leakFonts : IO ByteArray := IO.FS.readBinFile "/tmp/ungranted"
end LeanGtk.Driver

import LeanGtk.Text.FontAsset
/-! # Embedded font bytes (Plan.md §3.4, §10) -/
namespace LeanGtk.Driver.FontAsset
@[extern "lgtk_font_bytes"]
private opaque linkedBytes (index : UInt8) : ByteArray
/-- Copy the embedded face to a Lean-owned byte array. Call once when loading a face. -/
def bytes (font : FontAsset) : ByteArray := linkedBytes font.ctorIdx.toUInt8
end LeanGtk.Driver.FontAsset

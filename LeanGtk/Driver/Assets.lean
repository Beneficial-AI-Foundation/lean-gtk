/-!
# Linked font assets (Plan.md §3.4, §10, task 3.6c)

Static font bytes are linked into native executables. No file access is needed at
runtime. Pass these bytes through the same total parser as any external font.
-/

namespace LeanGtk.Driver

/-- Font identifiers in the same order as the generated C array. -/
inductive FontAsset where
  | interRegular
  | interMedium
  | interSemiBold
  | interBold
  | interItalic
  | jetBrainsMono
  deriving Repr, DecidableEq

namespace FontAsset

/-- All bundled faces, in link order. -/
def all : List FontAsset :=
  [.interRegular, .interMedium, .interSemiBold, .interBold, .interItalic, .jetBrainsMono]

/-- The original filename relative to assets/fonts. -/
def fileName : FontAsset → String
  | .interRegular => "Inter-Regular.ttf"
  | .interMedium => "Inter-Medium.ttf"
  | .interSemiBold => "Inter-SemiBold.ttf"
  | .interBold => "Inter-Bold.ttf"
  | .interItalic => "Inter-Italic.ttf"
  | .jetBrainsMono => "JetBrainsMono-Regular.ttf"

@[extern "lgtk_font_bytes"]
private opaque linkedBytes (index : UInt8) : ByteArray

/-- Copy the embedded face to a Lean-owned byte array. Call once when loading a face. -/
def bytes (font : FontAsset) : ByteArray := linkedBytes font.ctorIdx.toUInt8

end FontAsset
end LeanGtk.Driver

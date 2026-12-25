import LeanGtk.Driver.Assets
import LeanGtk.Driver.Display
import LeanGtk.Tree.FontDiscovery
import LeanGtk.Tree.BundledFonts
/-! # Startup-only directory grant (Plan.md §3.4, §4.11 C-0) -/
namespace LeanGtk.Driver
@[extern "lgtk_read_fonts"] private opaque readFontDirectory (path suffix : @& String)
    (count bytes : UInt32) : IO (Array (ByteArray × ByteArray))
/-- Index the directory and retain per-file parser diagnostics. -/
def fontCatalog (d : FontDirectory) : IO (FontDiscovery.Catalog .default) := do
  let path ← checked (d.native System.Platform.isWindows)
  let raw ← readFontDirectory path FontDirectory.suffix d.entryLimit.toUInt32 d.byteLimit.toUInt32
  checked (d.catalog raw)
/-- Load the linked fonts and optionally extend them from one bounded directory. -/
def startupFonts (grant : Option FontDirectory) : IO (LayoutFonts .default) := do
  let base ← checked (bundledFonts FontAsset.bytes)
  let some d := grant | return base
  checked (d.install (← fontCatalog d) base)
end LeanGtk.Driver

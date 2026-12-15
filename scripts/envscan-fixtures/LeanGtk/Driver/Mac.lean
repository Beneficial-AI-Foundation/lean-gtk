/-! A second entry point and ambient configuration are outside the AppKit grant. -/
namespace LeanGtk.Driver.Mac
@[extern "lgtk_mac_lean_present"] private opaque otherPresent : IO Unit
def home := IO.getEnv "HOME"
end LeanGtk.Driver.Mac

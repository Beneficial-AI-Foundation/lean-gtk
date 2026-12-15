/-! A second endpoint and ambient socket lookup are outside the grant. -/
namespace LeanGtk.Driver.Wayland
@[extern "lgtk_wl_lean_open"] private opaque otherConnect : IO Unit
def ambient := IO.getEnv "WAYLAND_DISPLAY"
end LeanGtk.Driver.Wayland

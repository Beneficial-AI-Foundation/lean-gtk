/-! A program that chooses between the sealed and the ordinary way to the display. -/
namespace LeanGtk.Driver.Posix
@[extern "lgtk_seal_display"] private opaque sealDisplay (number : UInt32) : IO UInt32
@[extern "lgtk_connect_display"] private opaque openDisplay (number : UInt32) : IO UInt32
def display (safe : Bool) : IO UInt32 := if safe then sealDisplay 7 else openDisplay 7
end LeanGtk.Driver.Posix
def main (args : List String) : IO Unit := discard (LeanGtk.Driver.Posix.display args.isEmpty)

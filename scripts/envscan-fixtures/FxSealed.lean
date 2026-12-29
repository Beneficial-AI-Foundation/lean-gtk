/-! A program with the sealed way to the display and no other one. The name is that of the reviewed function. -/
@[extern "lgtk_seal_display"] private opaque LeanGtk.Driver.Posix.sealDisplay (number : UInt32) : IO UInt32
def main : IO Unit := discard (LeanGtk.Driver.Posix.sealDisplay 7)

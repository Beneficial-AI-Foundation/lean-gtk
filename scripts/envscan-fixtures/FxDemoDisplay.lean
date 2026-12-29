/-! A shipped program with its own way to the display, beside the reviewed driver. -/
@[extern "lgtk_connect_display"] opaque connectDisplay (number : UInt32) : IO UInt32
def main : IO Unit := do discard (connectDisplay 7)

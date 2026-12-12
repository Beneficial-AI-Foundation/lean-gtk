import LeanGtk
/-! Tests may use IO, `get!` and native_decide (only sorry/skipKernelTC are banned). -/
def run (o : Option Nat) : IO Nat := pure o.get!

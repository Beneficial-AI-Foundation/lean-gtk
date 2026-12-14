/-! A shipped entry point must not acquire a capability directly (Plan.md §4.11 C-0). -/
def main : IO UInt32 := do
  return if (← IO.getEnv "FX_SECRET").isSome then 1 else 0

/-! Capscan fixture: IO outside the driver (a print in a core module). -/
def EnvFx.leak : IO Unit := IO.println "leak"

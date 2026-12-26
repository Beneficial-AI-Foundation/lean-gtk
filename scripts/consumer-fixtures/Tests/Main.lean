import Tests.A

/-! # The consumer's test program (task 23.1)

It needs no display. The fonts come from a C object of lean-gtk, so this also shows that a consumer
links them. -/

open LeanGtk

def main : IO UInt32 := do
  let fonts ← Driver.startupFonts none
  match UITest.run {fonts, width := 300, height := 80} Tests.A.script with
  | .ok (png, _) =>
    IO.FS.writeBinFile "consumer.png" png
    IO.println s!"Tests.Fuzz.Common: {Tests.Fuzz.Common.owner}"
    return 0
  | .error e =>
    IO.eprintln s!"failed: {e}"
    return 1

import LeanGtk.Driver.App
import Tests.Apps.Counter
import Tests.X11.NativeWindows
import Tests.X11.ClipboardClient
import Tests.X11.ExternalDrop
import Tests.Win.DialogClient
import Tests.Win.LookClient

/-! # Native Counter (Plan.md §5.2, §7 phases 7 and 9)
Share the headless script's program, logical extent and clear color.
-/
open LeanGtk Tests.Apps.Counter

/-- A half transparent picture, and one too large for a single X11 request without extensions. -/
def testIcons : Array Image := #[
  .ofFn 2 1 fun x _ => if x == 0 then .ofRgb 22 83 154 else .ofStraight ⟨255,0,0,128⟩,
  .ofFn 300 300 fun x y => .ofRgb x.toUInt8 y.toUInt8 0]

/-- Run the same Counter as the headless golden. The optional idle probe
checks the driver's monotone timestamps for complete, nonempty flushes.
Allow one second for initial map and exposure uploads. The test script
independently observes five more seconds and checks the exit status. -/
def main (args : List String) : IO UInt32 := do
  let cfg : Driver.Config := {size := ⟨Len.ofPx width, Len.ofPx height⟩, background := paper}
  if args == ["--drop-test"] then return ← App.run Tests.X11.ExternalDrop.program cfg
  if args == ["--windows-test"] then
    return ← App.run Tests.X11.NativeWindows.program {cfg with windowClass := "Two windows",icons := testIcons}
  if args == ["--clipboard-owner"] then return ← App.run (Tests.X11.ClipboardClient.program "Owner") cfg
  if args == ["--clipboard-reader"] then return ← App.run (Tests.X11.ClipboardClient.program "Reader") cfg
  if args == ["--look-test"] then
    let fonts ← Driver.startupFonts none
    return (← Driver.Win.run (lim := .default) Tests.Win.LookClient.program
      {backend := {fonts}, size := cfg.size, appearance := true}).code
  if args == ["--dialog-test"] then
    let fonts ← Driver.startupFonts none
    return (← Driver.Win.run (lim := .default) Tests.Win.DialogClient.program
      {backend := {fonts}, size := cfg.size, dialog := some .ended}).code
  if args != ["--idle-test"] then return ← App.run program cfg
  let stats ← Driver.run program {cfg with stopAfter := some 8000000000}
  if stats.code != 0 then return 2
  if stats.frames == 0 || stats.first == 0 || stats.last < stats.first then return 3
  if stats.elapsed > 1000000000 then return 4
  return 0

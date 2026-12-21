import LeanGtk.App.NesShell
import LeanGtk.Driver.Run
import LeanGtk.Driver.Assets

/-! # Lantern Bay mock emulator shell (Plan.md §1.4 R-NES, §5.8)

Run demo-nes for X11, --measure for two seconds of native submissions,
--headless for deterministic ticks or --headless-3x for scaled rendering.
A/D steer, Space toggles the beacon, F2 opens the sample chooser, Enter
selects then confirms, Escape cancels or quits. A drop starts a mock
cartridge without reading the files.
-/
open LeanGtk LeanGtk.NesShell

private abbrev Session := Runtime.State Model Msg .default

private def boot (fonts : LayoutFonts .default) (factor : Nat) : Option Session := do
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight ⟨Len.ofPx (256*factor),Len.ofPx (240*factor)⟩}
    host.interval := tickTime 1
    target := {w := 256*factor,h := 240*factor}}
  let (s,start) := Runtime.startOwned (program {}) cfg (initial {})
  guard (start.published && start.errors.isEmpty)
  let (s,o) := Runtime.step (program {}) s (.clock (tickTime 1))
  guard o.errors.isEmpty
  return s

private def sample (s : Session) (n : Nat) : Option (Session × Nat) := do
  let (s,out) := Runtime.step (program {}) s (.clock ((n+2)*tickTime 1))
  guard (out.published && out.errors.isEmpty && s.model.core.tick == n+1)
  let #[(id,fx)] := out.effects | none
  let (s,reply) := Runtime.step (program {}) s (.acknowledge id)
  guard reply.errors.isEmpty
  return (s,consume fx)

/-- Keep simulation and rendering identical between native and scripted runs. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--headless"] || args == ["--headless-3x"] then
    let factor := if args == ["--headless"] then 1 else 3
    let frames := if factor == 1 then 30 else 3
    let .ok font := Face.parse .default Driver.FontAsset.interRegular.bytes | return 2
    let some s := boot (.single font) factor | return 3
    let mut state := s
    let mut count := 0
    let mut peak := 0
    let start ← Driver.Posix.now
    let mut last := start
    for n in [:frames] do
      let some (next,pcm) := sample state n | return 4
      state := next
      count := count + pcm
      let now ← Driver.Posix.now
      peak := max peak (now-last)
      last := now
    let (_,out) := Runtime.step (program {}) state (.native (.window .closeRequested))
    IO.println s!"Lantern Bay headless scale={factor} frames={frames} pcm={count} mean_ns={(last-start)/frames} max_ns={peak}"
    return out.exit.getD 5
  unless args.isEmpty || args == ["--measure"] do return 2
  let stats ← Driver.run (program {}) {
    size := ⟨256,240⟩,interval := tickTime 1,applicationName := "Lantern Bay"
    stopAfter := if args.isEmpty then none else some 2000000000}
    (fun fx => if consume fx > 0 then pure none else pure (some ()))
  if !args.isEmpty then
    if stats.frames < 2 || stats.elapsed == 0 then return 6
    IO.println s!"Lantern Bay X11 uploads={stats.frames} elapsed_ns={stats.elapsed} mean_ns={stats.elapsed/(stats.frames-1)}"
  return stats.code

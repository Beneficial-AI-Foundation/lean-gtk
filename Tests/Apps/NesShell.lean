import LeanGtk.App.NesShell
import LeanGtk.App.Runtime
import Tests.Kit.Suite

/-! # Headless Lantern Bay emulator shell (Plan.md §1.4 R-NES-1–5/7, §5.8) -/

namespace Tests.Apps.NesShell
open LeanGtk LeanGtk.NesShell

private def timing : Bool := Id.run do
  let mut clock : GameLoop.Clock := {}
  for i in [:1001] do
    let b := advance clock ⟨tickTime i,0⟩
    if b.steps != (if i == 0 then 0 else 1) || b.dropped != 0 then return false
    clock := b.clock
  let early := advance clock ⟨tickTime 1001 - 1,0⟩
  let late := advance early.clock ⟨tickTime 1012,0⟩
  let old := advance late.clock ⟨tickTime 900,0⟩
  return early.steps == 0 && late.steps == 4 && late.dropped == 8 &&
    old.clock == late.clock && old.steps == 0 && tickTime 150247 == 2500000000000

private def key (code : UInt32) (down : Bool) : KeyEvent :=
  {physical := code,logical := .character 'q',down}

private def controls : Bool := Id.run do
  let send := update {}
  let (m,_) := send (.frame ⟨0,0⟩) (initial {})
  let (m,_) := send (.key (key 65 true)) m
  let (m,_) := send (.key (key 65 true)) m
  if !m.core.signal || !(m.lastEdge.any (·.repeat)) then return false
  let (m,_) := send (.key (key 65 false)) m
  if m.keys.pressed 65 || !(m.lastEdge.any fun e => !e.down && !e.repeat) then return false
  let (m,_) := send (.key (key 38 true)) m
  let (m,[.app (.pcm samples)]) := send (.frame ⟨tickTime 10,0⟩) m | return false
  if m.core.x != 92 || m.core.tick != 4 || m.dropped != 6 ||
      samples.size != 4*48000*2500/150247 || Buf.rd samples 0 != 144 ||
      Buf.rd samples 60 != 112 then return false
  let (m,_) := send (.window (.focus false)) m
  let (m,_) := send (.frame ⟨tickTime 11,0⟩) m
  return !m.keys.pressed 38 && m.core.x == 92 && m.core.tick == 5 && m.error.isNone

private def replay (fonts : LayoutFonts .default) : Bool := Id.run do
  let p := program {}
  let cfg : Runtime.Config Msg .default := {
    context := {fonts,constraints := .tight ⟨256,240⟩}
    host.interval := tickTime 1
    target := {w := 256,h := 240}}
  let (s,start) := Runtime.startOwned p cfg (initial {x := 86})
  let some first := s.front | return false
  if !start.published || !start.errors.isEmpty || s.title != "Lantern Bay" ||
      s.model.frame.size != 256*240 || palette.size != 64 ||
      s.model.frame.foldl (fun bad i => bad || i ≥ 64) false then return false
  let .ok image := (PixelBuffer.indexed s.model.frame palette 256 240).decode | return false
  if image.bytes != first.surface.bytes then return false
  let (s,_) := Runtime.step p s (.clock (tickTime 1))
  let (s,k) := Runtime.step p s (.native (.key (key 40 true)))
  if !k.errors.isEmpty || !s.model.keys.pressed 40 then return false
  let (s,out) := Runtime.step p s (.clock (2*tickTime 1))
  let some second := s.front | return false
  let #[(id,fx)] := out.effects | return false
  if !out.published || !out.errors.isEmpty || first.surface.bytes == second.surface.bytes ||
      s.model.core.x != 88 || consume fx != 48000*2500/150247 then return false
  let (s,reply) := Runtime.step p s (.acknowledge id)
  if !reply.errors.isEmpty || !s.host.commands.effects.isEmpty then return false
  let (s,last) := Runtime.step p s (.native (.window .closeRequested))
  return s.closed && last.exit == some 0 && last.errors.isEmpty

/-- Check the rational cadence, key edges, bounded catch-up, retained pixels,
audio command delivery and clean shutdown. -/
def suite : Suite where
  name := "apps.nesShell"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "mock shell font" false
    let a ← expect "R-NES-2 60.0988 Hz boundaries, cap and stale clock" timing
    let b ← expect "R-NES-3 held physical keys, repeat, tap, focus loss and PCM" controls
    let c ← expect "R-NES-1/4/5/7 owned frame, title, effects, acknowledgement and quit"
      (replay (.single face))
    return a+b+c

end Tests.Apps.NesShell

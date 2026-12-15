import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Desktop appearance on installed fronts (Plan.md §4.9 X-5/X-7, §4.10 B-9) -/

namespace Tests.App.Appearance
open LeanGtk

private def lim := Limits.default
private abbrev Cfg := Runtime.Config Nat lim
private abbrev App := Program Nat Nat Nat Unit
private def aux := WindowKey.named "other"
private def dark : Appearance := Appearance.resolve {dark := some true}
private def strong : Appearance := Appearance.resolve {dark := some true} {highContrast := some true}
private def large : Appearance := {strong with textScale := 3/2}
private def reduced : Appearance := {large with reduceMotion := true}

private def precedence : Bool := Id.run do
  let x : X11.XSettings.Preferences := ⟨some true,some true,some true,some 2⟩
  let portal : Portal.Settings.Preferences := ⟨some false,none,some false,some (5/4)⟩
  let a := Appearance.resolve portal x
  let base := (Env.set {} .locale "fr").set .textScale 3
  let installed := a.install (large.install base)
  let .ok locale := installed.read .locale | return false
  let .ok scale := installed.read .textScale | return false
  return a == ⟨false,true,false,5/4⟩ && Appearance.resolve {} x == ⟨true,true,true,2⟩ &&
    Appearance.resolve {} {} large == large && locale == "fr" && scale == 5/4 &&
    installed.bindings.length == 5

-- No application subscription or model update is needed for an appearance change.
private def moving (n : Nat) : View Nat :=
  let left := if n == 0 then 0 else 64
  ((Button "Hi" 1).insets {leading := left,trailing := 64-left}).animation (.linear 100000000) n

private def app : App where
  init := (0,[])
  update i n := (i+n,[])
  scene n := Window "Main" (moving n)

private def many : App := {app with
  scene := fun n =>
    (app.scene n).addWindow aux "Aux" (moving n)}

private def fontSize {σ : Type} (s : Runtime.State σ Nat lim) : Option Len := do
  let root ← s.host.route.root
  let p ← (← root.locate [0]).paragraph
  return p.run.fontSize

private def pixels (light dark strong scaled : Surface) : Bool :=
  light.get 8 12 == Theme.light.color .control &&
  dark.get 8 12 == Theme.dark.color .control &&
  strong.get 8 12 == Theme.highContrastDark.color .control &&
  scaled.get 8 12 == strong.get 8 12 && scaled.bytes != strong.bytes

private def motion (mid final : Surface) : Bool :=
  mid.get 40 16 != .transparent && mid.get 8 16 == .transparent &&
  final.get 40 16 == .transparent && final.get 72 16 != .transparent

private def single (cfg : Cfg) : Bool := Id.run do
  let (a,_) := Runtime.start app cfg
  let (b,_) := Runtime.step app a (.appearance dark)
  let (c,_) := Runtime.step app b (.appearance strong)
  let (d,out) := Runtime.step app c (.appearance large)
  let some first := a.front | return false
  let some second := b.front | return false
  let some third := c.front | return false
  let some fourth := d.front | return false
  let some em := fontSize a | return false
  let (reset,_) := Runtime.step app d (.appearance {})
  let (start,_) := Runtime.step app d (.retry [{message := 1}])
  let (mid,_) := Runtime.step app start (.clock 50000000)
  let (last,stop) := Runtime.step app mid (.appearance reduced)
  let some middle := mid.front | return false
  let some final := last.front | return false
  return pixels first.surface second.surface third.surface fourth.surface &&
    out.published && !out.present.isEmpty && out.processed.isEmpty &&
    fontSize d == some (Len.ofRat (em.toRat * 3/2)) && d.cfg.context.scale == .one &&
    reset.front.map (·.surface.bytes) == some first.surface.bytes &&
    !mid.animation.tracks.isEmpty && last.animation.tracks.isEmpty && !stop.frame &&
    motion middle.surface final.surface

open Headless.Multi in
private def multiple (cfg : Cfg) : Bool := Id.run do
  let .ok a := start many cfg | return false
  let .ok b := send many a (.appearance dark) | return false
  let .ok c := send many b (.appearance strong) | return false
  let .ok d := send many c (.appearance large) | return false
  let .ok moving := send many d (.service ⟨.main,1⟩ 1) | return false
  let .ok mid := send many moving (.clock 50000000) | return false
  let .ok last := send many mid (.appearance reduced) | return false
  for key in [.main,aux] do
    let .ok first := a.surface key | return false
    let .ok second := b.surface key | return false
    let .ok third := c.surface key | return false
    let .ok fourth := d.surface key | return false
    let .ok middle := mid.surface key | return false
    let .ok final := last.surface key | return false
    let some w := mid.machine.state.lookup key | return false
    let some v := last.machine.state.lookup key | return false
    if !pixels first second third fourth || !motion middle final ||
        w.animation.tracks.isEmpty || !v.animation.tracks.isEmpty then return false
  let .ok closed := send many last (.native ⟨aux,1⟩ (.window .closeRequested)) | return false
  let .ok reopened := send many closed (.reopen aux) | return false
  let some fresh := reopened.machine.state.lookup aux | return false
  let .ok original := last.surface aux | return false
  let .ok restored := reopened.surface aux | return false
  return fresh.animation.forceReduce && restored.bytes == original.bytes

/-- Verify real damage, text measurement, motion and reopening without native IO. -/
def suite : Suite where
  name := "app.appearance"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "appearance font" false
    let cfg : Cfg := {context := {fonts := .single face,constraints := .tight ⟨144,48⟩}
                      target := {w := 144,h := 48}}
    let x ← expect "independent preference fallback and bounded environment" precedence
    let y ← expect "installed window, text reflow and active motion" (single cfg)
    let z ← expect "multiple windows, live motion and reopening" (multiple cfg)
    return x+y+z

end Tests.App.Appearance

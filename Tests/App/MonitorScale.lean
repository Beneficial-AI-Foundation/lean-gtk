import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Monitor changes in retained windows (Plan.md §4.9 X-3, §4.10 B-9) -/

namespace Tests.App.MonitorScale
open LeanGtk

private def lim := Limits.default
private abbrev Cfg := Runtime.Config Nat lim
private def two : Scale := ⟨2,by decide⟩
private def app : Program Nat Nat Nat Nat where
  init := (0,[])
  update i n := (n+i,[])
  scene n := Window "Scale" (Button (toString n) 1)

private def reflow (cfg : Cfg) : Bool := Id.run do
  let (s,_) := Runtime.start app cfg
  let some first := s.front | return false
  let (t,out) := Runtime.step app s (.scale two)
  let some root := t.host.route.root | return false
  let some scaled := t.front | return false
  let #[op] := out.present | return false
  let (fresh,_) := Runtime.start app {cfg with
    context.scale := two,context.constraints := .tight ⟨40,20⟩}
  let (_,idle) := Runtime.step app t (.scale two)
  let (back,_) := Runtime.step app t (.scale .one)
  let (small,_) := Runtime.step app t (.native (.window (.resized ⟨30,15⟩)))
  return root.box.size == ⟨40,20⟩ && scaled.surface.w == 80 && scaled.surface.h == 40 &&
    out.published && out.events.isEmpty && op.bytes.size == 80*40*4 &&
    first.surface.bytes != scaled.surface.bytes && !idle.published &&
    fresh.front.map (·.surface.bytes) == some scaled.surface.bytes &&
    back.front.map (·.surface.bytes) == some first.surface.bytes &&
    small.cfg.target.w == 60 && small.cfg.target.h == 30

private def capture (cfg : Cfg) : Bool := Id.run do
  let (s,_) := Runtime.start app cfg
  let (held,_) := Runtime.step app s (.native (.pointer {action := .down 1,position := ⟨6,6⟩}))
  -- A rejected device surface must leave the old capture intact.
  let oversized := {held with cfg.target.w := lim.side+1}
  let (old,failed) := Runtime.step app oversized (.scale two)
  let (moved,out) := Runtime.step app held (.scale two)
  let (released,_) := Runtime.step app moved (.native (.pointer {action := .up 1,position := ⟨3,3⟩}))
  return !failed.published && !failed.errors.isEmpty && old.host.route.grab.isSome &&
    old.cfg.context.scale == .one && old.front.map (·.surface.bytes) == held.front.map (·.surface.bytes) &&
    out.published && moved.host.route.grab.isNone && moved.host.route.pointer == some ⟨3,3⟩ &&
    moved.host.route.focus == held.host.route.focus &&
    moved.host.route.activation.issued == held.host.route.activation.issued && released.model == 0

private def independent (cfg : Cfg) : Bool := Id.run do
  let key := WindowKey.named "second"
  let p := {app with scene := fun n => (app.scene n).addWindow key "Second" (Button "2" 2)}
  let .ok boot := Headless.Multi.start p cfg | return false
  let some o := boot.machine.state.roster.owner? key | return false
  let some factor := Scale.ofRat? (3/2) | return false
  let .ok r := Headless.Multi.send p boot (.scale o factor) | return false
  let some a := r.machine.state.lookup .main | return false
  let some b := r.machine.state.lookup key | return false
  let some root := b.host.route.root | return false
  let .ok before := boot.surface key | return false
  let .ok after := r.surface key | return false
  return (r.steps.toList.flatMap fun x => x.output.frames.toList.map (·.owner)) == [o] &&
    a.cfg.context.scale == .one && b.cfg.context.scale == factor &&
    root.box.size == ⟨Len.ofRat (160/3),Len.ofRat (80/3)⟩ &&
    after.w == 80 && after.h == 40 && before.bytes != after.bytes &&
    (Headless.Multi.send p r (.scale {o with birth := o.birth+1} two) matches .error _)

/-- Exercise pixel equality, press cancellation, rollback and owner isolation. -/
def suite : Suite where
  name := "app.monitorScale"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "monitor font" false
    let cfg : Cfg := {context := {fonts := .single face, constraints := .tight ⟨80,40⟩}
                      target := {w := 80,h := 40}}
    let a ← expect "monitor relayout matches fresh render and resize" (reflow cfg)
    let b ← expect "press cancelled only after successful scale" (capture cfg)
    let c ← expect "fractional scale addresses one owner" (independent cfg)
    return a+b+c

end Tests.App.MonitorScale

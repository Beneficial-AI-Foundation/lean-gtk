import LeanGtk.App.Animation
import LeanGtk.App.Frame
import Tests.Kit.Suite

/-! # Per-window presentation timing and painted samples (Plan.md §4.8, §4.9) -/

namespace Tests.App.Animation

open LeanGtk LeanGtk.WindowAnimation

private abbrev Cfg := Snapshot.Context Limits.default

private def box : Program Nat Nat Nat Unit where
  init := (0,[])
  update n _ := (n,[.app n])
  scene n := Window "Motion" (.emit {
    kind := .spacer
    props := {
      minimum := ⟨12,12⟩
      background := some (if n == 0 then .ofRgb 255 0 0 else .ofRgb 0 0 255)}})

private def idle : Scheduler.Plan := ⟨false,none⟩

private def pixels (f : Snapshot.Frame Nat Nat Nat .default) : Surface :=
  Presentation.fresh { w := 32,h := 16 } f.displayList

private def animation (cfg : Cfg) : Bool := Id.run do
  let .ok base := Snapshot.run cfg box none 0 [] | return false
  let firstSession := (Lifecycle.step Lifecycle.empty (some base.tree)).1
  let (empty,_) := State.advance {} 1000 10 50
  let .ok first := empty.publish cfg firstSession base | return false
  let next := {cfg with origin := ⟨10,0⟩}
  let .ok target := Snapshot.run next box (some base.tree) 0 [1] | return false
  let session := (Lifecycle.step firstSession (some target.tree)).1
  let pending := ((first.state.accept [(1,some .spring)]).accept
    [(2,some (.linear 100))]).accept [(3,none)]
  let .ok start := pending.publish next session target | return false
  let (early,false) := start.state.advance 1009 10 50 | return false
  let (middle,true) := early.advance 2000 10 50 | return false
  let .ok half := middle.publish next session target | return false
  let some stored := half.state.targets | return false
  let some row := stored.lookup target.tree.id | return false
  let (finish,true) := half.state.advance 2050 10 50 | return false
  let .ok last := finish.publish next session target | return false
  let [.app 1] := half.frame.commands | return false
  return first.state.plan 10 idle == idle && start.state.pending.isNone &&
    start.state.plan 10 idle == ⟨true,some 1010⟩ &&
    (pixels start.frame).bytes == (pixels base).bytes &&
    half.frame.model == 1 && half.frame.layout.root.origin.x == 5 &&
    half.frame.painted.root.frame.x0 == 5 && row.values.frame.x0 == 10 &&
    (pixels half.frame).get 6 4 == .ofRgb 128 0 128 &&
    (pixels half.frame).get 4 4 == .transparent &&
    half.state.plan 10 idle == ⟨true,some 2010⟩ &&
    last.state.tracks.isEmpty && last.state.clock.lastFrame.isNone &&
    last.state.plan 10 idle == idle && (pixels last.frame).bytes == (pixels target).bytes

private def retirement (cfg : Cfg) : Bool := Id.run do
  let .ok base := Snapshot.run cfg box none 0 [] | return false
  let old := (Lifecycle.step Lifecycle.empty (some base.tree)).1
  let .ok first := State.publish {} cfg old base | return false
  let .ok target := Snapshot.run cfg box (some base.tree) 0 [1] | return false
  let session := (Lifecycle.step old (some target.tree)).1
  let animated := {first.state with pending := some .spring}
  let .ok live := animated.publish cfg session target | return false
  let replaced := (Lifecycle.step (Lifecycle.step session none).1 (some target.tree)).1
  let .ok gone := live.state.publish cfg replaced target | return false
  let reduced := {live.state with forceReduce := true}
  let .ok snap := reduced.publish cfg session target | return false
  let settings := {cfg with env := cfg.env.set .reduceMotion true}
  let .ok localTarget := Snapshot.run settings box (some base.tree) 0 [1] | return false
  let .ok settled := live.state.publish settings session localTarget | return false
  return (live.state.samples session target.tree.id).isSome &&
    (live.state.samples replaced target.tree.id).isNone && gone.state.tracks.isEmpty &&
    snap.state.tracks.isEmpty && settled.state.tracks.isEmpty &&
    (pixels snap.frame).bytes == (pixels target).bytes && snap.state.plan 10 idle == idle

private def diagnostics (cfg : Cfg) : Bool := Id.run do
  let .ok base := Snapshot.run cfg box none 0 [] | return false
  let session := (Lifecycle.step Lifecycle.empty (some base.tree)).1
  let .ok first := State.publish {} cfg session base | return false
  let .ok target := Snapshot.run cfg box (some base.tree) 0 [1] | return false
  let next := {first.state with pending := some (.linear 70000000000)}
  let .ok capped := next.publish cfg session target | return false
  let .ok again := capped.state.publish cfg session target | return false
  let [(_,prev)] := capped.state.tracks | return false
  let [(_,curr)] := again.state.tracks | return false
  return capped.errors == [.limitExceeded .animDuration 70000000000 60000000000] &&
    again.errors.isEmpty && curr.background == prev.background

/-- Exercise target retention, real paint, budget splits, rebirth and cancellation. -/
def suite : Suite where
  name := "app.animation"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "animation font" false
    let cfg : Cfg := { fonts := .single face, constraints := .tight ⟨12,12⟩
                       clip := some ⟨0,0,32,16⟩ }
    let a ← expect "paced paint and unsampled targets across retries" (animation cfg)
    let b ← expect "replacement, global and local motion preferences" (retirement cfg)
    let c ← expect "one diagnostic per clamped request" (diagnostics cfg)
    return a+b+c

end Tests.App.Animation

import LeanGtk.Anim.Timeline
import Tests.Kit.Suite

/-! # Finite animation integration (Plan.md §4.8 A-2, A-3, §5.2, §5.6) -/

namespace Tests.Anim.Timeline

open LeanGtk LeanGtk.Anim

private def descriptor : Bool :=
  let bare : Animation := .spring
  let configured : Animation := .spring (response := 0.35) (damping := 0.8)
  bare == configured && bare != .spring (damping := 0.6) &&
    [Animation.linear, .easeIn, .easeOut, .easeInOut].all
      (fun a => a.duration .default == 300000000)

private def curves : Bool :=
  let t := Timeline.start .default (.linear (duration := 100)) 50 (10 : Len) 20
  let next := t.retarget .default (.easeOut 40) 100 5
  t.sample 40 == 10 && t.sample 50 == 10 && t.sample 100 == 15 &&
    t.active 149 && !t.active 150 && t.sample 150 == 20 && t.sample 500 == 20 &&
    next.sample 100 == 15 && next.sample 140 == 5

private def cap : Bool :=
  let t := Timeline.start { Limits.default with animDuration := 3 } (.easeIn 7) 10 (4 : Len) 8
  let instant := t.retarget .default .immediate 11 55
  t.diagnostic == some (.limitExceeded .animDuration 7 3) && t.deadline == 13 &&
    instant.sample 10 == t.sample 11 && instant.sample 11 == 55 && !instant.active 11

private def turn : Bool :=
  let t := Timeline.start .default .spring 0 (⟨0,0⟩ : Point) ⟨100,0⟩
  let now := 40000000
  let p := t.sample now
  let goal : Point := ⟨p.x,100⟩
  let next := t.retarget .default .spring now goal
  let after := next.sample (now + Spring.stepNs)
  t.frame now == next.frame now && p.x > 0 && p.y == 0 &&
    after.x > p.x && after.y > 0 && next.sample next.deadline == goal

private def colors : Bool :=
  let a := Rgba.ofRgb 255 0 0
  let b := Rgba.transparent
  let t := Timeline.start .default (.spring (damping := 0)) 0 a b
  let c := t.sample 175000000
  c == b && t.sample t.deadline == b

/-- Both descriptor forms, schedule boundaries and a perpendicular retarget. -/
def suite : Suite where
  name := "anim.timeline"
  run := do
    let a ← expect "bare and configured descriptors" descriptor
    let b ← expect "curve endpoints and retarget" curves
    let c ← expect "duration cap and immediate snap" cap
    let d ← expect "turn preserves horizontal velocity" turn
    let e ← expect "underdamped color remains representable" colors
    return a+b+c+d+e

end Tests.Anim.Timeline

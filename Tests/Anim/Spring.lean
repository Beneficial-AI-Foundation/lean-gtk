import LeanGtk.Anim.Spring
import Tests.Kit.Suite

/-! # Integer spring samples and exact state transfer (Plan.md §4.8 A-2, A-3) -/

namespace Tests.Anim.Spring

open LeanGtk LeanGtk.Anim

-- One radian per step makes the implicit update hand-computable.
private def config : Spring.Config := { response := 710 / 113 * 0.004, damping := 1 }

private def integerSteps : Bool :=
  let s := Spring.start .default config 123 (.ofUnits 0) 16
  let h := Spring.stepNs
  s.sample 0 == .ofUnits 0 && s.sample 123 == .ofUnits 0 &&
    s.sample (123+h-1) == .ofUnits 0 && s.sample (123+h) == .ofUnits 4 4 &&
    s.sample (123+2*h) == .ofUnits 8 4 &&
    s.sample (123+3*h) == s.weights.step 16 (s.sample (123+2*h)) &&
    s.sample s.deadline == .ofUnits 16 && s.sample (s.deadline+100) == .ofUnits 16

private def retarget : Bool :=
  let s := Spring.progress .default { response := 0.35, damping := 0.8 } 0
  let t := 50000001
  let atT := s.sample t
  let next := s.retarget .default config t (-700)
  s.deadline == 875000000 && s.diagnostic == none &&
    atT.position > 0 && atT.velocity > 0 && atT.velocityTicks % 65536 != 0 &&
    next.sample t == atT && next.sample next.deadline == .ofUnits (-700) &&
    (s.retarget .default config s.deadline 0).sample s.deadline == .ofUnits 65536

private def overshoot : Bool :=
  let s := Spring.start .default { config with damping := 0 } 0 (.ofUnits 0) 16
  s.duration == Limits.default.springSettle && s.diagnostic == none &&
    s.sample (3 * Spring.stepNs) == .ofUnits 20 4 && s.sample s.deadline == .ofUnits 16

private def capped : Bool :=
  let lim := { Limits.default with springSettle := 4000001 }
  let s := Spring.start lim {} 0 (.ofUnits 10) 900
  let short := s.retarget { lim with animDuration := 0 } {} 4 (-50)
  s.diagnostic == some (.limitExceeded .springSettle 875000000 4000001) &&
    s.deadline == 4000001 && s.sample 4000001 == .ofUnits 900 &&
    short.diagnostic == some (.limitExceeded .animDuration 875000000 0) &&
    short.sample 3 == s.sample 4 && short.sample 4 == .ofUnits (-50)

private def instant : Bool :=
  let s := Spring.start .default { response := 0 } 9 (.ofUnits 5 3) 12
  let bad := s.retarget .default { damping := -1 } 10 (-100)
  s.duration == 0 && s.diagnostic == none &&
    s.sample 8 == .ofUnits 5 3 && s.sample 9 == .ofUnits 12 &&
    bad.diagnostic.isSome && bad.sample 10 == .ofUnits (-100)

/-- Exercise the live update equations and deadline branches. -/
def suite : Suite where
  name := "anim.spring"
  run := do
    let a ← expect "implicit update and skipped frame" integerSteps
    let b ← expect "retarget moving and settled states" retarget
    let c ← expect "undamped overshoot and snap" overshoot
    let d ← expect "both deadline caps and diagnostics" capped
    let e ← expect "instant and invalid configurations" instant
    return a+b+c+d+e

end Tests.Anim.Spring

import LeanGtk.Anim.ReduceMotion
import Tests.Kit.Suite

/-! # Motion preference changes (Plan.md §4.9 X-7) -/

namespace Tests.Anim.ReduceMotion

open LeanGtk LeanGtk.Anim LeanGtk.Anim.ReduceMotion

private def descriptors : Bool :=
  let cases : List Animation :=
    [.immediate, .linear, .easeIn, .easeOut, .easeInOut,
      .curve (.cubic .one .zero .zero .one) 80000000000,
      .spring, .spring (response := 2.1) (damping := 0), .spring (response := -1)]
  cases.all fun a =>
    let t := start true .default a 40 (1 : Len) 9
    resolve false a == a && t.duration == 0 && t.deadline == 40 &&
      t.sample 39 == 1 && t.sample 40 == 9 && t.sample 41 == 9 && !t.active 40

private def moving : Bool :=
  let s := start false .default .spring 10 (⟨0,0⟩ : Point) ⟨50,80⟩
  let now := 60000000
  let target : Point := ⟨90,5⟩
  let next := retarget true s .default .spring now target
  let normal := retarget false s .default .spring now target
  let stop := settle true s
  let resumed := settle false stop
  s.active now && (s.frame now).axes.any (fun v => v.velocityTicks != 0) &&
    next.frame now == Frame.rest target && !next.active now &&
    normal.active now && normal.frame now == s.frame now &&
    stop.frame now == Frame.rest s.target && !stop.active now && resumed == stop &&
    settle false s == s

private def delayed : Bool :=
  let lim := { Limits.default with animDuration := 30 }
  let t := start false lim (.linear 90) 500 (0 : UInt8) 255
  let stop := settle true t
  stop.sample 0 == 255 && stop.sample 500 == 255 && stop.sample 1000 == 255 &&
    !stop.active 0 && stop.diagnostic == some (.limitExceeded .animDuration 90 30)

/-- Preference at scheduling, on a live spring and before a future start. -/
def suite : Suite where
  name := "anim.reduceMotion"
  run := do
    let a ← expect "every animation descriptor snaps" descriptors
    let b ← expect "retarget, clear velocity and preserve normal motion" moving
    let c ← expect "delayed start cancelled with diagnostic intact" delayed
    return a+b+c

end Tests.Anim.ReduceMotion

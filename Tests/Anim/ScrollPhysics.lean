import LeanGtk.Anim.ScrollPhysics
import LeanGtk.Tree.Scroll
import LeanGtk.App.Scheduler
import Tests.Kit.Suite

/-! # Momentum and presented scroll axes (Plan.md §4.5 L-10, §4.8 A-2, A-5) -/

namespace Tests.Anim.ScrollPhysics
open LeanGtk LeanGtk.Anim.ScrollPhysics

private def base := State.start 900 100 100

private def inertia : Bool :=
  let s := base.wheel .default false 0 60
  let reverse := s.wheel .default false 100000000 (-30)
  let carry := s.wheel .default false 100000000 30
  s.sample 0 == 160 && s.sample 100000000 == 196 && s.sample 200000000 == 208 &&
    s.deadline == some 200000000 && s.sample 500000000 == 208 &&
    reverse.sample 100000000 == 166 && reverse.deadline == some 200000000 &&
    reverse.sample 200000000 == 154 && carry.deadline == some 300000000 &&
    carry.sample 300000000 == 274 &&
    (s.stop 100000000).sample 500000000 == 196

private def edges : Bool :=
  let s := (State.start 150 100 40).fling .default false 0 480
  let back := (State.start 150 100 5).fling .default false 0 (-480)
  let grown := s.resize 100000000 500 100
  s.sample 100000000 == 50 && s.overscroll 100000000 == 26 &&
    back.sample 100000000 == 0 && back.overscroll 100000000 == -31 &&
    (s.wake 100000000).isNone && grown.sample 300000000 == 50 &&
    (s.resize 100000000 30 100).sample 100000000 == 0

private def resize : Bool :=
  let t := base.scrollTo .default false 10 (.linear 100) 500
  let extended := t.resize 60 1000 50
  let clipped := t.resize 60 500 300
  let reversed := t.scrollTo .default false 60 (.linear 100) 0
  t.sample 60 == 300 && extended.sample 60 == 300 && extended.sample 110 == 500 &&
    clipped.sample 60 == 200 && clipped.sample 110 == 200 && !(clipped.active 60) &&
    reversed.sample 60 == 300 && reversed.sample 110 == 150 && reversed.sample 160 == 0

private def limits : Bool :=
  let lim := {Limits.default with animDuration := 100000000,springSettle := 40000000}
  let fling := base.fling lim false 10 480
  let spring := base.scrollTo lim false 10 .spring 999
  let snap := base.scrollTo lim false 10 .immediate 600
  let reduced := base.scrollTo lim true 10 .spring 600
  let wheel := base.wheel lim true 10 20
  let zero := base.fling {lim with animDuration := 0} false 10 480
  fling.deadline == some 100000010 && fling.diagnostic.isSome && fling.sample 100000010 == 124 &&
    spring.deadline == some 40000010 && spring.diagnostic.isSome && spring.sample 40000010 == 800 &&
    (spring.settle 11).sample 11 == 800 && (fling.settle 10).sample 500000000 == 100 &&
    snap.sample 10 == 600 && !(snap.active 10) && reduced.sample 10 == 600 &&
    !(reduced.active 10) && wheel.sample 10 == 120 && !(wheel.active 10) &&
    zero.sample 10 == 100 && !(zero.active 10)

private def thumb : Bool := Id.run do
  let spring := base.scrollTo .default false 0 (.spring (response := 0.1) (damping := 0.2)) 800
  let mut over := false
  for i in [:80] do
    let time := i * 4000000
    let pos := spring.sample time
    let axis := Scroll.Axis.mk 900 100
    let bar := Scroll.bar (axis.atOffset pos)
    if pos < 0 || pos > 800 || bar.position pos < 0 ||
        bar.position pos + bar.thumb > bar.length then return false
    if spring.overscroll time > 0 then over := true
  return over

private def demand : Bool :=
  let s := base.scrollTo .default false 5 (.linear 100) 200
  let c : Scheduler.Clock := {now := 700,animation := 5}
  let arm := c.armTracks [s.wake c.animation]
  let idle : Scheduler.Plan := ⟨false,none⟩
  let done := {arm with animation := 105}
  Scheduler.planTracks arm 10 [s.wake arm.animation] idle == ⟨true,some 710⟩ &&
    Scheduler.planTracks done 10 [s.wake done.animation] idle == idle &&
    s.sample done.animation == 200

/-- Motion, overscroll, resize, accessibility, timer caps and demand. -/
def suite : Suite where
  name := "anim.scrollPhysics"
  run := do
    let a ← expect "momentum, carry, reversal and cancellation" inertia
    let b ← expect "edge saturation and rejected travel" edges
    let c ← expect "resize and retarget while moving" resize
    let d ← expect "caps, reduced motion and zero duration" limits
    let e ← expect "spring overshoot and thumb geometry" thumb
    let f ← expect "animation clock and scheduler demand" demand
    return a+b+c+d+e+f

end Tests.Anim.ScrollPhysics

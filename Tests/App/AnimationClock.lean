import LeanGtk.App.Scheduler
import Tests.Kit.Suite

/-! # Animation time versus wall time (Plan.md §4.8 A-4 and A-5) -/

namespace Tests.App.AnimationClock
open LeanGtk LeanGtk.Scheduler

private def readings : Bool := Id.run do
  let (idle,none) := Clock.advance {} 1000 16 50 | return false
  let c := idle.arm true
  let (early,none) := c.advance 1015 16 50 | return false
  let (first,some f) := (early.arm true).advance 1016 16 50 | return false
  let (late,some g) := first.advance 20000 16 50 | return false
  let (same,none) := late.advance 100 16 50 | return false
  let (back,none) := (same.arm false).advance 30000 16 50 | return false
  let (next,some h) := (back.arm true).advance 30016 16 50 | return false
  return f == ⟨16,16⟩ && g == ⟨66,50⟩ && same == late && late.now == 20000 &&
    h == ⟨82,16⟩ && next.now == 30016 &&
    (Clock.replay {} 16 50 [(1000,true),(1015,true),(1016,true),(20000,true),
      (100,false),(30000,true),(30016,true)]) == next

private def paced : Bool := Id.run do
  let c : Clock := { now := 1000, animation := 20 }
  let a := Anim.Timeline.start .default (.linear 16) 20 (1 : Len) 10
  let b := Anim.Timeline.start .default (.easeIn 32) 20 (0 : UInt8) 255
  let tracks := [track a,track b]
  let c := c.armTracks tracks
  let idle : Plan := ⟨false,none⟩
  let gesture : Plan := ⟨false,some 1002⟩
  let urgent : Plan := ⟨true,some 1000⟩
  let (first,some _) := c.advance 1016 16 50 | return false
  let (last,some _) := first.advance 1032 16 50 | return false
  return planTracks c 16 tracks idle == ⟨true,some 1016⟩ &&
    planTracks c 16 tracks gesture == ⟨true,some 1002⟩ &&
    planTracks c 16 tracks urgent == urgent &&
    a.sample first.animation == 10 && b.sample first.animation != 255 &&
    planTracks first 16 tracks idle == ⟨true,some 1032⟩ &&
    b.sample last.animation == 255 && planTracks last 16 tracks idle == idle &&
    (last.armTracks tracks).lastFrame.isNone

private def hostTimer : Bool := Id.run do
  let timer : Timers .default Nat := {}
  let (q,none) := timer.after 0 120 42 | return false
  let (c,some info) := (Clock.arm {} true).advance 5000 16 40 | return false
  let some (42,_) := q.fire c.now | return false
  let host := plan c 16 {} q
  let instant := Anim.Timeline.start .default .immediate 5000 (10 : Len) 15
  return info.time == 40 && (q.fire c.animation).isNone &&
    planTracks c 16 [track instant] host == ⟨false,some 5000⟩ &&
    planTracks c 16 [some 100] host == ⟨true,some 5000⟩

private def boundaries : Bool := Id.run do
  let c := Clock.arm {} true
  let (same,none) := c.advance 0 0 0 | return false
  let (late,some info) := same.advance 1 0 0 | return false
  return c == same && info == ⟨0,0⟩ && late.now == 1 && late.lastFrame == some 1

/-- Regressions, rearming, suspension, mixed deadlines and independent wake sources. -/
def suite : Suite where
  name := "app.animationClock"
  run := do
    let a ← expect "capped traces and idle gaps" readings
    let b ← expect "heterogeneous tracks and gesture deadlines" paced
    let c ← expect "uncapped host timers and zero duration" hostTimer
    let d ← expect "zero interval and cap" boundaries
    return a+b+c+d

end Tests.App.AnimationClock

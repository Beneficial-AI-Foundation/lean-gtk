import LeanGtk.App.Scheduler
import Tests.Kit.Suite

/-! # Pure host-time traces (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace Tests.App.Scheduler

open LeanGtk LeanGtk.Scheduler

private def lim := { Limits.default with eventQueue := 3 }
private abbrev Queue := Timers lim Nat

private def clocks : Bool := Id.run do
  let (c, f) := (Clock.tick {} 1000).frame 50
  if f != ⟨0,0⟩ || (c.tick 900) != c then return false
  let (c, f) := (c.tick 1020).frame 50
  if f != ⟨20,20⟩ then return false
  let (c, f) := (c.tick 10000).frame 50
  return f == ⟨70,50⟩ && c.now == 10000 && (c.frame 50).2 == ⟨70,0⟩

private def wakes : Bool := Id.run do
  let c : Clock := { now := 100, lastFrame := some 90 }
  let q : Queue := {}
  let live : Demand := { animating := true }
  if plan c 16 {} q != ⟨false,none⟩ then return false
  if plan c 16 live q != ⟨true,some 106⟩ then return false
  if plan (c.tick 105) 16 live q != ⟨true,some 106⟩ then return false
  if plan (c.tick 110) 16 live q != ⟨true,some 110⟩ then return false
  if plan c 16 { pending := true } q != ⟨true,some 100⟩ then return false
  let (q, none) := q.after 100 4 1 | return false
  return plan c 16 {} q == ⟨false,some 104⟩ && plan c 16 live q == ⟨true,some 104⟩ &&
    plan c 16 { dirty := true } q == ⟨true,some 100⟩ &&
    plan (c.tick 150) 16 {} q == ⟨false,some 150⟩

private def commands : Bool := Id.run do
  let q : Queue := {}
  let (q, none) := q.after 5 5 1 | return false
  let (q, none) := q.after 5 0 2 | return false
  let (q, none) := q.after 8 2 3 | return false
  let (q, some retry) := q.after 8 4 4 | return false
  if retry.message != 4 || retry.due != 12 || (q.fire 4).isSome then return false
  let some (2,q) := q.fire 5 | return false
  let (q, none) := q.offer retry | return false
  let some (1,q) := q.fire 30 | return false
  let some (3,q) := q.fire 30 | return false
  let some (4,q) := q.fire 30 | return false
  return q.deadline.isNone && (q.fire 30).isNone

private def subscriptions : Bool := Id.run do
  let q : Queue := {}
  let (q, none) := q.every 0 1 10 1 | return false
  let (q, none) := q.after 0 12 2 | return false
  let (q, none) := q.every 0 2 15 3 | return false
  let (q, none) := q.every 0 1 0 4 | return false
  if q.deadline != some 1 then return false
  let some (4,q) := q.fire 10000 | return false
  let some (2,q) := q.fire 10000 | return false
  let some (3,q) := q.fire 10000 | return false
  return (q.fire 10000).isNone && q.deadline == some 10001 &&
    (q.cancel 1).deadline == some 10015 && ((q.cancel 1).cancel 2).deadline.isNone

/-- Clock regressions, idle, pacing, one-shots, period changes and backpressure. -/
def suite : Suite where
  name := "app.scheduler"
  run := do
    let a ← expect "monotone clock with capped frame delta" clocks
    let b ← expect "idle, urgent, timer and anchored frame wakes" wakes
    let c ← expect "earliest first, stable ties and retry" commands
    let d ← expect "late repeats, replacement and cancellation" subscriptions
    return a + b + c + d

end Tests.App.Scheduler

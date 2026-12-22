import LeanGtk.Anim.Presentation
import LeanGtk.App.Scheduler
import Tests.Kit.Suite

/-! # Sparse typed samples and model updates (Plan.md §4.8, §4.9 X-7) -/

namespace Tests.Anim.Presentation
open LeanGtk LeanGtk.Anim

private def initial : Attributes :=
  ⟨⟨0,0,10,20⟩,⟨2,4⟩,255,.ofRgb 0 0 0,.transparent⟩

private def moved : Attributes :=
  { initial with frame := ⟨20,0,30,20⟩, textOrigin := ⟨22,4⟩, opacity := 55 }

private def restyled : Attributes :=
  { moved with background := .ofRgb 0 0 255, foreground := .ofRgb 255 255 255 }

private def slide : Tracks :=
  Tracks.update .default 10 ⟨initial,moved,some (.linear 100),false⟩

private def sparse : Bool :=
  let (mask,v) := slide.sample 60
  let (done,target) := slide.sample 110
  mask .frame && mask .textOrigin && mask .opacity && !mask .background && !mask .foreground &&
    v.frame == ⟨10,0,20,20⟩ && v.textOrigin == ⟨12,4⟩ && v.opacity == 155 &&
    v.background == .transparent && target == moved && !(Tracks.keys.any done) &&
    slide.active 109 && !slide.active 110

private def independent : Bool :=
  let next := Tracks.update .default 60 ⟨moved,restyled,some (.linear 200),false⟩ (some slide)
  let pruned := next.prune 110
  let (mask,v) := pruned.sample 160
  let clock : Scheduler.Clock := { animation := 160, now := 9999 }
  next.frame == slide.frame && next.opacity == slide.opacity && pruned.frame.isNone &&
    !mask .frame && mask .foreground && mask .background &&
    v.frame == moved.frame && v.foreground == .ofRgb 128 128 128 &&
    v.background.b == 128 && v.background.a == 128 &&
    Scheduler.running clock pruned.deadlines && !Scheduler.running { clock with animation := 260 }
      pruned.deadlines && (pruned.prune 260).deadlines.all Option.isNone

private def velocity : Bool := Id.run do
  let old := Tracks.update .default 0 ⟨initial,moved,some .spring,false⟩
  let now := 40000000
  let s := (old.sample now).2
  let goal := { moved with textOrigin := ⟨s.textOrigin.x,50⟩ }
  let next := Tracks.update .default now ⟨moved,goal,some .spring,false⟩ (some old)
  let some prior := old.textOrigin | return false
  let some turn := next.textOrigin | return false
  let p := (next.sample (now+Spring.stepNs)).2.textOrigin
  return prior.frame now == turn.frame now && (next.sample now).2 == s &&
    p.x > s.textOrigin.x && p.y > s.textOrigin.y

private def cancellation : Bool :=
  let jump := Tracks.update .default 40 ⟨moved,initial,none,false⟩ (some slide)
  let stop := Tracks.update .default 40 ⟨moved,restyled,some .spring,true⟩ (some slide)
  let stale := Tracks.update .default 40 ⟨initial,initial,none,false⟩ (some slide)
  let instant := Tracks.update .default 40 ⟨moved,initial,some .immediate,false⟩ (some slide)
  let capped := Tracks.update { Limits.default with animDuration := 0 } 40
    ⟨initial,moved,some (.linear 100),false⟩
  [jump,stop,stale,instant,capped].all (fun s => !s.active 40) &&
    (jump.sample 40).2 == initial && (stop.sample 40).2 == restyled &&
    capped.diagnostic == some (.limitExceeded .animDuration 100 0) &&
    (capped.prune 40).diagnostic.isNone

/-- Exercise all five channel types, exact timing and old-to-new handoffs. -/
def suite : Suite where
  name := "anim.presentation"
  run := do
    let a ← expect "sparse mask and exact completion" sparse
    let b ← expect "independent completion, pruning and deadlines" independent
    let c ← expect "live spring retains its velocity vector" velocity
    let d ← expect "stale, plain, capped and reduced motion" cancellation
    return a+b+c+d

end Tests.Anim.Presentation

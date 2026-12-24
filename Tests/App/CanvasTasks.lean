import LeanGtk.App.Tasks
import LeanGtk.Graphics.Denote
import LeanGtk.Widgets.ContentOverlay
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # Scheduled page tiles against a naive model (Plan.md §1.4 R-PDF-1/2, §4.7 V-9/V-10, §9)

The model keeps plain lists, and finds each next job by scanning every
candidate. It shares no code with the scheduler except the tile geometry of
the unscheduled canvas. -/

namespace Tests.App.CanvasTasks
open LeanGtk LeanGtk.Tasks LeanGtk.TiledCanvas Tests.Kit

/-! ## Keyed jobs -/

/-- Class, distance and position in the plan: smaller starts first. -/
private def better (a b : (Nat × Nat × Nat) × Nat) : Bool :=
  a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 ||
    (a.1.2.1 == b.1.2.1 && a.1.2.2 < b.1.2.2)))

private structure Model where
  waiting : List ((Nat × Nat × Nat) × Nat) := []
  running : List (Nat × Nat) := []
  next : Nat := 0

private def Model.launch (m : Model) (workers : Nat) : Model × List (Nat × Nat) := Id.run do
  let mut m := m
  let mut out := []
  for _ in [:workers] do
    if m.running.length < workers then
      if let w :: ws := m.waiting then
        let best := ws.foldl (fun a b => if better b a then b else a) w
        m := {waiting := m.waiting.filter (·.2 != best.2)
              running := m.running ++ [(best.2,m.next)], next := m.next + 1}
        out := out ++ [(best.2,m.next - 1)]
  return (m,out)

private def Model.plan (m : Model) (workers : Nat) (wants : List (Want Nat)) :
    Model × List (Nat × Nat) := Id.run do
  let mut waiting := []
  let mut i := 0
  for w in wants do
    if !waiting.any (·.2 == w.key) && !m.running.any (·.1 == w.key) then
      waiting := waiting ++ [((w.cls.rank,w.distance,i),w.key)]
    i := i + 1
  return {m with waiting}.launch workers

private def keyed (seed : Nat) : Bool := Id.run do
  let mut r := Rng.ofSeed seed
  let workers := seed % 4 + 1
  let mut s := Tasks.empty Nat .default workers
  let mut m : Model := {}
  let mut wanted : List Nat := []
  for _ in [:120] do
    let (op,r1) := Gen.nat 3 r
    r := r1
    if op == 0 then
      let (wants,r2) := Gen.listOf 12 (do
        let k ← Gen.nat 15
        let c ← Gen.nat 2
        let d ← Gen.nat 3
        return (⟨k,if c == 0 then .visible else if c == 1 then .margin else .other,d⟩ : Want Nat)) r
      r := r2
      let .ok p := s.replan wants | return false
      let live := s.running.filter (·.live)
      if p.cancel != live.filter (fun q => !wants.any (·.key == q.key)) then return false
      let (m1,started) := m.plan workers wants
      if p.start.map (fun q => (q.key,q.ticket)) != started then return false
      s := p.state
      m := m1
      wanted := wants.map (·.key)
    else
      -- Tickets of finished or future runs are among the answers.
      let (ticket,r2) := Gen.natRange (s.next - 8) s.next r
      r := r2
      let (hit,s1,start) := s.finish ticket
      if hit.map (·.key) != (m.running.find? (·.2 == ticket)).map (·.1) then return false
      if let some q := hit then
        if q.live != wanted.contains q.key then return false
        let (m1,started) := {m with running := m.running.filter (·.2 != ticket)}.launch workers
        if start.map (fun q => (q.key,q.ticket)) != started then return false
        m := m1
      else if !start.isEmpty then return false
      s := s1
    if s.running.map (fun q => (q.key,q.ticket)) != m.running then return false
    if s.queue.length != m.waiting.length || s.running.length > workers then return false
  return true

private def queueLimit : Bool := Id.run do
  let lim := {Limits.default with eventQueue := 2}
  let want := fun k => (⟨k,.other,0⟩ : Want Nat)
  let .ok p := (Tasks.empty Nat lim 1).replan [want 0,want 1] | return false
  let .error (.limitExceeded .eventQueue 3 2) := p.state.replan [want 0,want 1,want 2] | return false
  return p.start.map (·.key) == [0] && p.state.queue.map (·.key) == [1]

/-! ## Page tiles -/

private def gray := Rgba.ofRgb 192 192 192

/-- Uniform tiles whose colour tells page, tile, density and revision apart. -/
private def render (j : Job) : Image :=
  let k := j.request.key
  let tone := (37*k.col + 101*k.row + 59*k.page + 17*j.revision +
    7*(j.density.num.toNat + j.density.den)) % 251
  let c := Rgba.ofRgb (tone.toUInt8) ((3*tone).toUInt8) (k.col.toUInt8)
  Image.ofFn j.request.width j.request.height fun _ _ => c

private def strip : TiledCanvas.Layout :=
  {page := 0, content := ⟨5000,2⟩, viewport := ⟨1100,2⟩, offset := ⟨0,0⟩}

private def tileBytes := 4*512*2

/-- The unscheduled canvas at this layout with every job answered. -/
private def answered (l : TiledCanvas.Layout) :
    Option (TiledCanvas.State .default (4*512*512*16)) := Id.run do
  let .ok (s,jobs) := TiledCanvas.start .default (4*512*512*16) l | return none
  let mut s := s
  for j in jobs do
    let .ok (t,_) := s.receive j (render j) | return none
    s := t
  return some s

private def same (a b : IRect → DisplayList) (l : TiledCanvas.Layout) : Bool :=
  let w := (l.scale.edge l.viewport.w).toNat
  let h := (l.scale.edge l.viewport.h).toNat
  let da := a ⟨7,5,7+w,5+h⟩
  let db := b ⟨7,5,7+w,5+h⟩
  (List.range (w/61+2)).all fun i => (List.range 3).all fun y =>
    da.denote (7+61*i,5+y*(h/3)) .transparent == db.denote (7+61*i,5+y*(h/3)) .transparent

private def workers := 3
private def pageBudget := 6*tileBytes
private abbrev Canvas := Scheduled .default pageBudget workers

/-- Everything a step must satisfy, found by scanning plain lists. -/
private def sound (s : Canvas) (start : List Job) : Bool := Id.run do
  let running := s.tasks.running
  let queue := s.tasks.queue
  let cells := s.resident.map (·.cell)
  if (s.resident.map (·.image.bytes.size)).sum > pageBudget then return false
  if running.length > workers || (!queue.isEmpty && running.length != workers) then return false
  let work := running.map (·.key) ++ queue.map (·.key)
  if work.eraseDups != work || work.any cells.contains then return false
  for t in s.base.tiles do
    let c := s.base.layout.cell t
    if !(cells.contains c || work.contains c || s.failed.contains c) then return false
  -- A started margin job means that no visible tile waits, and none is nearer.
  for j in start do
    let some r := running.find? (fun r => Scheduled.job r == j) | return false
    if queue.any fun w => w.cls.rank < r.want.cls.rank ||
        (w.cls == r.want.cls && w.distance < r.want.distance) then return false
  return true

private def move (l : TiledCanvas.Layout) (op amount : Nat) : TiledCanvas.Layout :=
  match op with
  | 0 | 1 | 2 => l.pan ⟨.ofPx (amount*97 - 1500),0⟩
  | 3 => l.zoomAt (if amount % 2 == 0 then 1 else 3/2) ⟨550,1⟩
  | 4 => {l with page := amount % 3}
  | _ => {l with revision := l.revision + 1}

private def viewer (seed : Nat) : Bool := Id.run do
  let mut r := Rng.ofSeed seed
  let .ok first := Scheduled.start .default pageBudget workers strip (seed % 3) | return false
  let mut s : Canvas := first.state
  if !sound s first.start then return false
  -- Every job ever started, so that answers can be late or repeated.
  let mut issued := first.start
  for _ in [:60] do
    let (op,r1) := Gen.nat 11 r
    let (amount,r2) := Gen.nat 30 r1
    r := r2
    let before := s
    if op < 6 then
      let .ok step := s.update (move s.base.layout op amount) | return false
      if step.start.any issued.contains then return false
      if step.cancel != (before.tasks.running.filter fun q =>
          q.live && !step.state.wanted.contains q.key).map Scheduled.job then return false
      -- Stored tiles that are still wanted survive.
      if before.resident.any fun x => step.state.wanted.contains x.cell &&
          !step.state.resident.any (·.cell == x.cell) then return false
      s := step.state
      issued := issued ++ step.start
      if !sound s step.start then return false
    else
      let some j := issued[(amount*7919) % issued.length]? | return false
      let run := s.tasks.running.find? fun q => Scheduled.job q == j
      let step :=
        if op == 6 then s.cancel j
        else if op == 7 then s.receive j (Image.ofFn 1 1 fun _ _ => gray)
        else if op == 8 then s.receive {j with revision := j.revision + 1} (render j)
        else s.receive j (render j)
      let hit := op != 8 && run.isSome
      if step.start.length != (if hit then min 1 before.tasks.queue.length else 0) then return false
      if step.diagnostic.isSome != (op == 7 && run.any (·.live)) then return false
      if step.start.any issued.contains then return false
      if !(hit && run.any (·.live)) then
        if !same (step.state.painter gray) (before.painter gray) before.base.layout then return false
      s := step.state
      issued := issued ++ step.start
      if !sound s step.start then return false
  -- Rest: retry failures, then answer in random order and count the steps.
  let .ok step := s.update s.base.layout | return false
  s := step.state
  let waiting := s.waiting
  let outstanding := s.outstanding
  if waiting > s.base.tiles.length || outstanding > s.wanted.length + workers then return false
  for n in [:outstanding] do
    if s.waiting != waiting - n then return false
    let (i,r1) := Gen.nat 100 r
    r := r1
    let some q := s.tasks.running[i % s.tasks.running.length]? | return false
    s := (s.receive (Scheduled.job q) (render (Scheduled.job q))).state
  let some direct := answered s.base.layout | return false
  return s.idle && s.outstanding == 0 && s.failed.isEmpty &&
    s.base.tiles == direct.tiles && same (s.painter gray) (direct.painter gray) s.base.layout

/-- One worker, a 5 × 5 page and the middle tile in view. -/
private def scripted : Bool := Id.run do
  let l : TiledCanvas.Layout :=
    {page := 2, content := ⟨2560,2560⟩, viewport := ⟨512,512⟩, offset := ⟨1024,1024⟩}
  let full := 4*512*512
  let .ok a := Scheduled.start .default (9*full) 1 l | return false
  let key := fun (j : Job) => (j.request.key.col,j.request.key.row)
  if a.start.map key != [(2,2)] || a.state.skipped != 0 then return false
  -- Edge neighbours precede corners, in row order.
  if a.state.tasks.queue.map (fun w => (w.key.key.col,w.key.key.row)) !=
      [(2,1),(1,2),(3,2),(2,3),(1,1),(3,1),(1,3),(3,3)] then return false
  -- The margin yields to the budget, and says so.
  let .ok tight := Scheduled.start .default (3*full) 1 l | return false
  if tight.state.skipped != 6 || tight.state.wanted.length != 3 then return false
  let .error _ := Scheduled.start .default (full-1) 1 l | return false
  let .error _ := Scheduled.start .default full 0 l | return false
  -- A pan drops the queue and marks the run. Going back revives it.
  let some first := a.start.head? | return false
  let view := (ScheduledCanvas a.state id).one
  let some adjust := view.handlers.onAdjust | return false
  let some d := adjust (.wheel ⟨-1024,-1024⟩) | return false
  let .ok b := a.state.update (a.state.base.layout.pan d) | return false
  if !b.start.isEmpty || b.cancel != [first] || b.state.tasks.running.any (·.live) then return false
  let .ok c := b.state.update l | return false
  if !c.start.isEmpty || !c.cancel.isEmpty || !c.state.tasks.running.all (·.live) then return false
  let c := c.state.receive first (render first)
  if c.start.map key != [(2,1)] then return false
  -- The dead run's answer is ignored; the visible corner starts next.
  let dead := b.state.receive first (render first)
  if dead.start.map key != [(0,0)] || !dead.state.resident.isEmpty then return false
  let some direct := answered l | return false
  let f : IRect := ⟨3,4,515,516⟩
  let p := ContentOverlay.placement direct f
  let q := ContentOverlay.placement c.state.base f
  return same (c.state.painter gray) (direct.painter gray) l &&
    p.origin == q.origin && p.density == q.density && p.clip == q.clip

/-- Edits in every frame starve the far visible tile. This is the documented
limit of the guarantee. At rest the tile starts within `waiting` completions. -/
private def moving : Bool := Id.run do
  let l := {strip with viewport := ⟨1536,2⟩}
  let .ok first := Scheduled.start .default pageBudget 1 l 0 | return false
  let mut s := first.state
  for i in [:50] do
    let some r := s.tasks.running.head? | return false
    if r.want.key.key.col != 1 && i > 0 then return false
    s := (s.receive (Scheduled.job r) (render (Scheduled.job r))).state
    let some r := s.tasks.running.head? | return false
    let .ok next := s.update {l with revision := i+1} | return false
    s := next.state
    s := (s.cancel (Scheduled.job r)).state
  let n := s.waiting
  if n != 2 then return false
  for _ in [:n] do
    let some r := s.tasks.running.head? | return false
    s := (s.receive (Scheduled.job r) (render (Scheduled.job r))).state
  return s.waiting == 0

/-- Run seeds until one fails. -/
private def seeds (label : String) (first count : Nat) (check : Nat → Bool) : IO Nat := do
  for i in [:count] do
    if !check (first+i) then return ← expect s!"{label} (seed {first+i})" false
  return 0

/-- Order, cancellation, bounds, progress and equality of pixels. -/
def suite : Suite where
  name := "app.canvasTasks"
  run := do
    let a ← seeds "keyed jobs agree with the naive model" 19600 300 keyed
    let b ← expect "a plan beyond the queue limit is an error" queueLimit
    let c ← seeds "random viewer sessions" 19600 40 viewer
    let d ← expect "margin order, budget, revival and overlays" scripted
    let e ← expect "constant edits, then rest" moving
    return a+b+c+d+e

end Tests.App.CanvasTasks

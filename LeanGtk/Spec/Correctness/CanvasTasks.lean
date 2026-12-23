import LeanGtk.App.Tasks

/-! # Priorities, cancellation and progress of background work (Plan.md §1.4 R-PDF-1/2, §4.1 S-7,
§4.7 V-9/V-10, §4.12 P-1/P-3, §8.4)

The first group is about any keyed jobs, the second about page tiles. Progress
is counted in completions of running jobs, not in time: nothing here says how
long a renderer takes.
-/

namespace LeanGtk.Spec
open Tasks TiledCanvas

/-- Completions of running jobs in any order, with the runs they started. -/
inductive TasksCompleted {κ : Type} {lim : Limits} {workers : Nat} :
    Nat → Tasks.State κ lim workers → List (Run κ) → Tasks.State κ lim workers → Prop
  | still (s) : TasksCompleted 0 s [] s
  | next {n s started t r result u more} (prev : TasksCompleted n s started t)
      (running : r ∈ t.running) (done : t.finish r.ticket = (result,u,more)) :
      TasksCompleted (n+1) s (started ++ more) u

/-- PRIMARY SPEC
S-7. At most the configured number of jobs run and at most the event queue
limit wait. A plan beyond that limit is an error, never a shortened plan. -/
def tasks_bounds : Prop :=
  ∀ {κ : Type} [DecidableEq κ] {lim : Limits} {workers : Nat} (s : Tasks.State κ lim workers),
    s.running.length ≤ workers ∧ s.queue.length ≤ lim.eventQueue ∧
    ∀ wants : List (Want κ), lim.eventQueue < wants.length →
      s.replan wants = .error (.limitExceeded .eventQueue wants.length lim.eventQueue)

/-- PRIMARY SPEC
V-10. No key runs twice at the same time, and no running key waits for a
second run. New runs get tickets that were never used before, so a late
answer cannot be taken for the answer of a newer run. -/
def tasks_distinct : Prop :=
  ∀ {κ : Type} [DecidableEq κ] {lim : Limits} {workers : Nat} (s : Tasks.State κ lim workers),
    (s.running.map Run.key ++ s.queue.map Want.key).Nodup ∧
    (s.running.map Run.ticket).Nodup ∧ (∀ r ∈ s.running, r.ticket < s.next) ∧
    (∀ wants p, s.replan wants = .ok p →
      s.next ≤ p.state.next ∧ ∀ r ∈ p.start, s.next ≤ r.ticket) ∧
    (∀ ticket, let out := s.finish ticket
      s.next ≤ out.2.1.next ∧ ∀ r ∈ out.2.2, s.next ≤ r.ticket)

/-- PRIMARY SPEC
V-9. Whenever a job starts, no job that is still waiting precedes it: not in
class, and within its class not in distance. -/
def tasks_priority : Prop :=
  ∀ {κ : Type} [DecidableEq κ] {lim : Limits} {workers : Nat} (s : Tasks.State κ lim workers),
    (∀ wants p, s.replan wants = .ok p →
      ∀ r ∈ p.start, r.want ∈ wants ∧ ∀ w ∈ p.state.queue, r.want.le w = true) ∧
    (∀ ticket, let out := s.finish ticket
      ∀ r ∈ out.2.2, r.want ∈ s.queue ∧ ∀ w ∈ out.2.1.queue, r.want.le w = true)

/-- PRIMARY SPEC
V-10. After a new plan only wanted jobs wait, and every wanted job waits or
runs. Running jobs keep their ticket. They are live exactly if wanted, and the
plan reports each run that just became useless. -/
def tasks_cancellation : Prop :=
  ∀ {κ : Type} [DecidableEq κ] {lim : Limits} {workers : Nat} (s : Tasks.State κ lim workers)
    (wants : List (Want κ)) (p : Tasks.Plan κ lim workers), s.replan wants = .ok p →
    (∀ w ∈ p.state.queue, w ∈ wants) ∧
    (∀ w ∈ wants, w.key ∈ p.state.running.map Run.key ∨ w.key ∈ p.state.queue.map Want.key) ∧
    (∀ r ∈ s.running, ∃ q ∈ p.state.running, q.want = r.want ∧ q.ticket = r.ticket) ∧
    (∀ r ∈ p.state.running, r.live = true ↔ r.key ∈ wants.map Want.key) ∧
    (∀ r, r ∈ p.cancel ↔ r ∈ s.running ∧ r.live = true ∧ r.key ∉ wants.map Want.key)

/-- PRIMARY SPEC
V-9. Starvation freedom for a fixed plan. After n completions, in any order,
exactly the first n waiting jobs have started, in order: the job at position i
starts at completion i + 1. Each completion lowers the number of waiting and
running jobs by one. No worker is idle while a job waits, in any state. -/
def tasks_progress : Prop :=
  ∀ {κ : Type} {lim : Limits} {workers n : Nat} (s t : Tasks.State κ lim workers)
    (started : List (Run κ)), TasksCompleted n s started t →
    started.map Run.want = s.queue.take n ∧ t.queue = s.queue.drop n ∧
    t.queue.length + t.running.length + n = s.queue.length + s.running.length ∧
    (t.queue ≠ [] → t.running.length = workers)

/-- A page renderer. It sees a job's tile, size, density and revision, but its
answer may not depend on the request's generation or serial number. -/
def TileRenderer := TileCache.Key → Nat → Nat → Rat → Nat → Image

/-- The renderer's answer to a job. -/
def TileRenderer.answer (f : TileRenderer) (j : Job) : Image :=
  f j.request.key j.request.width j.request.height j.density j.revision

/-- The renderer returns images of the requested size. -/
def TileRenderer.Sized (f : TileRenderer) : Prop :=
  ∀ k w h d v, (f k w h d v).w = w ∧ (f k w h d v).h = h

/-- `CanvasReplies ok n s t`: from `s`, with the viewport at rest, `n` running
jobs ended in any order with outcomes that `ok` admits, which led to `t`. -/
inductive CanvasReplies {lim : Limits} {budget workers : Nat} (ok : Job → Option Image → Prop) :
    Nat → Scheduled lim budget workers → Scheduled lim budget workers → Prop
  | still (s) : CanvasReplies ok 0 s s
  | next {n s t r image} (prev : CanvasReplies ok n s t) (running : r ∈ t.tasks.running)
      (admitted : ok (Scheduled.job r) image) :
      CanvasReplies ok (n+1) s (t.complete (Scheduled.job r) image).state

/-- States of the unscheduled canvas when a renderer answers its jobs. Answers
may be late, repeated or for unknown jobs. -/
inductive DirectCanvas {lim : Limits} {budget : Nat} (f : TileRenderer) :
    TiledCanvas.State lim budget → Prop
  | start {layout s jobs} (ok : TiledCanvas.start lim budget layout = .ok (s,jobs)) :
      DirectCanvas f s
  | update {s layout t jobs} (prev : DirectCanvas f s) (ok : s.update layout = .ok (t,jobs)) :
      DirectCanvas f t
  | receive {s job t jobs} (prev : DirectCanvas f s)
      (ok : s.receive job (f.answer job) = .ok (t,jobs)) : DirectCanvas f t

/-- States of the scheduled canvas under the same conditions. Jobs may also
fail or be revoked. -/
inductive ScheduledHistory {lim : Limits} {budget workers : Nat} (f : TileRenderer) :
    Scheduled lim budget workers → Prop
  | start {layout margin step}
      (ok : Scheduled.start lim budget workers layout margin = .ok step) :
      ScheduledHistory f step.state
  | update {s layout step} (prev : ScheduledHistory f s) (ok : s.update layout = .ok step) :
      ScheduledHistory f step.state
  | receive {s} (job) (prev : ScheduledHistory f s) :
      ScheduledHistory f (s.receive job (f.answer job)).state
  | cancel {s} (job) (prev : ScheduledHistory f s) : ScheduledHistory f (s.cancel job).state

/-- PRIMARY SPEC
R-PDF-2, V-9. If an operation starts a job for a tile that is not visible,
then no visible tile is waiting: each one is stored, being rendered, or has
failed since the last update. -/
def canvas_tasks_visible_first : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers)
    (step : Scheduled.Step lim budget workers),
    (∃ layout margin, Scheduled.start lim budget workers layout margin = .ok step) ∨
      (∃ layout, s.update layout = .ok step) ∨
      (∃ job image, step = s.complete job image) →
    ∀ r ∈ step.state.tasks.running, Scheduled.job r ∈ step.start →
      r.key ∉ step.state.visible →
      ∀ c ∈ step.state.visible, c ∉ step.state.tasks.queue.map Want.key ∧
        (c ∈ step.state.resident.map Resident.cell ∨
          c ∈ step.state.tasks.running.map Run.key ∨ c ∈ step.state.failed)

/-- PRIMARY SPEC
R-PDF-2, V-9. Starvation freedom, first half. While the viewport is at rest,
all visible tiles have been started after at most as many completions as
visible tiles were waiting, whatever the order and outcome of the
completions. That number is at most the number of visible tiles. -/
def canvas_tasks_started : Prop :=
  ∀ {lim : Limits} {budget workers n : Nat} (s t : Scheduled lim budget workers),
    CanvasReplies (fun _ _ => True) n s t →
    s.waiting ≤ s.base.tiles.length ∧ t.waiting = s.waiting - n ∧
    t.base = s.base ∧ (s.waiting ≤ n → ∀ c ∈ t.visible, c ∉ t.tasks.queue.map Want.key)

/-- PRIMARY SPEC
R-PDF-2, V-9. Starvation freedom, second half. If the viewport is at rest and
each completion brings an image of the right size, then exactly `outstanding`
completions are possible, at most the wanted tiles plus the workers. Until
then a job is running. After them nothing is outstanding and every visible
tile is stored. An update leaves no failed tiles, so it is a valid start. -/
def canvas_tasks_received : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers),
    s.outstanding ≤ s.wanted.length + workers ∧
    (∀ layout step, s.update layout = .ok step → step.state.failed = []) ∧
    ∀ (f : TileRenderer) (n : Nat) (t : Scheduled lim budget workers),
      f.Sized → 0 < workers → s.failed = [] →
      CanvasReplies (fun j i => i = some (f.answer j)) n s t →
      n ≤ s.outstanding ∧ t.outstanding = s.outstanding - n ∧
      (n < s.outstanding → t.tasks.running ≠ []) ∧
      (n = s.outstanding → t.idle = true ∧
        ∀ c ∈ t.visible, (t.lookup c).isSome = true)

/-- PRIMARY SPEC
R-PDF-1, V-9. What holds however the viewport moved before, for ever if need
be: while a visible tile waits, all workers are busy, and the end of any run
starts exactly one job, which is for a tile visible now. A particular tile has
no bound then, since each update can bring nearer tiles. -/
def canvas_tasks_moving : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers),
    0 < s.waiting → s.tasks.running.length = workers ∧
    ∀ r ∈ s.tasks.running, ∀ image, ∃ q ∈ (s.complete (Scheduled.job r) image).state.tasks.running,
      (s.complete (Scheduled.job r) image).start = [Scheduled.job q] ∧
      q.key ∈ (s.complete (Scheduled.job r) image).state.visible

/-- PRIMARY SPEC
R-PDF-1, P-3. An answer that belongs to no live run never changes the stored
images or the pixels drawn. If it belongs to no run at all, because it is
repeated, altered or unknown, it changes nothing and starts nothing. -/
def canvas_tasks_stale : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers) (job : Job)
    (image : Option Image),
    ((∀ r ∈ s.tasks.running, Scheduled.job r = job → r.live = false) →
      (s.complete job image).state.resident = s.resident ∧
      ∀ placeholder, (s.complete job image).state.painter placeholder = s.painter placeholder) ∧
    ((∀ r ∈ s.tasks.running, Scheduled.job r ≠ job) →
      (s.complete job image).state = s ∧ (s.complete job image).start = [])

/-- PRIMARY SPEC
S-7, R-PDF-2. The stored pixels fit the byte budget. Stored tiles and waiting
jobs respect the event queue limit, and at most `workers` jobs run. No tile
that is stored or being rendered is asked for again. -/
def canvas_tasks_bounds : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers),
    (s.resident.map fun r => r.image.bytes.size).sum ≤ budget ∧
    s.resident.length ≤ lim.eventQueue ∧ s.tasks.queue.length ≤ lim.eventQueue ∧
    s.tasks.running.length ≤ workers ∧
    (s.resident.map Resident.cell ++ (s.tasks.running.map Run.key ++
      s.tasks.queue.map Want.key)).Nodup

/-- PRIMARY SPEC
R-PDF-2, P-3. A stored tile that is wanted is never evicted, neither by an
answer nor by an update that still wants it. The answer of a live run is
stored if it has the right size. -/
def canvas_tasks_retained : Prop :=
  ∀ {lim : Limits} {budget workers : Nat} (s : Scheduled lim budget workers),
    (∀ job image, ∀ r ∈ s.resident, r.cell ∈ s.wanted →
      r ∈ (s.complete job image).state.resident) ∧
    (∀ layout step, s.update layout = .ok step → ∀ r ∈ s.resident, r.cell ∈ step.state.wanted →
      r ∈ step.state.resident) ∧
    (∀ r ∈ s.tasks.running, r.live = true → ∀ image : Image,
      image.w = r.key.width → image.h = r.key.height →
      ⟨r.key,image⟩ ∈ (s.receive (Scheduled.job r) image).state.resident)

/-- PRIMARY SPEC
R-PDF-1/2, P-1. Scheduling does not change the picture. Take any history of
`TiledCanvas.State` and any history of `Scheduled`, with their own pans, zooms
and orders of answers, served by the same renderer. If both show the same
layout, all jobs are answered and no tile has failed, they draw the same. -/
def canvas_tasks_same_pixels : Prop :=
  ∀ {lim : Limits} {budget budget' workers : Nat} (f : TileRenderer)
    (s : TiledCanvas.State lim budget) (t : Scheduled lim budget' workers),
    DirectCanvas f s → ScheduledHistory f t → s.layout = t.base.layout →
    s.cache.pending = [] → t.idle = true → t.failed = [] →
    ∀ placeholder, s.painter placeholder = t.painter placeholder

end LeanGtk.Spec

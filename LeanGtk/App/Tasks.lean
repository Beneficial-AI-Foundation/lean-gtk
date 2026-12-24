import LeanGtk.Widgets.TiledCanvas

/-! # Background work in priority order (Plan.md §1.4 R-PDF-1/2, §3.3, §4.1 S-7, §4.7 V-10, §8.4)

`Tasks` schedules keyed jobs without running them. Each operation returns the
runs to start; the host launches them through its usual effects and calls
`finish` once per run, for a result, a failure or an acknowledged revocation.

1. `replan` replaces the wanted jobs. Waiting jobs that are no longer wanted
   are dropped. A running job keeps its slot: it is marked dead when unwanted
   and live again when a later plan wants it, so no key ever runs twice.
2. Waiting jobs are ordered by class, then distance, then position in the plan.
3. A free worker takes the first waiting job at once.

While the wanted set is still, the i-th completion starts the i-th waiting job.
If the plan changes for ever, a given job may wait for ever, because each plan
can bring better jobs. What still holds then: no worker idles while a job
waits, and every completion starts the best job of the current plan.

`TiledCanvas.Scheduled` applies this to page tiles. It is opt-in and draws the
same pixels as `TiledCanvas.State` once all jobs are answered.
-/

namespace LeanGtk.Tasks

/-- Urgency of a job. A class precedes all later ones, whatever the distance. -/
inductive Class where
  | visible
  | margin
  | other
  deriving DecidableEq, Repr

/-- Position of a class in the order of urgency. -/
def Class.rank : Class → Nat
  | .visible => 0
  | .margin => 1
  | .other => 2

/-- A wanted job. Equal keys mean interchangeable results. -/
structure Want (κ : Type) where
  key : κ
  cls : Class
  distance : Nat
  deriving DecidableEq, Repr

/-- Whether the first job may start before the second. -/
def Want.le {κ : Type} (a b : Want κ) : Bool :=
  a.cls.rank < b.cls.rank || (a.cls.rank == b.cls.rank && a.distance ≤ b.distance)

/-- A started job. Tickets are never reused. A dead run (`live = false`) still
occupies its worker, but nobody wants its result. -/
structure Run (κ : Type) where
  want : Want κ
  ticket : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- The key of a started job. -/
def Run.key {κ : Type} (r : Run κ) : κ := r.want.key

/-- The scheduler's data: waiting jobs, best first, and started ones. -/
structure Core (κ : Type) where
  queue : List (Want κ) := []
  running : List (Run κ) := []
  next : Nat := 0

/-- What holds between any two operations. -/
structure Core.Valid {κ : Type} (lim : Limits) (workers : Nat) (c : Core κ) : Prop where
  /-- The queue is in priority order. -/
  sorted : c.queue.Pairwise (fun a b => a.le b = true)
  /-- No key is running twice, waiting twice, or both running and waiting. -/
  distinct : (c.running.map Run.key ++ c.queue.map Want.key).Nodup
  /-- Tickets identify runs. -/
  tickets : (c.running.map Run.ticket).Nodup
  /-- The next ticket is new. -/
  fresh : ∀ r ∈ c.running, r.ticket < c.next
  /-- The queue respects the event queue limit. -/
  queueBound : c.queue.length ≤ lim.eventQueue
  /-- At most the configured number of jobs run. -/
  runBound : c.running.length ≤ workers
  /-- No worker is idle while a job waits. -/
  busy : c.queue ≠ [] → c.running.length = workers

/-- A scheduler with its invariant. -/
structure State (κ : Type) (lim : Limits) (workers : Nat) extends Core κ where
  valid : toCore.Valid lim workers

variable {κ : Type} {lim : Limits} {workers : Nat}

/-- No work. -/
def empty (κ : Type) (lim : Limits) (workers : Nat) : State κ lim workers :=
  ⟨{}, by constructor <;> simp⟩

/-- Give each free worker the best waiting job. Returns the new runs in order. -/
def Core.fill (workers : Nat) (c : Core κ) : Core κ × List (Run κ) :=
  let free := workers - c.running.length
  let started := ((c.queue.take free).zipIdx c.next).map fun (w,i) => ⟨w,i,true⟩
  ({queue := c.queue.drop free, running := c.running ++ started, next := c.next + started.length}, started)

/-- Filling keeps the jobs and their order; it moves a prefix of the queue. -/
theorem Core.fill_want (c : Core κ) :
    (c.fill workers).2.map Run.want = c.queue.take (workers - c.running.length) := by
  simp only [fill, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.zipIdx_map_fst ..)

/-- The new runs carry consecutive new tickets. -/
theorem Core.fill_ticket (c : Core κ) : (c.fill workers).2.map Run.ticket =
    List.range' c.next (c.queue.take (workers - c.running.length)).length := by
  simp only [fill, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.zipIdx_map_snd ..)

/-- Filling establishes the invariant from everything but `busy`. -/
theorem Core.fill_valid (c : Core κ)
    (sorted : c.queue.Pairwise (fun a b => a.le b = true))
    (distinct : (c.running.map Run.key ++ c.queue.map Want.key).Nodup)
    (tickets : (c.running.map Run.ticket).Nodup)
    (fresh : ∀ r ∈ c.running, r.ticket < c.next)
    (queueBound : c.queue.length ≤ lim.eventQueue)
    (runBound : c.running.length ≤ workers) : (c.fill workers).1.Valid lim workers := by
  have hw := c.fill_want (workers := workers)
  have ht := c.fill_ticket (workers := workers)
  have hk : (c.fill workers).2.map Run.key =
      (c.queue.take (workers - c.running.length)).map Want.key := by
    rw [← hw, List.map_map]; rfl
  have hl := congrArg List.length hw
  simp only [List.length_map, List.length_take] at hl
  have hr : (c.fill workers).1.running = c.running ++ (c.fill workers).2 := rfl
  have hq : (c.fill workers).1.queue = c.queue.drop (workers - c.running.length) := rfl
  have hn : (c.fill workers).1.next = c.next + (c.fill workers).2.length := rfl
  have small : ∀ r ∈ (c.fill workers).2,
      c.next ≤ r.ticket ∧ r.ticket < c.next + (c.fill workers).2.length := by
    intro r hr
    have := List.mem_map_of_mem (f := Run.ticket) hr
    rw [ht, List.mem_range'_1, List.length_take] at this
    omega
  constructor
  · rw [hq]; exact sorted.sublist (List.drop_sublist ..)
  · rw [hr, hq, List.map_append, hk, List.append_assoc, ← List.map_append, List.take_append_drop]
    exact distinct
  · rw [hr, List.map_append, List.nodup_append]
    refine ⟨tickets, ht ▸ List.nodup_range' .., ?_⟩
    intro a ha b hb e
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    have := fresh r hr
    have := small q hq
    omega
  · intro r h
    rw [hr, List.mem_append] at h
    rw [hn]
    rcases h with h | h
    · have := fresh r h; omega
    · exact (small r h).2
  · rw [hq, List.length_drop]; omega
  · rw [hr, List.length_append]; omega
  · rw [hq, hr, List.length_append]
    intro h
    have := List.length_pos_iff.mpr h
    rw [List.length_drop] at this
    omega

/-- Keep the first mention of each key. -/
def distinct [DecidableEq κ] (wants : List (Want κ)) : List (Want κ) :=
  (wants.foldl (fun acc w => if acc.any (·.key == w.key) then acc else w :: acc) []).reverse

private theorem distinct_go [DecidableEq κ] (wants acc : List (Want κ))
    (h : (acc.map Want.key).Nodup) :
    let out := wants.foldl (fun acc w => if acc.any (·.key == w.key) then acc else w :: acc) acc
    (out.map Want.key).Nodup ∧ (∀ w ∈ out, w ∈ acc ∨ w ∈ wants) ∧
      (∀ w, w ∈ acc ∨ w ∈ wants → w.key ∈ out.map Want.key) := by
  induction wants generalizing acc with
  | nil => simpa [h] using fun w hw => ⟨w, hw, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨a, b, c⟩ := ih acc h
      refine ⟨a, fun w hw => (b w hw).imp id (List.mem_cons_of_mem _), fun w hw => ?_⟩
      rcases hw with hw | hw
      · exact c w (.inl hw)
      · rcases List.mem_cons.mp hw with rfl | hw
        · simp only [List.any_eq_true, beq_iff_eq] at hx
          obtain ⟨y, hy, e⟩ := hx
          exact e ▸ c y (.inl hy)
        · exact c w (.inr hw)
    · rename_i hx
      have hn : ((x :: acc).map Want.key).Nodup := by
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hx ?_, h⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
        exact List.any_eq_true.mpr ⟨y, hy, by simp [e]⟩
      obtain ⟨a, b, c⟩ := ih (x :: acc) hn
      refine ⟨a, fun w hw => ?_, fun w hw => c w ?_⟩
      · have := b w hw; simp only [List.mem_cons] at this ⊢; grind
      · simp only [List.mem_cons] at hw ⊢; grind

/-- Deduplication: distinct keys, no new jobs, no lost key. -/
theorem distinct_spec [DecidableEq κ] (wants : List (Want κ)) :
    ((distinct wants).map Want.key).Nodup ∧ (∀ w ∈ distinct wants, w ∈ wants) ∧
      (∀ w ∈ wants, w.key ∈ (distinct wants).map Want.key) := by
  obtain ⟨a, b, c⟩ := distinct_go wants [] (by simp)
  refine ⟨?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [distinct, List.map_reverse]
    exact List.pairwise_reverse.mpr (a.imp Ne.symm)
  · simpa using b w (List.mem_reverse.mp hw)
  · rw [distinct, List.map_reverse, List.mem_reverse]; exact c w (.inr hw)

/-- A plan's data before free workers are filled. Running jobs stay in place. -/
def Core.replan [DecidableEq κ] (c : Core κ) (wants : List (Want κ)) : Core κ :=
  let fresh := (distinct wants).filter fun w => !c.running.any (·.key == w.key)
  {c with
    queue := fresh.mergeSort Want.le
    running := c.running.map fun r => {r with live := wants.any (·.key == r.key)}}

/-- The jobs that wait after planning are the wanted ones that are not running. -/
theorem Core.mem_replan [DecidableEq κ] (c : Core κ) (wants : List (Want κ)) (w : Want κ) :
    w ∈ (c.replan wants).queue ↔ w ∈ distinct wants ∧ w.key ∉ c.running.map Run.key := by
  simp [replan, List.mem_mergeSort]

private theorem le_trans (a b c : Want κ) (h : a.le b = true) (g : b.le c = true) :
    a.le c = true := by
  simp only [Want.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

private theorem le_total (a b : Want κ) : (a.le b || b.le a) = true := by
  simp only [Want.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

/-- What a plan starts, and the runs that it made useless. A host may try to
stop the latter. It must still call `finish` for them. -/
structure Plan (κ : Type) (lim : Limits) (workers : Nat) where
  state : State κ lim workers
  start : List (Run κ)
  cancel : List (Run κ)

/-- Runs that were live and are not wanted any more. -/
def Core.cancelled [DecidableEq κ] (c : Core κ) (wants : List (Want κ)) : List (Run κ) :=
  c.running.filter fun r => r.live && !wants.any (·.key == r.key)

/-- Planning and filling keep the invariant if the plan is within the limit. -/
theorem State.replan_valid [DecidableEq κ] (s : State κ lim workers) (wants : List (Want κ))
    (h : wants.length ≤ lim.eventQueue) :
    ((s.toCore.replan wants).fill workers).1.Valid lim workers := by
  have hk : (s.toCore.replan wants).running.map Run.key = s.running.map Run.key := by
    simp only [Core.replan, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have ht : (s.toCore.replan wants).running.map Run.ticket = s.running.map Run.ticket := by
    simp only [Core.replan, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hd := distinct_spec wants
  have hq : ((s.toCore.replan wants).queue.map Want.key).Nodup :=
    (((List.mergeSort_perm ..).map _).nodup_iff).mpr
      (hd.1.sublist (List.filter_sublist.map _))
  apply Core.fill_valid
  · exact List.pairwise_mergeSort le_trans le_total _
  · rw [hk, List.nodup_append]
    refine ⟨(List.nodup_append.mp s.valid.distinct).1, hq, ?_⟩
    intro a ha b hb e
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    exact ((Core.mem_replan ..).mp hw).2 (e ▸ ha)
  · rw [ht]; exact s.valid.tickets
  · intro r hr
    have hm := List.mem_map_of_mem (f := Run.ticket) hr
    rw [ht] at hm
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
    exact e ▸ s.valid.fresh q hq
  · have hs : (s.toCore.replan wants).queue.map Want.key ⊆ wants.map Want.key := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
      exact List.mem_map_of_mem (hd.2.1 w ((Core.mem_replan ..).mp hw).1)
    have := hq.length_le_of_subset hs
    simp only [List.length_map] at this
    omega
  · have := congrArg List.length hk
    simp only [List.length_map] at this
    rw [this]; exact s.valid.runBound

/-- Replace the wanted jobs. The first mention of a key counts. More wanted
jobs than the event queue limit are an error, not a shorter plan. -/
def State.replan [DecidableEq κ] (s : State κ lim workers) (wants : List (Want κ)) :
    Result (Plan κ lim workers) :=
  if h : wants.length ≤ lim.eventQueue then
    let out := (s.toCore.replan wants).fill workers
    .ok ⟨⟨out.1, s.replan_valid wants h⟩, out.2, s.toCore.cancelled wants⟩
  else .error (.limitExceeded .eventQueue wants.length lim.eventQueue)

/-- Remove a run and give its worker the next job. -/
def Core.finish (workers : Nat) (c : Core κ) (ticket : Nat) : Core κ × List (Run κ) :=
  Core.fill workers {c with running := c.running.eraseP (·.ticket == ticket)}

/-- Completing a run keeps the invariant. -/
theorem State.finish_valid (s : State κ lim workers) (ticket : Nat) :
    (s.toCore.finish workers ticket).1.Valid lim workers := by
  have hs : (s.running.eraseP (·.ticket == ticket)).Sublist s.running := List.eraseP_sublist
  apply Core.fill_valid
  · exact s.valid.sorted
  · exact s.valid.distinct.sublist ((hs.map _).append (List.Sublist.refl _))
  · exact s.valid.tickets.sublist (hs.map _)
  · exact fun r hr => s.valid.fresh r (hs.subset hr)
  · exact s.valid.queueBound
  · exact Nat.le_trans hs.length_le s.valid.runBound

/-- Record that a run ended, for whatever reason. Unknown tickets, such as a
second reply, change nothing. Otherwise return the run, whose `live` says
whether its result is wanted, and at most one run to start. -/
def State.finish (s : State κ lim workers) (ticket : Nat) :
    Option (Run κ) × State κ lim workers × List (Run κ) :=
  match s.running.find? (·.ticket == ticket) with
  | none => (none, s, [])
  | some r =>
    let out := s.toCore.finish workers ticket
    (some r, ⟨out.1, s.finish_valid ticket⟩, out.2)

/-- Removing a run frees one worker, so exactly the first waiting job starts. -/
theorem State.finish_queue (s : State κ lim workers) (r : Run κ) (hr : r ∈ s.running) :
    (s.toCore.finish workers r.ticket).1.queue = s.queue.drop 1 ∧
    (s.toCore.finish workers r.ticket).2.map Run.want = s.queue.take 1 := by
  have hl : (s.running.eraseP (·.ticket == r.ticket)).length = s.running.length - 1 :=
    List.length_eraseP_of_mem hr (by simp)
  have hp := List.length_pos_of_mem hr
  have hb := s.valid.busy
  have hle := s.valid.runBound
  constructor
  · change s.queue.drop (workers - (s.running.eraseP _).length) = _
    by_cases hq : s.queue = []
    · simp [hq]
    · have := hb hq; congr 1; omega
  · rw [Core.finish, Core.fill_want]
    change s.queue.take (workers - (s.running.eraseP _).length) = _
    by_cases hq : s.queue = []
    · simp [hq]
    · have := hb hq; congr 1; omega

/-- A ticket finds its own run. -/
theorem State.find_ticket (s : State κ lim workers) (r : Run κ) (hr : r ∈ s.running) :
    s.running.find? (·.ticket == r.ticket) = some r := by
  have key : ∀ l : List (Run κ), (l.map Run.ticket).Nodup → r ∈ l →
      l.find? (·.ticket == r.ticket) = some r := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro hn hm
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · have : x.ticket ≠ r.ticket := fun e => hn.1 (e ▸ List.mem_map_of_mem hm)
        simp [this, ih hn.2 hm]
  exact key _ s.valid.tickets hr

/-- Completing a run leaves the other runs in place and adds the started ones. -/
theorem State.finish_running (s : State κ lim workers) (r q : Run κ) (hr : r ∈ s.running) :
    q ∈ (s.toCore.finish workers r.ticket).1.running ↔
      (q ∈ s.running ∧ q ≠ r) ∨ q ∈ (s.toCore.finish workers r.ticket).2 := by
  have hq : (s.toCore.finish workers r.ticket).1.running =
    s.running.eraseP (·.ticket == r.ticket) ++ (s.toCore.finish workers r.ticket).2 := rfl
  rw [hq, List.mem_append]
  apply or_congr_left
  have hf := s.find_ticket r hr
  have ht := s.valid.tickets
  have key : ∀ l : List (Run κ), (l.map Run.ticket).Nodup → r ∈ l →
      (q ∈ l.eraseP (·.ticket == r.ticket) ↔ q ∈ l ∧ q ≠ r) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro hn hm
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hm with rfl | hm
      · have : r ∉ xs := fun h => hn.1 (List.mem_map_of_mem h)
        simp only [beq_self_eq_true, List.eraseP_cons_of_pos, List.mem_cons]
        grind
      · have hx : x.ticket ≠ r.ticket := fun e => hn.1 (e ▸ List.mem_map_of_mem hm)
        have : x ≠ r := fun e => hx (e ▸ rfl)
        simp only [List.eraseP_cons, List.mem_cons, beq_eq_false_iff_ne.mpr hx]
        grind
  exact key _ ht hr

/-- `finish` on a running job, without the search. -/
theorem State.finish_eq (s : State κ lim workers) (r : Run κ) (hr : r ∈ s.running) :
    s.finish r.ticket = (some r,
      ⟨(s.toCore.finish workers r.ticket).1, s.finish_valid r.ticket⟩,
      (s.toCore.finish workers r.ticket).2) := by
  simp [finish, s.find_ticket r hr]

/-- Runs with distinct keys are told apart by them. -/
theorem run_unique (l : List (Run κ)) (h : (l.map Run.key).Nodup) (a b : Run κ)
    (ha : a ∈ l) (hb : b ∈ l) (e : a.key = b.key) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | hx <;> rcases List.mem_cons.mp hb with rfl | hy
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hy) h.1
    · exact absurd (e ▸ List.mem_map_of_mem hx) h.1
    · exact ih h.2 hx hy

/-- New runs are live. -/
theorem Core.fill_live (c : Core κ) : ∀ r ∈ (c.fill workers).2, r.live = true := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
  rfl

/-- Each new run is a job that waited, and no better job is left behind. -/
theorem Core.fill_first (c : Core κ) (sorted : c.queue.Pairwise (fun a b => a.le b = true)) :
    ∀ r ∈ (c.fill workers).2, r.want ∈ c.queue ∧
      ∀ w ∈ (c.fill workers).1.queue, r.want.le w = true := by
  intro r hr
  have hm := List.mem_map_of_mem (f := Run.want) hr
  rw [c.fill_want] at hm
  refine ⟨List.mem_of_mem_take hm, fun w hw => ?_⟩
  rw [← List.take_append_drop (workers - c.running.length) c.queue, List.pairwise_append] at sorted
  exact sorted.2.2 _ hm w hw

/-- The effect of a successful plan on waiting, running and started jobs. -/
theorem State.replan_spec [DecidableEq κ] (s : State κ lim workers) (wants : List (Want κ))
    (p : Plan κ lim workers) (h : s.replan wants = .ok p) :
    (∀ w ∈ p.state.queue, w ∈ wants) ∧
    (∀ w ∈ wants, w.key ∈ p.state.running.map Run.key ∨ w.key ∈ p.state.queue.map Want.key) ∧
    (∀ r ∈ p.state.running, r.live = true ↔ r.key ∈ wants.map Want.key) ∧
    (∀ r ∈ p.state.running, r.key ∈ s.running.map Run.key ∨ r.key ∈ wants.map Want.key) ∧
    (∀ r ∈ p.start, r ∈ p.state.running ∧ r.want ∈ wants ∧
      ∀ w ∈ p.state.queue, r.want.le w = true) ∧
    (∀ r ∈ s.running, ∃ q ∈ p.state.running, q.want = r.want ∧ q.ticket = r.ticket) ∧
    (p.cancel = s.running.filter fun r => r.live && !wants.any (·.key == r.key)) := by
  unfold replan at h
  split at h
  case isFalse => contradiction
  injection h with h
  subst h
  have hd := distinct_spec wants
  have sorted : (s.toCore.replan wants).queue.Pairwise (fun a b => a.le b = true) :=
    List.pairwise_mergeSort le_trans le_total _
  have first := Core.fill_first (workers := workers) _ sorted
  have live := Core.fill_live (workers := workers) (s.toCore.replan wants)
  have split : (s.toCore.replan wants).queue =
      (((s.toCore.replan wants).fill workers).2.map Run.want) ++
        ((s.toCore.replan wants).fill workers).1.queue := by
    rw [Core.fill_want]; exact (List.take_append_drop ..).symm
  have run : ((s.toCore.replan wants).fill workers).1.running =
      (s.running.map fun r => {r with live := wants.any (·.key == r.key)}) ++
        ((s.toCore.replan wants).fill workers).2 := rfl
  have want : ∀ w ∈ (s.toCore.replan wants).queue, w ∈ wants :=
    fun w hw => hd.2.1 w ((Core.mem_replan ..).mp hw).1
  refine ⟨fun w hw => want w (by rw [split]; exact List.mem_append_right _ hw), ?_, ?_, ?_, ?_, ?_,
    rfl⟩
  · intro w hw
    by_cases hr : w.key ∈ s.running.map Run.key
    · left
      obtain ⟨r, hr, e⟩ := List.mem_map.mp hr
      rw [run, List.map_append, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨_, List.mem_map_of_mem hr, e⟩)
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp (hd.2.2 w hw)
      have := (Core.mem_replan ..).mpr ⟨hv, e ▸ hr⟩
      rw [split, List.mem_append] at this
      rcases this with h | h
      · left
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        rw [run, List.map_append, List.mem_append]
        exact .inr (List.mem_map.mpr ⟨r, hr, e⟩)
      · exact .inr (List.mem_map.mpr ⟨v, h, e⟩)
  · intro r hr
    rw [run, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      simp [Run.key]
    · simp only [live r hr, true_iff]
      exact List.mem_map_of_mem (want _ (first r hr).1)
  · intro r hr
    rw [run, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact .inl (List.mem_map.mpr ⟨q, hq, rfl⟩)
    · exact .inr (List.mem_map_of_mem (want _ (first r hr).1))
  · intro r hr
    exact ⟨by rw [run]; exact List.mem_append_right _ hr, want _ (first r hr).1, (first r hr).2⟩
  · intro r hr
    refine ⟨{r with live := wants.any (·.key == r.key)}, ?_, rfl, rfl⟩
    rw [run]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

end LeanGtk.Tasks

namespace LeanGtk.TiledCanvas
open Tasks (Want Run)

/-- A rendered cell. -/
structure Resident where
  cell : Cell
  image : Image

/-- Keep a sublist within a room of bytes and a number of slots. Earlier
items go first; an item that does not fit is skipped. -/
def fitting {α : Type} (cost : α → Nat) (room slots : Nat) (xs : List α) : List α :=
  (xs.foldl (fun (acc : List α × Nat × Nat) x =>
    if cost x ≤ acc.2.1 ∧ 0 < acc.2.2 then (x :: acc.1,acc.2.1 - cost x,acc.2.2 - 1) else acc)
    ([],room,slots)).1.reverse

private theorem fitting_go {α : Type} (cost : α → Nat) (xs : List α) (acc : List α × Nat × Nat) :
    ∃ ys : List α, ys.Sublist xs ∧ (ys.map cost).sum ≤ acc.2.1 ∧ ys.length ≤ acc.2.2 ∧
      (xs.foldl (fun (acc : List α × Nat × Nat) x =>
        if cost x ≤ acc.2.1 ∧ 0 < acc.2.2 then (x :: acc.1,acc.2.1 - cost x,acc.2.2 - 1) else acc)
        acc).1 = ys.reverse ++ acc.1 := by
  induction xs generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i h
      obtain ⟨ys, a, b, c, d⟩ := ih (x :: acc.1,acc.2.1 - cost x,acc.2.2 - 1)
      refine ⟨x :: ys, a.cons_cons x, ?_, ?_, by simp [d]⟩
      · simp only [List.map_cons, List.sum_cons]; simp only at b; omega
      · simp only [List.length_cons]; simp only at c; omega
    · obtain ⟨ys, a, b, c, d⟩ := ih acc
      exact ⟨ys, a.cons x, b, c, d⟩

/-- Admission only drops items, and respects both bounds. -/
theorem fitting_spec {α : Type} (cost : α → Nat) (room slots : Nat) (xs : List α) :
    (fitting cost room slots xs).Sublist xs ∧ ((fitting cost room slots xs).map cost).sum ≤ room ∧
      (fitting cost room slots xs).length ≤ slots := by
  obtain ⟨ys, a, b, c, d⟩ := fitting_go cost xs ([],room,slots)
  have : fitting cost room slots xs = ys := by rw [fitting, d]; simp
  rw [this]; exact ⟨a, b, c⟩

/-- A duplicate-free part of a list weighs no more than the list. -/
theorem sum_le_of_subset {α : Type} [DecidableEq α] (f : α → Nat) (xs ys : List α)
    (h : xs.Nodup) (hs : xs ⊆ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ ys := hs List.mem_cons_self
    rw [List.nodup_cons] at h
    have := ih (ys.erase x) h.2 fun a ha =>
      (List.mem_erase_of_ne (fun e : a = x => h.1 (e ▸ ha))).mpr (hs (List.mem_cons_of_mem _ ha))
    have e := (((List.perm_cons_erase hx).map f).sum_nat)
    simp only [List.map_cons, List.sum_cons] at e ⊢
    omega

/-- Keep every wanted cell, then as many of the other ones as fit, most
recent first. -/
def retain (budget slots : Nat) (wanted : List Cell) (rs : List Resident) : List Resident :=
  let keep := rs.filter fun r => wanted.contains r.cell
  keep ++ fitting (fun r => r.cell.bytes) (budget - (keep.map fun r => r.cell.bytes).sum)
    (slots - keep.length) (rs.filter fun r => !wanted.contains r.cell)

/-- Retention keeps the bounds, and drops no wanted cell. -/
theorem retain_spec (budget slots : Nat) (wanted : List Cell) (rs : List Resident)
    (cost : (wanted.map Cell.bytes).sum ≤ budget) (count : wanted.length ≤ slots)
    (unique : (rs.map Resident.cell).Nodup) :
    let out := retain budget slots wanted rs
    (∀ r ∈ out, r ∈ rs) ∧ (∀ r ∈ rs, r.cell ∈ wanted → r ∈ out) ∧
    (out.map Resident.cell).Nodup ∧ (out.map fun r => r.cell.bytes).sum ≤ budget ∧
    out.length ≤ slots := by
  have hk : ((rs.filter fun r => wanted.contains r.cell).map Resident.cell).Nodup :=
    unique.sublist (List.filter_sublist.map _)
  have hsub : ((rs.filter fun r => wanted.contains r.cell).map Resident.cell) ⊆ wanted := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    simpa using (List.mem_filter.mp hr).2
  have hc := sum_le_of_subset Cell.bytes _ _ hk hsub
  have hl := hk.length_le_of_subset hsub
  obtain ⟨a, b, c⟩ := fitting_spec (fun r : Resident => r.cell.bytes)
    (budget - ((rs.filter fun r => wanted.contains r.cell).map fun r => r.cell.bytes).sum)
    (slots - (rs.filter fun r => wanted.contains r.cell).length)
    (rs.filter fun r => !wanted.contains r.cell)
  have he : ((rs.filter fun r => wanted.contains r.cell).map Resident.cell).map Cell.bytes =
      (rs.filter fun r => wanted.contains r.cell).map fun r => r.cell.bytes := by
    rw [List.map_map]; rfl
  rw [he] at hc
  rw [List.length_map] at hl
  refine ⟨fun r hr => ?_, fun r hr hw => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hr with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp (a.subset h)).1
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hr, by simpa using hw⟩)
  · simp only [retain, List.map_append, List.nodup_append]
    refine ⟨hk, (unique.sublist (List.filter_sublist.map _)).sublist (a.map _), ?_⟩
    intro x hx y hy e
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have := (List.mem_filter.mp (a.subset hr)).2
    simp [← e, hsub hx] at this
  · simp only [retain, List.map_append, List.sum_append]; omega
  · simp only [retain, List.length_append]; omega

namespace Scheduled

/-- The data of a scheduled canvas. `base` holds the committed layout and the
visible tiles; its own cache stays empty. `wanted` lists the visible cells and
then the admitted margin. `skipped` counts margin tiles that the byte budget
or the queue limit left out, and `failed` the wanted cells without a usable
answer since the last update. -/
structure Core (lim : Limits) (budget workers : Nat) where
  margin : Nat
  base : TiledCanvas.State lim budget
  wanted : List Cell
  skipped : Nat
  failed : List Cell
  resident : List Resident
  tasks : Tasks.State Cell lim workers

variable {lim : Limits} {budget workers : Nat}

/-- The visible cells, row by row. -/
def Core.visible (c : Core lim budget workers) : List Cell := c.base.tiles.map c.base.layout.cell

/-- Pixels and work that outlive a change of the viewport. -/
structure Prior (tasks : Tasks.State Cell lim workers) (resident : List Resident) : Prop where
  /-- Every image has the size of its cell. -/
  fits : ∀ r ∈ resident, r.image.w = r.cell.width ∧ r.image.h = r.cell.height
  /-- No cell is stored twice. -/
  unique : (resident.map Resident.cell).Nodup
  /-- No stored cell is being rendered. -/
  idle : ∀ r ∈ tasks.running, r.key ∉ resident.map Resident.cell

/-- What holds between any two operations. -/
structure Core.Valid (c : Core lim budget workers) : Prop extends Prior c.tasks c.resident where
  /-- The tiles are those of the committed layout. -/
  shape : c.base.layout.visible lim = .ok c.base.tiles
  /-- All visible cells are wanted. -/
  seen : ∀ x ∈ c.visible, x ∈ c.wanted
  /-- The wanted cells fit the budget together. -/
  cost : (c.wanted.map Cell.bytes).sum ≤ budget
  /-- The wanted cells respect the queue limit. -/
  count : c.wanted.length ≤ lim.eventQueue
  /-- The stored pixels fit the budget. -/
  bytes : (c.resident.map fun r => r.cell.bytes).sum ≤ budget
  /-- The stored cells respect the queue limit. -/
  entries : c.resident.length ≤ lim.eventQueue
  /-- Every wanted cell is stored, waiting, running, or reported as failed. -/
  covered : ∀ x ∈ c.wanted, x ∈ c.resident.map Resident.cell ∨
    x ∈ c.tasks.queue.map Want.key ∨ x ∈ c.tasks.running.map Run.key ∨ x ∈ c.failed
  /-- A run is live exactly while its cell is wanted. -/
  live : ∀ r ∈ c.tasks.running, r.live = true ↔ r.key ∈ c.wanted
  /-- Waiting jobs are wanted, missing, and classed by visibility. -/
  queued : ∀ w ∈ c.tasks.queue, w.key ∈ c.wanted ∧ w.key ∉ c.resident.map Resident.cell ∧
    (w.cls = .visible ↔ w.key ∈ c.visible)

end Scheduled

/-- A canvas whose jobs go through `Tasks`: visible tiles first, then `margin`
rings around them, nearest to the centre first, at most `workers` at a time. -/
structure Scheduled (lim : Limits) (budget workers : Nat) extends
    Scheduled.Core lim budget workers where
  valid : toCore.Valid

namespace Scheduled
variable {lim : Limits} {budget workers : Nat}

/-- An operation's result. Launch every job of `start`. A job of `cancel` is
not wanted any more: the host may try to stop it, and answers it either way.
`diagnostic` reports an answer with the wrong dimensions. -/
structure Step (lim : Limits) (budget workers : Nat) where
  state : Scheduled lim budget workers
  start : List Job
  cancel : List Job := []
  diagnostic : Option Error := none

/-- The job that a run performs. -/
def job (r : Run Cell) : Job := r.key.job r.ticket

/-- Wanted jobs of a viewport: visible tiles, then the margin by distance. -/
def seen (base : TiledCanvas.State lim budget) : List (Want Cell) :=
  base.tiles.map fun t => ⟨base.layout.cell t,.visible,base.layout.distance t⟩

/-- The margin candidates, nearest first, without the visible cells. -/
def ring (base : TiledCanvas.State lim budget) (around : List Tile) : List (Want Cell) :=
  let visible := base.tiles.map base.layout.cell
  ((around.map fun t => (⟨base.layout.cell t,.margin,base.layout.distance t⟩ : Want Cell)).filter
    fun w => !visible.contains w.key).mergeSort Want.le

/-- The margin that fits beside the visible tiles. -/
def extra (base : TiledCanvas.State lim budget) (around : List Tile) : List (Want Cell) :=
  let visible := base.tiles.map base.layout.cell
  fitting (fun w => w.key.bytes) (budget - (visible.map Cell.bytes).sum)
    (lim.eventQueue - visible.length) (ring base around)

/-- The data after a change of the viewport, given the new plan. -/
def Core.commit (margin : Nat) (resident : List Resident) (base : TiledCanvas.State lim budget)
    (around : List Tile) (tasks : Tasks.State Cell lim workers) : Core lim budget workers :=
  let extra := extra base around
  let wanted := base.tiles.map base.layout.cell ++ extra.map Want.key
  {margin, base, wanted, failed := [], tasks
   skipped := (ring base around).length - extra.length
   resident := retain budget lim.eventQueue wanted resident}

/-- The jobs to plan: wanted cells that are not stored. -/
def missing (resident : List Resident) (base : TiledCanvas.State lim budget)
    (around : List Tile) : List (Want Cell) :=
  (seen base ++ extra base around).filter fun w => !resident.any (·.cell == w.key)

/-- A new viewport keeps the invariant. -/
theorem commit_valid (margin : Nat) (tasks : Tasks.State Cell lim workers)
    (resident : List Resident) (prior : Prior tasks resident)
    (base : TiledCanvas.State lim budget) (around : List Tile)
    (shape : base.layout.visible lim = .ok base.tiles)
    (cost : ((base.tiles.map base.layout.cell).map Cell.bytes).sum ≤ budget)
    (count : (base.tiles.map base.layout.cell).length ≤ lim.eventQueue)
    (p : Tasks.Plan Cell lim workers)
    (hp : tasks.replan (missing resident base around) = .ok p) :
    (Core.commit margin resident base around p.state).Valid := by
  obtain ⟨q, cover, live, old, _⟩ := tasks.replan_spec _ p hp
  obtain ⟨sub, room, slots⟩ := fitting_spec (fun w : Want Cell => w.key.bytes)
    (budget - ((base.tiles.map base.layout.cell).map Cell.bytes).sum)
    (lim.eventQueue - (base.tiles.map base.layout.cell).length) (ring base around)
  have margins : ∀ w ∈ extra base around,
      w.cls = .margin ∧ w.key ∉ base.tiles.map base.layout.cell := by
    intro w hw
    have := sub.subset hw
    simp only [ring, List.mem_mergeSort, List.mem_filter] at this
    obtain ⟨hm, hn⟩ := this
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl, by simpa using hn⟩
  have wcost : ((base.tiles.map base.layout.cell ++ (extra base around).map Want.key).map
      Cell.bytes).sum ≤ budget := by
    rw [List.map_append, List.sum_append, List.map_map (l := extra base around)]
    have : ((extra base around).map (Cell.bytes ∘ Want.key)).sum ≤ _ := room
    omega
  have wcount : (base.tiles.map base.layout.cell ++ (extra base around).map Want.key).length ≤
      lim.eventQueue := by
    rw [List.length_append, List.length_map (as := extra base around)]
    have : (extra base around).length ≤ _ := slots
    omega
  obtain ⟨inside, keep, unique, bytes, entries⟩ :=
    retain_spec budget lim.eventQueue _ resident wcost wcount prior.unique
  have keys : ∀ x, x ∈ (seen base ++ extra base around).map Want.key ↔
      x ∈ base.tiles.map base.layout.cell ++ (extra base around).map Want.key := by
    intro x
    simp only [seen, List.map_append, List.map_map]
    exact Iff.rfl
  have miss : ∀ x, x ∈ (missing resident base around).map Want.key ↔
      x ∈ base.tiles.map base.layout.cell ++ (extra base around).map Want.key ∧
        x ∉ resident.map Resident.cell := by
    intro x
    rw [← keys]
    simp only [missing, List.mem_map, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    grind
  have gone : ∀ x, x ∉ resident.map Resident.cell →
      x ∉ (Core.commit margin resident base around p.state).resident.map Resident.cell := by
    intro x hx hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact hx (List.mem_map_of_mem (inside r hr))
  have new : ∀ r ∈ p.state.running, r.key ∉ resident.map Resident.cell := by
    intro r hr
    rcases old r hr with h | h
    · obtain ⟨o, ho, e⟩ := List.mem_map.mp h
      exact e ▸ prior.idle o ho
    · exact ((miss _).mp h).2
  exact {
    fits := fun r hr => prior.fits r (inside r hr)
    unique, shape, cost := wcost, count := wcount, bytes, entries
    idle := fun r hr => gone _ (new r hr)
    seen := fun x hx => List.mem_append_left _ hx
    covered := by
      intro x hx
      by_cases hr : x ∈ resident.map Resident.cell
      · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
        exact .inl (List.mem_map_of_mem (keep r hm hx))
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((miss x).mpr ⟨hx, hr⟩)
        rcases cover w hw with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
    live := by
      intro r hr
      rw [live r hr, miss]
      exact ⟨And.left, fun h => ⟨h, new r hr⟩⟩
    queued := by
      intro w hw
      have hm := q w hw
      have := (miss _).mp (List.mem_map_of_mem hm)
      refine ⟨this.1, gone _ this.2, ?_⟩
      rcases List.mem_append.mp (List.mem_filter.mp hm).1 with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact ⟨fun _ => List.mem_map_of_mem ht, fun _ => rfl⟩
      · have := margins w h
        simp only [this.1, reduceCtorEq, false_iff]
        exact this.2 }

/-- The geometry of a layout carries its own tiles. -/
theorem geometry_shape (layout : Layout) (base : TiledCanvas.State lim budget)
    (h : geometry lim budget layout = .ok base) :
    base.layout = layout.clamped ∧ base.layout.visible lim = .ok base.tiles := by
  simp only [geometry, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i hv
    injection h with h
    subst h
    exact ⟨rfl, hv⟩

/-- Commit a viewport on top of existing pixels and work. -/
def plan (margin : Nat) (tasks : Tasks.State Cell lim workers) (resident : List Resident)
    (prior : Prior tasks resident) (layout : Layout) : Result (Step lim budget workers) :=
  match hb : geometry lim budget layout with
  | .error e => .error e
  | .ok base =>
    let visible := base.tiles.map base.layout.cell
    if h : (visible.map Cell.bytes).sum ≤ budget ∧ visible.length ≤ lim.eventQueue then
      match lim.check .imageSide (visible.foldl (fun n c => max n (max c.width c.height)) 0),
          base.layout.surround lim margin with
      | .error e, _ | _, .error e => .error e
      | .ok _, .ok around =>
        match hp : tasks.replan (missing resident base around) with
        | .error e => .error e
        | .ok p => .ok {
            state := ⟨.commit margin resident base around p.state,
              commit_valid margin tasks resident prior base around (geometry_shape _ _ hb).2
                h.1 h.2 p hp⟩
            start := p.start.map job
            cancel := p.cancel.map job}
    else .error (.invalidArgument "visible page tiles exceed cache budget")

/-- Start once per viewport with a margin of whole tile rings. The budget must
hold the visible tiles; the margin uses what is left. -/
def start (lim : Limits) (budget workers : Nat) (layout : Layout) (margin : Nat := 1) :
    Result (Step lim budget workers) := do
  if workers == 0 then throw (.invalidArgument "a canvas needs a worker")
  lim.check .eventQueue workers
  plan margin (Tasks.empty Cell lim workers) [] (by constructor <;> simp [Tasks.empty]) layout

/-- Pan, zoom, turn the page, resize or change the revision. Waiting jobs that
are no longer wanted are dropped, and useless runs are returned in `cancel`.
Pixels and runs with an unchanged cell are reused. Failed tiles are retried.
On an error, for example a limit, the caller keeps the old state. -/
def update (s : Scheduled lim budget workers) (layout : Layout) :
    Result (Step lim budget workers) :=
  plan s.margin s.tasks s.resident s.valid.toPrior layout

/-- The data after run `r` ended with a usable image or without one. -/
def Core.settle (c : Core lim budget workers) (tasks : Tasks.State Cell lim workers)
    (r : Run Cell) (image : Option Image) : Core lim budget workers :=
  if r.live then
    match image with
    | some image => {c with
        tasks, resident := retain budget lim.eventQueue c.wanted (⟨r.key,image⟩ :: c.resident)}
    | none => {c with tasks, failed := r.key :: c.failed}
  else {c with tasks}

/-- The scheduler's state after a run ended. -/
def after (tasks : Tasks.State Cell lim workers) (r : Run Cell) : Tasks.State Cell lim workers :=
  ⟨(tasks.toCore.finish workers r.ticket).1, tasks.finish_valid r.ticket⟩

/-- An answer keeps the invariant. -/
theorem settle_valid (s : Scheduled lim budget workers) (r : Run Cell) (hr : r ∈ s.tasks.running)
    (image : Option Image)
    (fit : ∀ i ∈ image, i.w = r.key.width ∧ i.h = r.key.height) :
    (s.toCore.settle (after s.tasks r) r image).Valid := by
  have v := s.valid
  have hq : (after s.tasks r).queue = s.tasks.queue.drop 1 := (s.tasks.finish_queue r hr).1
  have hw : (s.tasks.toCore.finish workers r.ticket).2.map Run.want = s.tasks.queue.take 1 :=
    (s.tasks.finish_queue r hr).2
  have hrun : ∀ q, q ∈ (after s.tasks r).running ↔ (q ∈ s.tasks.running ∧ q ≠ r) ∨
      q ∈ (s.tasks.toCore.finish workers r.ticket).2 := fun q => s.tasks.finish_running r q hr
  have started : ∀ q ∈ (s.tasks.toCore.finish workers r.ticket).2,
      q.want ∈ s.tasks.queue ∧ q.live = true := fun q h =>
    ⟨List.mem_of_mem_take (hw ▸ List.mem_map_of_mem h), Tasks.Core.fill_live _ q h⟩
  have dis := List.nodup_append.mp s.tasks.valid.distinct
  have other : ∀ q ∈ (after s.tasks r).running, q.key ≠ r.key := by
    intro q h e
    rcases (hrun q).mp h with h | h
    · exact h.2 (Tasks.run_unique _ dis.1 q r h.1 hr e)
    · exact dis.2.2 _ (List.mem_map_of_mem hr) _ (List.mem_map_of_mem (started q h).1) e.symm
  have waits : ∀ w ∈ (after s.tasks r).queue, w ∈ s.tasks.queue ∧ w.key ≠ r.key := by
    intro w h
    rw [hq] at h
    have := List.mem_of_mem_drop h
    exact ⟨this, fun e => dis.2.2 _ (List.mem_map_of_mem hr) _ (List.mem_map_of_mem this) e.symm⟩
  have live : ∀ q ∈ (after s.tasks r).running, q.live = true ↔ q.key ∈ s.wanted := by
    intro q h
    rcases (hrun q).mp h with h | h
    · exact v.live q h.1
    · exact ⟨fun _ => (v.queued _ (started q h).1).1, fun _ => (started q h).2⟩
  have idle : ∀ q ∈ (after s.tasks r).running, q.key ∉ s.resident.map Resident.cell := by
    intro q h
    rcases (hrun q).mp h with h | h
    · exact v.idle q h.1
    · exact (v.queued _ (started q h).1).2.1
  have covered : ∀ x ∈ s.wanted, x ≠ r.key → x ∈ s.resident.map Resident.cell ∨
      x ∈ (after s.tasks r).queue.map Want.key ∨ x ∈ (after s.tasks r).running.map Run.key ∨
      x ∈ s.failed := by
    intro x hx hne
    rcases v.covered x hx with h | h | h | h
    · exact .inl h
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp h
      rw [← List.take_append_drop 1 s.tasks.queue, List.mem_append] at hm
      rcases hm with hm | hm
      · rw [← hw] at hm
        obtain ⟨q, hs, rfl⟩ := List.mem_map.mp hm
        exact .inr (.inr (.inl (List.mem_map.mpr ⟨q, (hrun q).mpr (.inr hs), rfl⟩)))
      · exact .inr (.inl (List.mem_map_of_mem (hq ▸ hm)))
    · obtain ⟨q, hm, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inl (List.mem_map_of_mem
        ((hrun q).mpr (.inl ⟨hm, fun e => hne (e ▸ rfl)⟩)))))
    · exact .inr (.inr (.inr h))
  unfold Core.settle
  split
  · cases image with
    | none =>
      exact {v with
        live, idle
        covered := by
          intro x hx
          by_cases e : x = r.key
          · exact .inr (.inr (.inr (e ▸ List.mem_cons_self)))
          · exact (covered x hx e).imp id (.imp id (.imp id (List.mem_cons_of_mem _)))
        queued := fun w h => v.queued w (waits w h).1}
    | some image =>
      have unique : (((⟨r.key,image⟩ : Resident) :: s.resident).map Resident.cell).Nodup := by
        rw [List.map_cons, List.nodup_cons]; exact ⟨v.idle r hr, v.unique⟩
      obtain ⟨inside, keep, unique, bytes, entries⟩ :=
        retain_spec budget lim.eventQueue _ _ v.cost v.count unique
      have gone : ∀ x, x ≠ r.key → x ∉ s.resident.map Resident.cell →
          x ∉ (retain budget lim.eventQueue s.wanted (⟨r.key,image⟩ :: s.resident)).map
            Resident.cell := by
        intro x hne hx hm
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        rcases List.mem_cons.mp (inside q hq) with rfl | h
        · exact hne rfl
        · exact hx (List.mem_map_of_mem h)
      exact {v with
        live, unique, bytes, entries
        fits := by
          intro q hq
          rcases List.mem_cons.mp (inside q hq) with rfl | h
          · exact fit image rfl
          · exact v.fits q h
        idle := fun q h => gone _ (other q h) (idle q h)
        covered := by
          intro x hx
          by_cases e : x = r.key
          · subst e
            exact .inl (List.mem_map.mpr ⟨_, keep _ List.mem_cons_self hx, rfl⟩)
          · refine (covered x hx e).imp (fun h => ?_) id
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            exact List.mem_map_of_mem (keep q (List.mem_cons_of_mem _ hq) hx)
        queued := by
          intro w h
          have := v.queued w (waits w h).1
          exact ⟨this.1, gone _ (waits w h).2 this.2.1, this.2.2⟩}
  · rename_i hl
    have dead : r.key ∉ s.wanted := fun h => hl ((v.live r hr).mpr h)
    exact {v with
      live, idle
      covered := fun x hx => covered x hx fun e => dead (e ▸ hx)
      queued := fun w h => v.queued w (waits w h).1}

/-- Discard an image whose size is not that of the cell. -/
def usable (r : Run Cell) (image : Option Image) : Option Image :=
  image.filter fun i => i.w == r.key.width && i.h == r.key.height

/-- Record the end of a job: `some` image, or `none` for a failed or revoked
one. An unknown, altered or repeated answer changes nothing. The answer of a
dead run frees its worker and is otherwise ignored. -/
def complete (s : Scheduled lim budget workers) (answer : Job) (image : Option Image) :
    Step lim budget workers :=
  match h : s.tasks.running.find? (fun r => job r == answer) with
  | none => {state := s, start := []}
  | some r =>
    { state := ⟨s.toCore.settle (after s.tasks r) r (usable r image),
        settle_valid s r (List.mem_of_find?_eq_some h) _ (by
          intro i hi
          simpa using (Option.mem_filter_iff.mp hi).2)⟩
      start := (s.tasks.toCore.finish workers r.ticket).2.map job
      diagnostic := if r.live && image.isSome && (usable r image).isNone then
        some (.invalidArgument "unexpected page tile dimensions") else none }

/-- Accept a rendered tile and hand the worker its next job. A malformed image
counts as a failure and is reported in `diagnostic`. -/
def receive (s : Scheduled lim budget workers) (answer : Job) (image : Image) :
    Step lim budget workers :=
  s.complete answer (some image)

/-- Report a failed or revoked job. Its worker goes on; the tile is retried on
the next `update` that still wants it. -/
def cancel (s : Scheduled lim budget workers) (answer : Job) : Step lim budget workers :=
  s.complete answer none

/-- The stored pixels of a cell. -/
def Core.lookup (c : Core lim budget workers) (x : Cell) : Option Image :=
  (c.resident.find? (·.cell == x)).map (·.image)

/-- Nothing that is wanted is waiting or being rendered. -/
def Core.idle (c : Core lim budget workers) : Bool :=
  c.tasks.queue.isEmpty && c.tasks.running.all (!·.live)

/-- Jobs that wait or run, dead runs included. -/
def Core.outstanding (c : Core lim budget workers) : Nat :=
  c.tasks.queue.length + c.tasks.running.length

/-- Visible tiles whose job has not started. -/
def Core.waiting (c : Core lim budget workers) : Nat :=
  c.tasks.queue.countP (·.cls == .visible)

/-- Draw exactly as `TiledCanvas.State.painter` does. Margin tiles are not
drawn. -/
def Core.painter (c : Core lim budget workers) (placeholder : Rgba) : IRect → DisplayList :=
  c.base.layout.paint (c.base.tiles.map fun t => (t,c.lookup (c.base.layout.cell t))) placeholder

end Scheduled
end LeanGtk.TiledCanvas

namespace LeanGtk

/-- Display one page viewport with scheduled background work. Use it like
`TiledCanvas`: pan the layout, then call `Scheduled.update`. Place overlays
with the canvas state in `s.base`. -/
def ScheduledCanvas {μ : Type} {lim : Limits} {budget workers : Nat}
    (s : TiledCanvas.Scheduled lim budget workers) (onPan : Point → μ)
    (placeholder : Rgba := .ofRgb 224 224 224) (label : String := "Page") : View μ :=
  TiledCanvas.surface s.base.layout (s.painter placeholder) onPan label

end LeanGtk

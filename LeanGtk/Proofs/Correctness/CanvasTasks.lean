import LeanGtk.Spec.Correctness.CanvasTasks

/-! # Proofs about background work (Plan.md §1.4 R-PDF-1/2, §4.1 S-7, §4.7 V-9/V-10,
§4.12 P-1/P-3, §8.4) -/

namespace LeanGtk.Proofs
open Tasks TiledCanvas

/-! ## Keyed jobs -/

/-- The scheduler carries its bounds, and rejects a longer plan. -/
theorem tasks_bounds : Spec.tasks_bounds := by
  intro κ _ lim workers s
  refine ⟨s.valid.runBound, s.valid.queueBound, fun wants h => ?_⟩
  simp [State.replan, Nat.not_le.mpr h]

private theorem fill_new {κ : Type} {workers : Nat} (c : Tasks.Core κ) :
    c.next ≤ (c.fill workers).1.next ∧ ∀ r ∈ (c.fill workers).2, c.next ≤ r.ticket := by
  refine ⟨Nat.le_add_right .., fun r hr => ?_⟩
  have := List.mem_map_of_mem (f := Run.ticket) hr
  rw [c.fill_ticket, List.mem_range'_1] at this
  exact this.1

/-- Tickets come from a counter, and both operations preserve distinct keys. -/
theorem tasks_distinct : Spec.tasks_distinct := by
  intro κ _ lim workers s
  refine ⟨s.valid.distinct, s.valid.tickets, s.valid.fresh, fun wants p h => ?_, fun ticket => ?_⟩
  · unfold State.replan at h
    split at h
    · injection h with h; subst h; exact fill_new (s.toCore.replan wants)
    · contradiction
  · simp only [State.finish]
    split
    · simp
    · exact fill_new {s.toCore with running := s.running.eraseP (·.ticket == ticket)}

/-- Workers take a prefix of a sorted queue. -/
theorem tasks_priority : Spec.tasks_priority := by
  intro κ _ lim workers s
  refine ⟨fun wants p h r hr => ((s.replan_spec wants p h).2.2.2.2.1 r hr).2, fun ticket => ?_⟩
  simp only [State.finish]
  split
  · simp
  · exact Core.fill_first {s.toCore with running := s.running.eraseP (·.ticket == ticket)}
      s.valid.sorted

/-- A plan replaces the queue and relabels the runs. -/
theorem tasks_cancellation : Spec.tasks_cancellation := by
  intro κ _ lim workers s wants p h
  obtain ⟨a, b, c, _, _, d, e⟩ := s.replan_spec wants p h
  refine ⟨a, b, d, c, fun r => ?_⟩
  rw [e]
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
    List.mem_map, not_exists, not_and]

private theorem completed_queue {κ : Type} {lim : Limits} {workers n : Nat}
    {s t : Tasks.State κ lim workers} {started : List (Run κ)}
    (h : Spec.TasksCompleted n s started t) : t.queue = s.queue.drop n := by
  induction h with
  | still => simp
  | @next n s started t r result u more prev running done ih =>
    rw [t.finish_eq r running] at done
    injection done with _ done
    injection done with hu hm
    rw [← hu]
    exact (t.finish_queue r running).1.trans (by rw [ih, List.drop_drop])

/-- Each completion moves the head of the queue to the freed worker. -/
theorem tasks_progress : Spec.tasks_progress := by
  intro κ lim workers n s t started h
  refine ⟨?_, completed_queue h, ?_, t.valid.busy⟩ <;> induction h with
  | still s => simp
  | @next n s started t r result u more prev running done ih => ?_
  all_goals
    rw [t.finish_eq r running] at done
    injection done with _ done
    injection done with hu hm
    have fq := t.finish_queue r running
  · rw [List.map_append, ih, ← hm, fq.2, completed_queue prev, List.take_add]
  · have hl : (t.running.eraseP (·.ticket == r.ticket)).length = t.running.length - 1 :=
      List.length_eraseP_of_mem running (by simp)
    have hp := List.length_pos_of_mem running
    have h1 := congrArg List.length fq.1
    have h2 := congrArg List.length fq.2
    simp only [List.length_map, List.length_take, List.length_drop] at h1 h2
    have h3 : u.running.length = (t.running.eraseP (·.ticket == r.ticket)).length +
        (t.toCore.finish workers r.ticket).2.length := by
      rw [← hu]; exact List.length_append
    have h4 : u.queue.length = (t.toCore.finish workers r.ticket).1.queue.length := by rw [← hu]
    omega

/-! ## Page tiles -/

variable {lim : Limits} {budget workers : Nat}

private theorem ticket_unique (s : Scheduled lim budget workers) (r q : Run Cell)
    (hr : r ∈ s.tasks.running) (hq : q ∈ s.tasks.running)
    (e : Scheduled.job r = Scheduled.job q) : r = q := by
  have t : r.ticket = q.ticket := congrArg (·.request.serial) e
  have a := s.tasks.find_ticket r hr
  rw [t, s.tasks.find_ticket q hq] at a
  injection a with a
  exact a.symm

private theorem find_run (s : Scheduled lim budget workers) (r : Run Cell)
    (hr : r ∈ s.tasks.running) :
    s.tasks.running.find? (fun q => Scheduled.job q == Scheduled.job r) = some r := by
  cases h : s.tasks.running.find? (fun q => Scheduled.job q == Scheduled.job r) with
  | none => simpa using List.find?_eq_none.mp h r hr
  | some q =>
    rw [ticket_unique s q r (List.mem_of_find?_eq_some h) hr (eq_of_beq (List.find?_some (p := fun q => Scheduled.job q == Scheduled.job r) h))]

/-- What an answer to an unknown job does. -/
private theorem complete_none (s : Scheduled lim budget workers) (j : Job) (image : Option Image)
    (h : ∀ r ∈ s.tasks.running, Scheduled.job r ≠ j) :
    s.complete j image = {state := s, start := []} := by
  unfold Scheduled.complete
  split
  · rfl
  · rename_i r hr
    exact absurd (eq_of_beq (List.find?_some (p := fun q => Scheduled.job q == j) hr))
      (h r (List.mem_of_find?_eq_some hr))

/-- What an answer to a running job does. -/
private theorem complete_run (s : Scheduled lim budget workers) (r : Run Cell)
    (hr : r ∈ s.tasks.running) (image : Option Image) :
    (s.complete (Scheduled.job r) image).state.toCore =
        s.toCore.settle (Scheduled.after s.tasks r) r (Scheduled.usable r image) ∧
      (s.complete (Scheduled.job r) image).start =
        (s.tasks.toCore.finish workers r.ticket).2.map Scheduled.job := by
  unfold Scheduled.complete
  split
  · rename_i h; rw [find_run s r hr] at h; contradiction
  · rename_i q h
    rw [find_run s r hr] at h
    injection h with h
    subst h
    exact ⟨rfl, rfl⟩

private theorem settle_fields (c : Scheduled.Core lim budget workers)
    (tasks : Tasks.State Cell lim workers) (r : Run Cell) (image : Option Image) :
    (c.settle tasks r image).tasks = tasks ∧ (c.settle tasks r image).base = c.base ∧
      (c.settle tasks r image).wanted = c.wanted := by
  unfold Scheduled.Core.settle
  split
  · cases image <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- A successful change of the viewport, taken apart. -/
private theorem plan_spec {margin : Nat} {tasks : Tasks.State Cell lim workers}
    {resident : List Resident} {prior : Scheduled.Prior tasks resident} {layout : TiledCanvas.Layout}
    {step : Scheduled.Step lim budget workers}
    (h : Scheduled.plan margin tasks resident prior layout = .ok step) :
    ∃ base around p, geometry lim budget layout = .ok base ∧
      tasks.replan (Scheduled.missing resident base around) = .ok p ∧
      step.state.toCore = .commit margin resident base around p.state ∧
      step.start = p.start.map Scheduled.job := by
  unfold Scheduled.plan at h
  split at h
  · contradiction
  · rename_i base hb
    dsimp only at h
    split at h
    · split at h
      · contradiction
      · contradiction
      · split at h
        · contradiction
        · rename_i around _ _ p hp
          injection h with h
          subst h
          exact ⟨base, _, p, hb, hp, rfl, rfl⟩
    · contradiction

private theorem start_plan {layout : TiledCanvas.Layout} {margin : Nat}
    {step : Scheduled.Step lim budget workers}
    (h : Scheduled.start lim budget workers layout margin = .ok step) :
    ∃ prior, Scheduled.plan margin (Tasks.empty Cell lim workers) [] prior layout = .ok step := by
  unfold Scheduled.start at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ⟨_, h⟩

/-- A started run is running, and its job waited or was planned as such. -/
private theorem visible_first_of (s : Scheduled lim budget workers) (start : List (Run Cell))
    (mem : ∀ q ∈ start, q ∈ s.tasks.running ∧ (q.want.cls = .visible ↔ q.key ∈ s.visible) ∧
      ∀ w ∈ s.tasks.queue, q.want.le w = true)
    (r : Run Cell) (hr : r ∈ s.tasks.running) (hs : Scheduled.job r ∈ start.map Scheduled.job)
    (hv : r.key ∉ s.visible) (c : Cell) (hc : c ∈ s.visible) :
    c ∉ s.tasks.queue.map Want.key ∧ (c ∈ s.resident.map Resident.cell ∨
      c ∈ s.tasks.running.map Run.key ∨ c ∈ s.failed) := by
  obtain ⟨q, hq, e⟩ := List.mem_map.mp hs
  obtain ⟨hm, hcls, first⟩ := mem q hq
  have := ticket_unique s q r hm hr e
  subst this
  have out : c ∉ s.tasks.queue.map Want.key := by
    intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    have a := (s.valid.queued w hw).2.2.mpr hc
    have b := first w hw
    have d := mt hcls.mp hv
    simp only [Want.le, a, Class.rank, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at b
    cases hcl : q.want.cls <;> simp_all
  refine ⟨out, ?_⟩
  rcases s.valid.covered c (s.valid.seen c hc) with h | h | h | h
  · exact .inl h
  · exact absurd h out
  · exact .inr (.inl h)
  · exact .inr (.inr h)

private theorem missing_class {resident : List Resident} {base : TiledCanvas.State lim budget}
    {around : List Tile} (w : Want Cell) (h : w ∈ Scheduled.missing resident base around) :
    w.cls = .visible ↔ w.key ∈ base.tiles.map base.layout.cell := by
  rcases List.mem_append.mp (List.mem_filter.mp h).1 with h | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact ⟨fun _ => List.mem_map_of_mem ht, fun _ => rfl⟩
  · have := (fitting_spec ..).1.subset h
    simp only [Scheduled.ring, List.mem_mergeSort, List.mem_filter] at this
    obtain ⟨hm, hn⟩ := this
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
    simp only [reduceCtorEq, false_iff]
    simpa using hn

/-- The queue is sorted by class, and class follows visibility. -/
theorem canvas_tasks_visible_first : Spec.canvas_tasks_visible_first := by
  intro lim budget workers s step h
  have planned : ∀ {margin tasks resident prior layout},
      Scheduled.plan margin tasks resident prior layout = .ok step →
      ∀ r ∈ step.state.tasks.running, Scheduled.job r ∈ step.start →
        r.key ∉ step.state.visible → ∀ c ∈ step.state.visible,
          c ∉ step.state.tasks.queue.map Want.key ∧
          (c ∈ step.state.resident.map Resident.cell ∨
            c ∈ step.state.tasks.running.map Run.key ∨ c ∈ step.state.failed) := by
    intro margin tasks resident prior layout h r hr hs
    obtain ⟨base, around, p, _, hp, hc, hst⟩ := plan_spec h
    rw [hst] at hs
    refine visible_first_of step.state p.start (fun q hq => ?_) r hr hs
    have := (tasks.replan_spec _ p hp).2.2.2.2.1 q hq
    rw [hc]
    exact ⟨this.1, missing_class _ this.2.1, this.2.2⟩
  rcases h with ⟨layout, margin, h⟩ | ⟨layout, h⟩ | ⟨j, image, rfl⟩
  · obtain ⟨prior, h⟩ := start_plan h
    exact planned h
  · exact planned h
  · by_cases hj : ∃ q ∈ s.tasks.running, Scheduled.job q = j
    · obtain ⟨q, hq, rfl⟩ := hj
      obtain ⟨hc, hs⟩ := complete_run s q hq image
      obtain ⟨ht, hb, _⟩ := settle_fields s.toCore (Scheduled.after s.tasks q) q
        (Scheduled.usable q image)
      intro r hr hm
      rw [hs] at hm
      refine visible_first_of _ _ (fun x hx => ?_) r hr hm
      have first := Tasks.Core.fill_first
        {s.tasks.toCore with running := s.tasks.running.eraseP (·.ticket == q.ticket)}
        s.tasks.valid.sorted x hx
      have hv : (s.complete (Scheduled.job q) image).state.visible = s.visible := by
        rw [hc]; simp only [Scheduled.Core.visible, hb]
      rw [hv]
      rw [hc, ht]
      exact ⟨List.mem_append_right _ hx, (s.valid.queued _ first.1).2.2, first.2⟩
    · rw [complete_none s j image fun r hr e => hj ⟨r, hr, e⟩]
      intro r _ hm
      simp at hm

private theorem drop_visible (q : List (Want Cell)) (h : q.Pairwise (fun a b => a.le b = true)) :
    (q.drop 1).countP (·.cls == .visible) = q.countP (·.cls == .visible) - 1 := by
  cases q with
  | nil => rfl
  | cons x xs =>
    simp only [List.drop_one, List.tail_cons, List.countP_cons]
    by_cases hx : x.cls = .visible
    · simp [hx]
    · have : xs.countP (·.cls == .visible) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := (List.pairwise_cons.mp h).1 w hw
        simp only [Want.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at this
        cases h1 : x.cls <;> cases h2 : w.cls <;> simp_all [Class.rank]
      simp [this, hx]

private theorem reply_step (s : Scheduled lim budget workers) (r : Run Cell)
    (hr : r ∈ s.tasks.running) (image : Option Image) :
    let t := (s.complete (Scheduled.job r) image).state
    t.base = s.base ∧ t.waiting = s.waiting - 1 ∧ t.outstanding + 1 = s.outstanding ∧
      t.wanted = s.wanted := by
  obtain ⟨hc, _⟩ := complete_run s r hr image
  obtain ⟨ht, hb, hw⟩ := settle_fields s.toCore (Scheduled.after s.tasks r) r
    (Scheduled.usable r image)
  have hq : (Scheduled.after s.tasks r).queue = s.tasks.queue.drop 1 :=
    (s.tasks.finish_queue r hr).1
  have prog := (tasks_progress s.tasks (Scheduled.after s.tasks r) _
    (.next (.still _) hr (s.tasks.finish_eq r hr))).2.2.1
  refine ⟨by rw [hc, hb], ?_, ?_, by rw [hc, hw]⟩
  · rw [hc]
    simp only [Scheduled.Core.waiting, ht, hq]
    exact drop_visible _ s.tasks.valid.sorted
  · rw [hc]
    simp only [Scheduled.Core.outstanding, ht]
    omega

/-- Visible jobs are a prefix of the queue and each completion takes one. -/
theorem canvas_tasks_started : Spec.canvas_tasks_started := by
  intro lim budget workers n s t h
  have main : t.waiting = s.waiting - n ∧ t.base = s.base := by
    induction h with
    | still => simp
    | next prev running _ ih =>
      obtain ⟨a, b, _⟩ := reply_step _ _ running _
      exact ⟨by rw [b, ih.1]; omega, a.trans ih.2⟩
  refine ⟨?_, main.1, main.2, fun hn c hc hq => ?_⟩
  · have nd : ((s.tasks.queue.filter (·.cls == .visible)).map Want.key).Nodup :=
      (List.nodup_append.mp s.tasks.valid.distinct).2.1.sublist (List.filter_sublist.map _)
    have sub : (s.tasks.queue.filter (·.cls == .visible)).map Want.key ⊆ s.visible := by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hw, hv⟩ := List.mem_filter.mp hw
      exact (s.valid.queued w hw).2.2.mp (eq_of_beq hv)
    have := nd.length_le_of_subset sub
    simpa [Scheduled.Core.waiting, List.countP_eq_length_filter, Scheduled.Core.visible] using this
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    have hv := (t.valid.queued w hw).2.2.mpr hc
    have : 0 < t.waiting := List.countP_pos_iff.mpr ⟨w, hw, by simp [hv]⟩
    omega

private theorem lookup_some (c : Scheduled.Core lim budget workers) (x : Cell)
    (h : x ∈ c.resident.map Resident.cell) :
    ∃ r ∈ c.resident, r.cell = x ∧ c.lookup x = some r.image := by
  cases hf : c.resident.find? (·.cell == x) with
  | none =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    simpa using List.find?_eq_none.mp hf r hr
  | some r =>
    exact ⟨r, List.mem_of_find?_eq_some hf,
      eq_of_beq (List.find?_some (p := fun r : Resident => r.cell == x) hf),
      by simp [Scheduled.Core.lookup, hf]⟩

/-- An idle canvas without failures has every wanted cell. -/
private theorem idle_stored (s : Scheduled lim budget workers) (hi : s.idle = true)
    (hf : s.failed = []) (x : Cell) (hx : x ∈ s.wanted) : x ∈ s.resident.map Resident.cell := by
  simp only [Scheduled.Core.idle, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    Bool.not_eq_true'] at hi
  rcases s.valid.covered x hx with h | h | h | h
  · exact h
  · simp [hi.1] at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have := (s.valid.live r hr).mpr hx
    rw [hi.2 r hr] at this
    contradiction
  · simp [hf] at h

/-- Count the completions down to an empty scheduler. -/
theorem canvas_tasks_received : Spec.canvas_tasks_received := by
  intro lim budget workers s
  refine ⟨?_, ?_, ?_⟩
  · have nd := (List.nodup_append.mp s.tasks.valid.distinct).2.1
    have sub : s.tasks.queue.map Want.key ⊆ s.wanted := by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      exact (s.valid.queued w hw).1
    have := nd.length_le_of_subset sub
    rw [List.length_map] at this
    exact Nat.add_le_add this s.tasks.valid.runBound
  · intro layout step h
    obtain ⟨_, _, _, _, _, hc, _⟩ := plan_spec h
    rw [hc]; rfl
  · intro f n t sized pos nofail h
    have main : t.outstanding + n = s.outstanding ∧ t.failed = [] := by
      induction h with
      | still => exact ⟨rfl, nofail⟩
      | @next n s t r image prev running ok ih =>
        obtain ⟨a, b⟩ := ih nofail
        obtain ⟨_, _, c, _⟩ := reply_step t r running image
        refine ⟨by omega, ?_⟩
        rw [(complete_run t r running image).1, ok]
        have hu : Scheduled.usable r (some (f.answer (Scheduled.job r))) =
            some (f.answer (Scheduled.job r)) := by
          simp [Scheduled.usable, Spec.TileRenderer.answer, Scheduled.job, Cell.job,
            (sized ..).1, (sized ..).2]
        rw [hu]
        unfold Scheduled.Core.settle
        split <;> exact b
    refine ⟨by omega, by omega, fun hn hr => ?_, fun hn => ?_⟩
    · have hq : t.tasks.queue ≠ [] := by
        intro hq
        have := main.1
        simp only [Scheduled.Core.outstanding, hq, hr, List.length_nil] at this hn
        omega
      have := t.tasks.valid.busy hq
      rw [hr, List.length_nil] at this
      omega
    · have zero : t.tasks.queue.length + t.tasks.running.length = 0 := by
        have := main.1
        simp only [Scheduled.Core.outstanding] at this hn
        omega
      have hq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right zero)
      have hr := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left zero)
      have hi : t.idle = true := by simp [Scheduled.Core.idle, hq, hr]
      refine ⟨hi, fun c hc => ?_⟩
      obtain ⟨_, _, _, e⟩ := lookup_some t.toCore c
        (idle_stored t hi main.2 c (t.valid.seen c hc))
      simp [e]

/-- The head of the queue is visible as long as any waiting job is. -/
theorem canvas_tasks_moving : Spec.canvas_tasks_moving := by
  intro lim budget workers s h
  obtain ⟨v, hv, hvis⟩ := List.countP_pos_iff.mp h
  have ne : s.tasks.queue ≠ [] := List.ne_nil_of_mem hv
  refine ⟨s.tasks.valid.busy ne, fun r hr image => ?_⟩
  obtain ⟨hc, hs⟩ := complete_run s r hr image
  obtain ⟨ht, hb, _⟩ := settle_fields s.toCore (Scheduled.after s.tasks r) r
    (Scheduled.usable r image)
  have hw := (s.tasks.finish_queue r hr).2
  cases hq : s.tasks.queue with
  | nil => exact absurd hq ne
  | cons w ws =>
    rw [hq] at hw
    simp only [List.take_succ_cons, List.take_zero] at hw
    obtain ⟨q, hql, hqw⟩ := List.map_eq_singleton_iff.mp hw
    have hwm : w ∈ s.tasks.queue := hq ▸ List.mem_cons_self
    have cls : w.cls = .visible := by
      have sorted := s.tasks.valid.sorted
      rw [hq] at sorted hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact eq_of_beq hvis
      · have := (List.pairwise_cons.mp sorted).1 v hv
        have hvis := eq_of_beq hvis
        simp only [Want.le, hvis, Class.rank, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at this
        cases hcl : w.cls <;> simp_all
    refine ⟨q, ?_, by rw [hs, hql]; rfl, ?_⟩
    · rw [hc, ht]
      exact List.mem_append_right _ (by
        change q ∈ (s.tasks.toCore.finish workers r.ticket).2
        rw [hql]; exact List.mem_singleton_self q)
    · rw [hc]
      simp only [Scheduled.Core.visible, hb]
      have := (s.valid.queued w hwm).2.2.mp cls
      rw [← hqw] at this
      exact this

/-- Dead runs only return their worker. -/
theorem canvas_tasks_stale : Spec.canvas_tasks_stale := by
  intro lim budget workers s j image
  refine ⟨fun h => ?_, fun h => by rw [complete_none s j image h]; exact ⟨rfl, rfl⟩⟩
  by_cases hj : ∃ q ∈ s.tasks.running, Scheduled.job q = j
  · obtain ⟨q, hq, rfl⟩ := hj
    have dead := h q hq rfl
    have e : (s.complete (Scheduled.job q) image).state.toCore =
        {s.toCore with tasks := Scheduled.after s.tasks q} := by
      rw [(complete_run s q hq image).1]
      simp [Scheduled.Core.settle, dead]
    rw [e]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [complete_none s j image fun r hr e => hj ⟨r, hr, e⟩]
    exact ⟨rfl, fun _ => rfl⟩

/-- Pixel sizes follow from the cells, whose bytes the invariant bounds. -/
theorem canvas_tasks_bounds : Spec.canvas_tasks_bounds := by
  intro lim budget workers s
  have v := s.valid
  have e : (s.resident.map fun r => r.image.bytes.size) = s.resident.map fun r => r.cell.bytes := by
    refine List.map_congr_left fun r hr => ?_
    rw [r.image.size_eq, (v.fits r hr).1, (v.fits r hr).2]
    rfl
  refine ⟨e ▸ v.bytes, v.entries, s.tasks.valid.queueBound, s.tasks.valid.runBound, ?_⟩
  rw [List.nodup_append]
  refine ⟨v.unique, s.tasks.valid.distinct, ?_⟩
  intro a ha b hb e
  subst e
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact v.idle r hr ha
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact (v.queued w hw).2.1 ha

/-- Retention keeps all wanted cells, which fit the budget together. -/
theorem canvas_tasks_retained : Spec.canvas_tasks_retained := by
  intro lim budget workers s
  have v := s.valid
  have keep : ∀ r ∈ s.tasks.running, ∀ image : Image, ∀ x ∈ (⟨r.key,image⟩ :: s.resident),
      x.cell ∈ s.wanted →
      x ∈ retain budget lim.eventQueue s.wanted (⟨r.key,image⟩ :: s.resident) := by
    intro r hr image x hx hw
    refine (retain_spec budget lim.eventQueue _ _ v.cost v.count ?_).2.1 x hx hw
    rw [List.map_cons, List.nodup_cons]
    exact ⟨v.idle r hr, v.unique⟩
  refine ⟨fun j image x hx hw => ?_, fun layout step h x hx hw => ?_, fun r hr live image w h => ?_⟩
  · by_cases hj : ∃ q ∈ s.tasks.running, Scheduled.job q = j
    · obtain ⟨q, hq, rfl⟩ := hj
      rw [(complete_run s q hq image).1]
      unfold Scheduled.Core.settle
      split
      · split
        · exact keep q hq _ x (List.mem_cons_of_mem _ hx) hw
        · exact hx
      · exact hx
    · rw [complete_none s j image fun r hr e => hj ⟨r, hr, e⟩]
      exact hx
  · obtain ⟨base, around, p, _, _, hc, _⟩ := plan_spec h
    have sv := step.state.valid
    have cost := sv.cost
    have count := sv.count
    rw [hc] at hw cost count ⊢
    exact (retain_spec budget lim.eventQueue _ _ cost count v.unique).2.1 x hx hw
  · have hu : Scheduled.usable r (some image) = some image := by simp [Scheduled.usable, w, h]
    rw [Scheduled.receive, (complete_run s r hr (some image)).1, hu]
    simp only [Scheduled.Core.settle, live, ↓reduceIte]
    exact keep r hr image _ List.mem_cons_self ((v.live r hr).mp live)

/-! ## The unscheduled canvas

`TiledCanvas.plan` and `TileCache.retain` are private to their modules. Two
local macros name them, so that the 0.9 modules need no new public name. -/

local macro "unfold_plan" h:ident : tactic => do
  let plan := Lean.mkIdent (((((((Lean.Name.mkSimple "_private").str "LeanGtk").str "Widgets").str
    "TiledCanvas").num 0) ++ `LeanGtk.TiledCanvas.plan))
  `(tactic| unfold $plan at $h:ident)

local macro "old_retain" : term => return ⟨(Lean.mkIdent
  ((((((Lean.Name.mkSimple "_private").str "LeanGtk").str "Widgets").str "TileCache").num 0) ++
    `LeanGtk.TileCache.retain)).raw⟩

local macro "old_plan" : term => return ⟨(Lean.mkIdent
  ((((((Lean.Name.mkSimple "_private").str "LeanGtk").str "Widgets").str "TiledCanvas").num 0) ++
    `LeanGtk.TiledCanvas.plan)).raw⟩

/-- The 0.9 cache's eviction pass, with its limits explicit. -/
private abbrev evict (lim : Limits) (budget : Nat) (rest rev : List TileCache.Entry)
    (used count : Nat) (hu : TileCache.bytes rev = used) (hn : rev.length = count)
    (hb : used ≤ budget) (hc : count ≤ lim.eventQueue) :
    {xs : List TileCache.Entry // TileCache.bytes xs ≤ budget ∧ xs.length ≤ lim.eventQueue} :=
  old_retain rest rev used count hu hn hb hc

private theorem evict_mem (rest rev : List TileCache.Entry) (used count : Nat)
    (hu : TileCache.bytes rev = used) (hn : rev.length = count) (hb : used ≤ budget)
    (hc : count ≤ lim.eventQueue) :
    ∀ e ∈ (evict lim budget rest rev used count hu hn hb hc).val, e ∈ rest ∨ e ∈ rev := by
  induction rest generalizing rev used count with
  | nil => intro e h; exact .inr (List.mem_reverse.mp h)
  | cons x xs ih =>
    intro e h
    by_cases hx : x.image.bytes.size + used ≤ budget ∧ count + 1 ≤ lim.eventQueue
    · have : evict lim budget (x :: xs) rev used count hu hn hb hc =
          evict lim budget xs (x :: rev) (x.image.bytes.size + used)
            (count + 1) (by rw [← hu]; simp [TileCache.bytes]) (by simp [hn]) hx.1 hx.2 :=
        dite_eq_left hx
      rw [this] at h
      rcases ih _ _ _ _ _ _ _ e h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · have : (evict lim budget (x :: xs) rev used count hu hn hb hc).val = rev.reverse :=
        congrArg Subtype.val (dite_eq_right hx)
      rw [this] at h
      exact .inr (List.mem_reverse.mp h)

private theorem cache_receive_mem (c d : TileCache.State lim budget) (r : TileCache.Request)
    (image : Image) (h : c.receive r image = .ok d) :
    ∀ e ∈ d.entries, e ∈ c.entries ∨ e = ⟨r,image⟩ := by
  unfold TileCache.State.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · injection h with h; subst h; exact fun e h => .inl h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · injection h with h
        subst h
        intro e he
        rcases evict_mem _ _ _ _ _ _ _ _ e he with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact .inr h
          · exact .inl h
        · simp at h

/-- A tile of the unscheduled canvas is asked for, or stored in its size. -/
private def Held (c : TileCache.State lim budget) (t : Tile) : Prop :=
  (∃ r ∈ c.pending, r.key = t.key) ∨
    ∃ e, c.entries.find? (·.request.key == t.key) = some e ∧
      e.request.width = t.width ∧ e.request.height = t.height

private theorem cache_request (c d : TileCache.State lim budget) (t : Tile)
    (o : Option TileCache.Request) (h : c.request t.key t.width t.height = .ok (d,o)) :
    d.entries = c.entries ∧ (∀ r ∈ c.pending, r ∈ d.pending) ∧ Held d t := by
  unfold TileCache.State.request at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | skip
  · rename_i r hr hd
    injection h with h
    injection h with h
    subst h
    refine ⟨rfl, fun _ h => h, ?_⟩
    cases he : c.entries.find? (·.request.key == t.key) with
    | some e =>
      rw [he] at hr
      simp only [Option.map_some, Option.orElse_eq_orElse, Option.orElse_some,
        Option.some.injEq] at hr
      subst hr
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hd
      exact .inr ⟨e, he, hd.1, hd.2⟩
    | none =>
      rw [he] at hr
      simp only [Option.map_none, Option.orElse_eq_orElse, Option.orElse_none] at hr
      exact .inl ⟨r, List.mem_of_find?_eq_some hr,
        eq_of_beq (List.find?_some (p := fun r : TileCache.Request => r.key == t.key) hr)⟩
  · injection h with h
    injection h with h
    subst h
    exact ⟨rfl, fun _ h => List.mem_cons_of_mem _ h, .inl ⟨_, List.mem_cons_self, rfl⟩⟩

/-- An invariant over the processed prefix of a loop that never stops early. -/
private theorem forIn_prefix {α β : Type} (I : List α → β → Prop) (f : α → β → Result (ForInStep β))
    (step : ∀ done a b r, I done b → f a b = .ok r → ∃ c, r = .yield c ∧ I (done ++ [a]) c)
    (xs done : List α) (b out : β) (h : I done b) (e : forIn xs b f = .ok out) :
    I (done ++ xs) out := by
  induction xs generalizing done b with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure] at e
    injection e with e
    subst e
    simpa using h
  | cons x xs ih =>
    rw [List.forIn_cons] at e
    simp only [bind, Except.bind] at e
    split at e
    · contradiction
    · rename_i r hr
      obtain ⟨c, rfl, hc⟩ := step done x b r h hr
      have := ih (done ++ [x]) c hc e
      simpa using this

private theorem old_plan_spec (cache : TileCache.State lim budget) (layout : TiledCanvas.Layout)
    (s : TiledCanvas.State lim budget) (jobs : List Job)
    (h : old_plan cache layout = .ok (s,jobs)) :
    s.layout = layout.clamped ∧ s.layout.visible lim = .ok s.tiles ∧
      s.cache.entries = cache.entries ∧ ∀ t ∈ s.tiles, Held s.cache t := by
  unfold_plan h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  · rename_i tiles hv
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i c1 h1
        split at h
        · contradiction
        · rename_i c2 h2
          injection h with h
          injection h with h
          subst h
          have e1 : c1.entries = cache.entries := by
            refine forIn_prefix (fun _ (c : TileCache.State lim budget) =>
              c.entries = cache.entries) _ ?_ _ [] _ _ rfl h1
            intro _ a b r hb hr
            split at hr <;> (injection hr with hr; subst hr; exact ⟨_, rfl, hb⟩)
          have e2 := forIn_prefix (fun done (c : TileCache.State lim budget × List Job) =>
              c.1.entries = cache.entries ∧ ∀ t ∈ done, Held c.1 t) _ ?_ _ [] _ _
              ⟨e1, by simp⟩ h2
          · exact ⟨rfl, hv, e2⟩
          · intro done a b r hb hr
            split at hr
            · contradiction
            · rename_i v hq
              obtain ⟨en, pe, he⟩ := cache_request b.1 v.1 a v.2 hq
              have next : v.1.entries = cache.entries ∧ ∀ t ∈ done ++ [a], Held v.1 t := by
                refine ⟨en.trans hb.1, fun t ht => ?_⟩
                rcases List.mem_append.mp ht with ht | ht
                · rcases hb.2 t ht with ⟨r, hr, e⟩ | ⟨e, h, k⟩
                  · exact .inl ⟨r, pe r hr, e⟩
                  · exact .inr ⟨e, en ▸ h, k⟩
                · rw [List.mem_singleton.mp ht]; exact he
              split at hr <;> (injection hr with hr; subst hr; exact ⟨_, rfl, next⟩)

/-- What a history of the unscheduled canvas guarantees. -/
private structure Direct (f : Spec.TileRenderer) (s : TiledCanvas.State lim budget) : Prop where
  shape : s.layout.visible lim = .ok s.tiles
  images : ∀ e ∈ s.cache.entries, e.image =
    f e.request.key e.request.width e.request.height s.layout.density s.layout.revision
  held : ∀ t ∈ s.tiles, Held s.cache t

private theorem direct_history (f : Spec.TileRenderer) (s : TiledCanvas.State lim budget)
    (h : Spec.DirectCanvas f s) : Direct f s := by
  induction h with
  | start ok =>
    obtain ⟨_, b, c, d⟩ := old_plan_spec _ _ _ _ ok
    exact ⟨b, by rw [c]; simp [TileCache.empty], d⟩
  | @update s layout t jobs prev ok ih =>
    obtain ⟨a, b, c, d⟩ := old_plan_spec _ _ _ _ ok
    refine ⟨b, ?_, d⟩
    rw [c, a]
    split
    · simp [TileCache.State.invalidate, TileCache.empty]
    · rename_i hr
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hr
      obtain ⟨⟨⟨⟨_, _⟩, hv⟩, hz⟩, hs⟩ := hr
      intro e he
      rw [ih.images e he]
      simp only [Layout.density, hv, hz, hs]
      rfl
  | @receive s job t jobs prev ok ih =>
    unfold TiledCanvas.State.receive at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · injection ok with ok; injection ok with ok; subst ok; exact ih
    · rename_i hj
      split at ok
      · contradiction
      · rename_i c hc
        obtain ⟨a, b, e, d⟩ := old_plan_spec _ _ _ _ ok
        refine ⟨b, ?_, d⟩
        rw [e, a]
        intro x hx
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hj
        rcases cache_receive_mem _ _ _ _ hc x hx with h | rfl
        · exact ih.images x h
        · change f _ _ _ job.density job.revision = _
          rw [hj.1.1, hj.1.2]; rfl

/-- All stored images of a scheduled history come from the renderer. -/
private theorem scheduled_history (f : Spec.TileRenderer) (s : Scheduled lim budget workers)
    (h : Spec.ScheduledHistory f s) : ∀ r ∈ s.resident,
      r.image = f r.cell.key r.cell.width r.cell.height r.cell.density r.cell.revision := by
  have answer : ∀ (s : Scheduled lim budget workers) (job : Job) (image : Option Image),
      (∀ i ∈ image, i = f.answer job) →
      (∀ r ∈ s.resident, r.image =
        f r.cell.key r.cell.width r.cell.height r.cell.density r.cell.revision) →
      ∀ r ∈ (s.complete job image).state.resident, r.image =
        f r.cell.key r.cell.width r.cell.height r.cell.density r.cell.revision := by
    intro s job image hi ih
    by_cases hj : ∃ q ∈ s.tasks.running, Scheduled.job q = job
    · obtain ⟨q, hq, rfl⟩ := hj
      rw [(complete_run s q hq image).1]
      unfold Scheduled.Core.settle
      split
      · split
        · rename_i i hu
          have hi := hi i (Option.mem_filter_iff.mp hu).1
          intro r hr
          have unique : (((⟨q.key,i⟩ : Resident) :: s.resident).map Resident.cell).Nodup := by
            rw [List.map_cons, List.nodup_cons]; exact ⟨s.valid.idle q hq, s.valid.unique⟩
          rcases List.mem_cons.mp ((retain_spec budget lim.eventQueue _ _ s.valid.cost
            s.valid.count unique).1 r hr) with rfl | h
          · exact hi
          · exact ih r h
        · exact ih
      · exact ih
    · rw [complete_none s job image fun r hr e => hj ⟨r, hr, e⟩]
      exact ih
  have commit : ∀ {margin tasks resident prior layout} {step : Scheduled.Step lim budget workers},
      Scheduled.plan margin tasks resident prior layout = .ok step →
      ∀ r ∈ step.state.resident, r ∈ resident := by
    intro margin tasks resident prior layout step h
    obtain ⟨_, _, _, _, _, hc, _⟩ := plan_spec h
    have cost := step.state.valid.cost
    have count := step.state.valid.count
    rw [hc] at cost count ⊢
    exact (retain_spec budget lim.eventQueue _ _ cost count prior.unique).1
  induction h with
  | start ok =>
    obtain ⟨prior, h⟩ := start_plan ok
    intro r hr
    exact absurd (commit h r hr) (by simp)
  | update prev ok ih => exact fun r hr => ih r (commit ok r hr)
  | receive job prev ih => exact answer _ job _ (by simp) ih
  | cancel job prev ih => exact answer _ job _ (by simp) ih

/-- Both canvases hold the renderer's image for every tile of the same layout. -/
theorem canvas_tasks_same_pixels : Spec.canvas_tasks_same_pixels := by
  intro lim budget budget' workers f s t hs ht hl hp hi hf placeholder
  have d := direct_history f s hs
  have g := scheduled_history f t ht
  have tiles : s.tiles = t.base.tiles := by
    have a := d.shape
    rw [hl, t.valid.shape] at a
    injection a with a
    exact a.symm
  unfold TiledCanvas.State.painter Scheduled.Core.painter
  rw [hl, tiles]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  congr 1
  rcases d.held x (tiles ▸ hx) with ⟨r, hr, _⟩ | ⟨e, he, hw, hh⟩
  · simp [hp] at hr
  · have key : e.request.key = x.key := eq_of_beq (List.find?_some
      (p := fun e : TileCache.Entry => e.request.key == x.key) he)
    have ie := d.images e (List.mem_of_find?_eq_some he)
    obtain ⟨r, hr, hc, hk⟩ := lookup_some t.toCore (t.base.layout.cell x)
      (idle_stored t hi hf _ (t.valid.seen _ (List.mem_map_of_mem hx)))
    have ir := g r hr
    rw [hk, TileCache.State.lookup, he, ir, hc, Option.map_some, ie, key, hw, hh, hl]
    rfl

end LeanGtk.Proofs

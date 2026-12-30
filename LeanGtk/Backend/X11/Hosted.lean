import LeanGtk.App.ScopedPresented
import LeanGtk.Backend.X11.Scoped

/-! # The options of the host on an X11 connection (Plan.md §4.7 S-7, §4.8 H-8)

The driver gives the options once, with its configuration. They name the protected targets. Here is the proof
that the application of a connection has exactly these options, from its launch and through every step. -/

namespace LeanGtk.X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim} {host : Host.Config μ lim}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- The application of the connection, if there is one, and all its windows have the options `host`. -/
def Hosted (host : Host.Config μ lim) (s : State σ μ ε ρ lim) : Prop :=
  ∀ m, s.runtime = some m → m.state.cfg.host = host ∧
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → w.cfg.host = host

namespace Hosted

/-- What each step keeps: the connection has the options, and so has its application. -/
private def Stays (host : Host.Config μ lim) (s : State σ μ ε ρ lim) : Prop :=
  s.cfg.host = host ∧ ∀ m, s.runtime = some m → m.state.cfg.host = host

open Windows.History (Run Entry)
open Windows.Restricted.Scoped (Trail)
open Installation (Launching Recorded)

/-- Work that starts no application keeps the options if the machine keeps them. -/
private theorem Stays.kept (h : Stays host s) (fixed : t.cfg.host = s.cfg.host)
    (live : ∀ n, t.runtime = some n → ∃ m, s.runtime = some m ∧ n.state.cfg.host = m.state.cfg.host) :
    Stays host t :=
  ⟨fixed.trans h.1,fun n now => let ⟨m,was,same⟩ := live n now; same.trans (h.2 m was)⟩

private theorem Stays.iterated (h : Stays host b.1)
    (launch : ∀ settings m out, b.1.bindings.2.2.1 settings = .ok (m,out) → m.state.cfg.host = settings.host)
    (same : ∀ m n, b.1.runtime = some m → r.value.1.runtime = some n → n.state.cfg.host = m.state.cfg.host)
    (ok : iteration b = .ok r) : Stays host r.value.1 := by
  by_cases kind : Launching b.1
  · obtain ⟨_,_,_,wire,session,_⟩ := Installation.launch_ready kind
    obtain ⟨settings,m,out,next,config,call,done,rfl⟩ := Installation.launch_ok kind session ok
    refine ⟨(iteration_host ok).trans h.1,fun n now => ?_⟩
    have stored := (Installation.commit done).runtime
    cases Option.some.inj (stored.symm.trans now)
    have given := (launch _ _ _ call).trans ((Installation.negotiated_host config).trans h.1)
    unfold Installation.retained
    split <;> exact given
  · refine h.kept (iteration_host ok) fun n now => ?_
    cases was : b.1.runtime with
    | none => rw [(Installation.nonlaunch kind ok).1.mpr was] at now; cases now
    | some m => exact ⟨m,rfl,same m n was now⟩

private theorem window_host {host : Host.Config μ lim} {m : Windows.Machine σ μ ε ρ lim}
    (all : ∀ o, ∃ a, Windows.History.Monitored host m o a) (o : WindowRoster.Owner) (w : Windows.WindowState μ lim)
    (stored : m.state.windows[o]? = some w) : w.cfg.host = host := by
  obtain ⟨_,_,h⟩ := all o
  rw [stored] at h
  exact h.2.2.2.1

private theorem run_host {profile p cfg mode serialize} {m : Windows.Machine σ μ ε ρ lim} {entries}
    (run : Run (ρ := ρ) profile p cfg mode serialize m entries) : m.state.cfg.host = cfg.host :=
  (run.monitored ⟨.main,0⟩).choose_spec.2.1

private theorem trail_host {profile p rc config mode} {m : Windows.Machine σ μ ε ρ lim} {entries}
    (run : Trail (ρ := ρ) profile p rc config mode m entries) : m.state.cfg.host = rc.host :=
  let ⟨_,_,_,_,h,_⟩ := run.seen ⟨.main,0⟩; h.1

private theorem grows {P : Entry σ μ ε ρ lim → Prop} {xs ys : List (Entry σ μ ε ρ lim)}
    (h : ∃ e, xs.head? = some e ∧ P e) : ∃ e, (xs ++ ys).head? = some e ∧ P e :=
  let ⟨e,first,good⟩ := h; ⟨e,by rw [List.head?_append,first]; rfl,good⟩

/-- The first entry of a history already has the options. -/
private theorem run_first {profile p cfg mode serialize} {m : Windows.Machine σ μ ε ρ lim} {entries}
    (run : Run (ρ := ρ) profile p cfg mode serialize m entries) :
    ∃ e, entries.head? = some e ∧ e.result.state.cfg.host = cfg.host := by
  induction run with
  | start ok => exact ⟨_,rfl,run_host (.start ok)⟩
  | step _ _ ih | resume _ _ ih | host _ _ ih | rejected _ _ ih => exact grows ih

private theorem trail_first {profile p rc config mode} {m : Windows.Machine σ μ ε ρ lim} {entries}
    (run : Trail (ρ := ρ) profile p rc config mode m entries) :
    ∃ e, entries.head? = some e ∧ e.result.state.cfg.host = rc.host := by
  induction run with
  | start ok => exact ⟨_,rfl,trail_host (.start ok)⟩
  | step _ _ ih | resume _ _ ih | interrupt _ _ ih => exact grows ih
  | host _ _ _ _ ih => exact ih

private theorem one {xs ys : List (Entry σ μ ε ρ lim)} {a c : Host.Config μ lim}
    (before : ∃ e, xs.head? = some e ∧ e.result.state.cfg.host = a)
    (after : ∃ e, (xs ++ ys).head? = some e ∧ e.result.state.cfg.host = c) : c = a := by
  obtain ⟨e,first,rfl⟩ := before
  obtain ⟨_,again,rfl⟩ := after
  rw [List.head?_append,first] at again
  cases again
  rfl

/-- What each step keeps holds at the end of a loop. -/
private theorem through {P : State σ μ ε ρ lim → Prop}
    (step : ∀ (b : Batch σ μ ε ρ lim) r, P b.1 → iteration b = .ok r → P r.value.1) {n : Nat}
    {xs : List (Edge σ μ ε ρ lim)} {last : Batch σ μ ε ρ lim} (run : Iterations n b xs last) (h : P b.1) :
    P last.1 := by
  induction run with
  | empty => exact h
  | stop ok => exact step _ _ h ok
  | more ok _ ih => exact ih (step _ _ h ok)

/-! ### Without a scope -/

section Ordinary

variable {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}

private abbrev Past (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (host : Host.Config μ lim) (s : State σ μ ε ρ lim) : Prop :=
  Stays host s ∧ Callbacks profile p mode s ∧ ∃ settings entries, Recorded profile p mode settings s.runtime entries

private theorem recorded_same {x y : Option (Windows.Machine σ μ ε ρ lim)} {a c entries more}
    (before : Recorded profile p mode a x entries) (after : Recorded profile p mode c y (entries ++ more))
    (m n) (was : x = some m) (now : y = some n) : n.state.cfg.host = m.state.cfg.host := by
  subst was now
  cases before with
  | running first => cases after with
    | running last => rw [run_host first,run_host last]; exact one (run_first first) (run_first last)

private theorem past_iterated (h : Past profile p mode host b.1) (ok : iteration b = .ok r) :
    Past profile p mode host r.value.1 := by
  obtain ⟨hosted,callbacks,settings,entries,prior⟩ := h
  obtain ⟨next,after,suffix,_,_,recorded,_⟩ := Iteration.multi_iteration_history callbacks prior ok
  refine ⟨hosted.iterated (fun settings m out call => ?_) (recorded_same prior recorded) ok,next,_,_,recorded⟩
  rw [callbacks.launch] at call
  exact run_host (.start call)

private theorem past_admitted {i : Input μ ρ} (h : Past profile p mode host s) (ok : Admitted s i t) :
    Past profile p mode host t := by
  obtain ⟨hosted,callbacks,settings,entries,prior⟩ := h
  obtain ⟨_,recorded⟩ := Admission.multi_admission_history ok prior
  rw [Iteration.input_append] at recorded
  refine ⟨hosted.kept (admitted_host ok) fun n now => ?_,callbacks.admitted ok,_,_,recorded⟩
  cases was : s.runtime with
  | none => rw [(Installation.admission_presence ok).mpr was] at now; cases now
  | some m => exact ⟨m,rfl,recorded_same prior recorded m n was now⟩

private theorem past_before {i : Input μ ρ} (h : Past profile p mode host s) (run : Before s i b) :
    Past profile p mode host b.1 := by
  induction run with
  | start got => exact past_admitted h got
  | more _ call ih => exact past_iterated ih call

private theorem past_turns {reports : List (Windows.Output μ ε)} (h : Past profile p mode host s)
    (run : Turns s reports t) : Past profile p mode host t := by
  induction run with
  | refl => exact h
  | step _ ok ih =>
    obtain ⟨hosted,callbacks,settings,entries,prior⟩ := ih
    obtain ⟨_,_,_,turn⟩ := Iteration.multi_step_history callbacks prior ok
    refine ⟨?_,turn.callbacks,_,_,turn.history⟩
    obtain ⟨a,last,_,_,steps,acc,done,_⟩ := turn.loop
    have end_ : Past profile p mode host last.1 :=
      through (fun _ _ => past_iterated) steps (past_admitted ⟨hosted,callbacks,_,_,prior⟩ acc.admitted)
    exact end_.1.kept (Iteration.complete_host done) fun n now =>
      ⟨n,by rw [← (Installation.complete_presence done).1]; exact now,rfl⟩

private theorem past_hosted (h : Past profile p mode host s) : Hosted host s := by
  intro m now
  obtain ⟨hosted,_,settings,entries,prior⟩ := h
  have given := hosted.2 m now
  rw [now] at prior
  cases prior with
  | running run =>
    rw [run_host run] at given
    subst given
    exact ⟨run_host run,window_host fun o => let ⟨a,_,h⟩ := run.monitored o; ⟨a,h⟩⟩

/-- After any turns from a real start, and at each point of the next one, the application has the options that
the driver gave. -/
theorem ordinary {cfg : Backend.Config μ lim} {now : Instant} {ime : Bool} {out : Output μ ε}
    {reports : List (Windows.Output μ ε)} (start : Discovering profile p cfg mode now ime s out)
    (run : Turns s reports t) :
    Hosted cfg.host t ∧ ∀ i b, Before t i b → Hosted cfg.host b.1 := by
  have first : Past profile p mode cfg.host s :=
    ⟨⟨by rw [start.config],fun _ eq => nomatch start.runtime.symm.trans eq⟩,start.callbacks,none,[],
      by rw [start.runtime]; exact .empty⟩
  exact ⟨past_hosted (past_turns first run),fun _ _ at_ => past_hosted (past_before (past_turns first run) at_)⟩

end Ordinary

/-! ### With a grant for each transfer -/

section Scope
open ScopedSlot (Launch Tied)
open ScopedTrail (Kept)

variable {k : Launch σ μ ε ρ}

private abbrev Live (k : Launch σ μ ε ρ) (host : Host.Config μ lim) (s : State σ μ ε ρ lim) : Prop :=
  Stays host s ∧ (∃ log, Tied k s log) ∧ ∃ entries, Kept k s entries

private theorem kept_same {entries more} (before : Kept k s entries) (after : Kept k t (entries ++ more))
    (m n) (was : s.runtime = some m) (now : t.runtime = some n) : n.state.cfg.host = m.state.cfg.host := by
  obtain ⟨_,first,_⟩ := before.ran m was
  obtain ⟨_,last,_⟩ := after.ran n now
  rw [trail_host first,trail_host last]
  exact one (trail_first first) (trail_first last)

private theorem live_iterated (h : Live k host b.1) (ok : iteration b = .ok r) : Live k host r.value.1 := by
  obtain ⟨hosted,⟨_,tied⟩,_,kept⟩ := h
  obtain ⟨more,next,_⟩ := ScopedTrail.iterated tied kept ok
  obtain ⟨log,again,_⟩ := ScopedSlot.grows tied ok
  refine ⟨hosted.iterated (fun settings m out call => ?_) (kept_same kept next) ok,⟨log,again⟩,_,next⟩
  have bound := kept.bindings
  unfold ScopedSlot.Bound at bound
  rw [bound] at call
  exact trail_host (.start call)

private theorem live_admitted {i : Input μ ρ} (h : Live k host s) (ok : Admitted s i t) : Live k host t := by
  obtain ⟨hosted,⟨_,tied⟩,entries,kept⟩ := h
  have next := ScopedTrail.admitted kept ok
  refine ⟨hosted.kept (admitted_host ok) fun n now => ?_,⟨_,ScopedSlot.admitted tied ok⟩,_,next⟩
  cases was : s.runtime with
  | none => rw [(Installation.admission_presence ok).mpr was] at now; cases now
  | some m => exact ⟨m,rfl,kept_same (more := []) kept (by rwa [List.append_nil]) m n was now⟩

private theorem live_turns {reports : List (Windows.Output μ ε)} (h : Live k host s)
    (run : Turns s reports t) : Live k host t := by
  induction run with
  | refl => exact h
  | step _ ok ih =>
    obtain ⟨⟨_,tied⟩,⟨_,kept⟩⟩ := ih.2
    obtain ⟨_,next,_⟩ := ScopedTrail.stepped tied kept ok
    obtain ⟨log,again,_⟩ := ScopedSlot.stepped tied ok
    refine ⟨?_,⟨log,again⟩,_,next⟩
    obtain ⟨_,trace⟩ := step_trace ok
    obtain ⟨_,a,got,last,steps,done⟩ := trace
    have start := live_admitted ih got
    have end_ : Live k host last.1 :=
      through (fun _ _ => live_iterated) steps start
    exact end_.1.kept (Iteration.complete_host done) fun n now =>
      ⟨n,by rw [← (Installation.complete_presence done).1]; exact now,rfl⟩

private theorem live_hosted (h : Live k host s) : Hosted host s := by
  intro m now
  obtain ⟨hosted,_,_,kept⟩ := h
  have given := hosted.2 m now
  obtain ⟨_,run,_⟩ := kept.ran m now
  rw [trail_host run] at given
  subst given
  exact ⟨trail_host run,window_host fun o => let ⟨a,_,_,_,h,_⟩ := run.seen o; ⟨a,h⟩⟩

/-- The same for the default restricted launch. -/
theorem restricted {cfg : Backend.Config μ lim} {name data : ByteArray} {now : Instant}
    {first : State σ μ ε ρ lim} {out : Output μ ε} {shared paced latched : Bool}
    {reports : List (Windows.Output μ ε)}
    (ok : startScoped k.profile k.config k.program cfg name data k.mode now = .ok (first,out))
    (run : Turns (((first.share shared).pace paced).latch latched) reports t) :
    Hosted cfg.host t ∧ ∀ i b, Before t i b → Hosted cfg.host b.1 := by
  obtain ⟨start,_,_,_,empty⟩ := ScopedSlot.started ok shared paced latched
  have given : (((first.share shared).pace paced).latch latched).cfg.host = cfg.host := by
    simp only [startScoped,Multi.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i got
    repeat' split at got
    all_goals first | contradiction | (cases got; cases ok; rfl)
  have fresh : Live k cfg.host (((first.share shared).pace paced).latch latched) :=
    ⟨⟨given,fun _ eq => nomatch empty.symm.trans eq⟩,⟨_,start⟩,[],
      .fresh start.bindings empty (ScopedSlot.started_deaf ok shared paced latched)⟩
  have live := live_turns fresh run
  refine ⟨live_hosted live,fun i b at_ => ?_⟩
  have all : Live k cfg.host b.1 := by
    induction at_ with
    | start got => exact live_admitted live got
    | more _ call ih => exact live_iterated ih call
  exact live_hosted all

end Scope

end Hosted
end LeanGtk.X11.Multi

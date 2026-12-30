import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Wayland.HoldHistory
import LeanGtk.Backend.Authentication.Desk

/-! # A program beside the authentication service (Plan.md §4.11 C-1, C-5, §4.9 X-6, review/PLAN.md §5c)

One program in its window on Wayland, the rule about its keys (`Authentication.Hold`), and the connection to the service
(`Authentication.Desk`), as the driver joins them. The runtime, the rule and the connection are those that run. The bytes of the
display server, the queue and the socket are not in it: an event here is what comes out of the decoder. `recorded` says that
the backend does nothing else in any of its runs.

The connection reaches the program in one place, `Event.fetch`: an outcome for a request. What the service sends is
in `Event.service`, and no text of it has a way to the program. -/

namespace LeanGtk.Wayland.AuthSession
open LeanGtk.Authentication LeanGtk.Wayland.Backend LeanGtk.Wayland.Backend.History

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What the backend keeps beside the runtime and the keys. -/
abbrev Saved (lim : Limits) := Option (Snapshot.Context lim × Presentation.Target) × Option SecureAction.Arrival

/-- The program in its window, the keys that it may get, and the connection to the service. -/
structure State (σ μ ε : Type) (lim : Limits) where
  runtime : Runtime.State σ μ lim
  last : HostOutput μ ε
  /-- The geometry to go back to, and what the stamps of the display say: `Backend.History.kept`. -/
  saved : Saved lim
  keys : Hold
  desk : Desk lim

/-- An input before `Hold` has seen it. The events of one frame of the pointer come together. -/
inductive Feed (μ ρ : Type) where
  | input (stage : Stage μ) (i : HostInput μ ρ)
  /-- What the backend itself says about the window: a new size, or the loss of the connection. -/
  | notice (stage : Stage μ) (w : WindowEvent)
  | pointer (raw : List RawEvent)

/-- What happens, in the order of the driver. -/
inductive Event (μ ρ : Type) where
  /-- An input of the program: key, pointer, focus, clock, clipboard, task, other effect. `time` is that at which the driver
  hands on the requests of this turn. -/
  | turn (feed : Feed μ ρ) (time : Instant)
  /-- Nothing that arrived is left unread. -/
  | rest (now : Instant)
  /-- The key that is held repeats. If `Hold` keeps that away, the program gets no turn for it, and the quiet time starts anew.
  If not, the program gets it in a `turn` of its own. -/
  | echo (now : Instant) (e : RawEvent)
  /-- Anything at the connection to the service: bytes, its beginning, its end, an error, a wake-up; or the driver's
  reading of the window. -/
  | service (input : Desk.Input)
  /-- The driver takes the oldest outcome, if there is one, and gives it to the program. -/
  | fetch (time : Instant)

/-- `Hold` decides what the runtime gets. A key that is kept away becomes an empty input. -/
def filter (rt : Runtime.State σ μ lim) (saved : Saved lim) (keys : Hold) : Feed μ ρ → Hold × Budget μ ρ
  | .input stage i => ((offer lim keys rt.host.clock.now i).1,.input stage (offer lim keys rt.host.clock.now i).2)
  | .notice stage w => (keys,.input stage (.native (.window w)))
  | .pointer raw =>
    let seen := keys.seen lim rt.host.clock.now raw
    (keys.events lim rt.host.clock.now raw,.pointer (Runtime.Native.late rt saved.2 seen) seen)

/-- What is kept for this budget, as `Budget.Saves` says. -/
def save (rt : Runtime.State σ μ lim) (saved : Saved lim) : Budget μ ρ → Saved lim
  | .input (.resize _) _ => (some (rt.cfg.context,rt.cfg.target),saved.2)
  | .input _ _ => saved
  | .pointer _ raw => (saved.1,SecureAction.hearAll lim rt.host.clock.now raw saved.2)

/-- The requests among the effects of a turn go to the service. -/
def ask (door : Door ε ρ) (time : Instant) (desk : Desk lim) (host : HostOutput μ ε) : Desk lim :=
  host.records.foldl (fun d r => match r.request with
    | .app id e => match door.effect e with
      | some request => d.step door.config (.step time (.adapter (.effect window id request)))
      | none => d
    | _ => d) desk

/-- After a turn. A question keeps keys away from now on, before the service can see it. -/
def hand (door : Door ε ρ) (time : Instant) (saved : Saved lim) (keys : Hold) (desk : Desk lim)
    (result : Runtime.State σ μ lim × HostOutput μ ε) : State σ μ ε lim :=
  let back := Runtime.Native.restore saved.1 result.1 result.2
  {runtime := back.1,last := result.2,saved := (back.2,saved.2)
   keys := keys.asked (questions door.asks result.2.records) result.1.host.clock.now
   desk := ask door time desk result.2}

/-- One turn of the program. -/
def take (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) (feed : Feed μ ρ)
    (time : Instant) : State σ μ ε lim :=
  let next := filter s.runtime s.saved s.keys feed
  hand door time (save s.runtime s.saved next.2) next.1 s.desk (next.2.run mode p s.runtime s.last)

/-- What the application observes of a turn: its whole state, and all that comes out of it. -/
abbrev Seen (σ μ ε : Type) (lim : Limits) := Runtime.State σ μ lim × HostOutput μ ε

/-- One step, and what the application observes in it. Only a turn of the program can be observed. -/
def step (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) :
    Event μ ρ → State σ μ ε lim × List (Seen σ μ ε lim)
  | .turn feed time => let t := take door mode p s feed time; (t,[(t.runtime,t.last)])
  | .rest now => ({s with keys := s.keys.rest lim now},[])
  | .echo now e => ({s with keys := (s.keys.withheld lim now (some e)).getD s.keys},[])
  | .service i => ({s with desk := s.desk.step door.config i},[])
  | .fetch time => match s.desk.next with
    | none => (s,[])
    | some (out,desk) =>
      let t := take door mode p {s with desk} (.input .direct (.effectDone out.effect (door.reply out))) time
      (t,[(t.runtime,t.last)])

/-- Where these events lead. -/
def run (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) (es : List (Event μ ρ)) :
    State σ μ ε lim := es.foldl (fun s e => (step door mode p s e).1) s

/-- All that the application observes, turn by turn. Only for statements: no program keeps such a list. -/
noncomputable def observed (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) :
    List (Event μ ρ) → List (Seen σ μ ε lim)
  | [] => []
  | e :: es => (step door mode p s e).2 ++ observed door mode p (step door mode p s e).1 es

/-- The launch. `held`: an earlier run in this process ended while keys were kept away. -/
def start (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (held : Bool)
    (time : Instant) : State σ μ ε lim :=
  hand door time (none,none) (.start held) .initial (Runtime.startWith mode p cfg)

/-- A key or a text that `Hold` keeps away now. -/
def Kept (s : State σ μ ε lim) (e : RawEvent) : Prop :=
  Hold.typed e = true ∧ (s.keys.event lim s.runtime.host.clock.now e).2 = false

/-- The request that the oldest outcome is for, and that outcome. -/
def State.outcome (s : State σ μ ε lim) : Option (EffectId × Outcome) :=
  s.desk.next.map fun x => (x.1.effect,x.1.outcome)

/-- **Two sessions with the same public schedule**, whose users type different credentials into the prompt of the
service. -/
inductive Together (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) :
    State σ μ ε lim → State σ μ ε lim → List (Event μ ρ) → List (Event μ ρ) → Prop where
  | done {s t} : Together door mode p s t [] []
  /-- The service may do anything in the first run, and nothing in the second. -/
  | left {s t i es fs} : Together door mode p (step door mode p s (.service i)).1 t es fs →
      Together door mode p s t (.service i :: es) fs
  /-- And the other way round. -/
  | right {s t i es fs} : Together door mode p s (step door mode p t (.service i)).1 es fs →
      Together door mode p s t es (.service i :: fs)
  /-- The approved outcome is the same, for the same request, or there is none in both. -/
  | fetch {s t time es fs} : s.outcome = t.outcome →
      Together door mode p (step door mode p s (.fetch time)).1 (step door mode p t (.fetch time)).1 es fs →
      Together door mode p s t (.fetch time :: es) (.fetch time :: fs)
  /-- What is typed for the prompt and comes to the window may be another key, or another text. -/
  | leaked {s t a b stage time es fs} : Kept s a → Kept t b → Hold.SameKind a b →
      Together door mode p (step door mode p s (.turn (.input stage (.native a)) time)).1
        (step door mode p t (.turn (.input stage (.native b)) time)).1 es fs →
      Together door mode p s t (.turn (.input stage (.native a)) time :: es) (.turn (.input stage (.native b)) time :: fs)
  /-- The modifiers that are down for it may be others, in any event of the pointer or the wheel. -/
  | modifiers {s t raw other time es fs} : Hold.Veiled lim s.runtime.host.clock.now s.keys raw other →
      Together door mode p (step door mode p s (.turn (.pointer raw) time)).1
        (step door mode p t (.turn (.pointer other) time)).1 es fs →
      Together door mode p s t (.turn (.pointer raw) time :: es) (.turn (.pointer other) time :: fs)
  /-- The same for an event that comes alone: the release of a key that the program had got. -/
  | release {s t a b stage time es fs} : s.keys.holding = true → Hold.plain a = Hold.plain b →
      Together door mode p (step door mode p s (.turn (.input stage (.native a)) time)).1
        (step door mode p t (.turn (.input stage (.native b)) time)).1 es fs →
      Together door mode p s t (.turn (.input stage (.native a)) time :: es) (.turn (.input stage (.native b)) time :: fs)
  /-- Every other input is the same in both. -/
  | turn {s t feed time es fs} :
      Together door mode p (step door mode p s (.turn feed time)).1 (step door mode p t (.turn feed time)).1 es fs →
      Together door mode p s t (.turn feed time :: es) (.turn feed time :: fs)
  /-- And so is the time at which nothing is left to read. -/
  | rest {s t now es fs} :
      Together door mode p (step door mode p s (.rest now)).1 (step door mode p t (.rest now)).1 es fs →
      Together door mode p s t (.rest now :: es) (.rest now :: fs)
  /-- Another key may repeat if both are kept away. -/
  | echo {s t now a b es fs} : a = b ∨ (s.keys.event lim now a).2 = false ∧ (t.keys.event lim now b).2 = false ∧ Hold.SameKind a b →
      Together door mode p (step door mode p s (.echo now a)).1 (step door mode p t (.echo now b)).1 es fs →
      Together door mode p s t (.echo now a :: es) (.echo now b :: fs)

/-- Equal but for the connection to the service. -/
def Alike (s t : State σ μ ε lim) : Prop :=
  s.runtime = t.runtime ∧ s.last = t.last ∧ s.saved = t.saved ∧ s.keys = t.keys

variable {door : Door ε ρ} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {s t : State σ μ ε lim}

/-- A turn reads nothing of the connection. -/
private theorem take_alike (h : Alike s t) {a b : Feed μ ρ}
    (same : filter s.runtime s.saved s.keys a = filter s.runtime s.saved s.keys b) (time : Instant) :
    Alike (take door mode p s a time) (take door mode p t b time) := by
  obtain ⟨rt,last,saved,keys⟩ := h
  unfold take hand
  rw [← rt,← last,← saved,← keys,same]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem Alike.seen (h : Alike s t) : [(s.runtime,s.last)] = [(t.runtime,t.last)] := by rw [h.1,h.2.1]

/-- The application observes the same in both. -/
theorem Together.observed {es fs : List (Event μ ρ)} (h : Together door mode p s t es fs) (same : Alike s t) :
    observed door mode p s es = observed door mode p t fs ∧ Alike (run door mode p s es) (run door mode p t fs) := by
  have turn {s t : State σ μ ε lim} (same : Alike s t) {a b : Feed μ ρ} {time : Instant} {es fs : List (Event μ ρ)}
      (eq : filter s.runtime s.saved s.keys a = filter s.runtime s.saved s.keys b)
      (ih : Alike (step door mode p s (.turn a time)).1 (step door mode p t (.turn b time)).1 →
        AuthSession.observed door mode p (step door mode p s (.turn a time)).1 es =
          AuthSession.observed door mode p (step door mode p t (.turn b time)).1 fs ∧
        Alike (run door mode p (step door mode p s (.turn a time)).1 es)
          (run door mode p (step door mode p t (.turn b time)).1 fs)) :
      AuthSession.observed door mode p s (.turn a time :: es) = AuthSession.observed door mode p t (.turn b time :: fs) ∧
        Alike (run door mode p s (.turn a time :: es)) (run door mode p t (.turn b time :: fs)) := by
    have next : Alike (step door mode p s (.turn a time)).1 (step door mode p t (.turn b time)).1 := take_alike same eq time
    obtain ⟨one,two⟩ := ih next
    refine ⟨?_,two⟩
    unfold AuthSession.observed
    rw [one]
    exact congrArg (· ++ _) next.seen
  induction h with
  | done => exact ⟨rfl,same⟩
  | left _ ih | right _ ih => exact ih same
  | @fetch s t time es fs eq _ ih =>
    unfold State.outcome at eq
    unfold AuthSession.observed run
    simp only [List.foldl_cons]
    simp only [step] at ih ⊢
    cases a : s.desk.next with
    | none =>
      rw [a] at eq
      cases b : t.desk.next with
      | none => simp only [a,b] at ih ⊢; exact ih same
      | some y => rw [b] at eq; cases eq
    | some x =>
      rw [a] at eq
      cases b : t.desk.next with
      | none => rw [b] at eq; cases eq
      | some y =>
        rw [b] at eq
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
        simp only [a,b,Door.reply] at ih ⊢
        rw [← eq.1,← eq.2] at ih ⊢
        have next : Alike (take door mode p {s with desk := x.2} (.input .direct (.effectDone x.1.effect (door.outcome x.1.outcome))) time)
            (take door mode p {t with desk := y.2} (.input .direct (.effectDone x.1.effect (door.outcome x.1.outcome))) time) :=
          take_alike (s := {s with desk := x.2}) (t := {t with desk := y.2}) same rfl time
        obtain ⟨one,two⟩ := ih next
        exact ⟨by rw [one,next.seen],two⟩
  | leaked a b kind _ ih =>
    refine turn same ?_ ih
    obtain ⟨_,b⟩ := b
    rw [← same.1,← same.2.2.2] at b
    simp only [filter,offer]
    rw [Hold.event_kept kind a.2 b,b]
    rfl
  | modifiers veiled _ ih =>
    refine turn same ?_ ih
    obtain ⟨one,two⟩ := Hold.seen_veiled veiled
    simp only [filter]
    rw [one,two]
  | release busy eq _ ih =>
    refine turn same ?_ ih
    simp only [filter,offer]
    rw [Hold.event_plain lim busy _ eq,Hold.shown_plain busy eq]
  | turn _ ih => exact turn same rfl ih
  | rest _ ih =>
    exact ih ⟨same.1,same.2.1,same.2.2.1,congrArg (Hold.rest lim · _) same.2.2.2⟩
  | echo kind _ ih =>
    refine ih ⟨same.1,same.2.1,same.2.2.1,?_⟩
    simp only [step]
    rw [← same.2.2.2] at kind ⊢
    rcases kind with rfl | ⟨a,b,kind⟩
    · rfl
    · simp only [Hold.withheld]
      rw [Hold.event_kept kind a b]

/-- While keys are kept away every press and every text is one that `Together.leaked` may change. -/
theorem kept_typed (busy : s.keys.holding = true) {e : RawEvent} (key : Hold.typed e = true)
    (down : ∀ k, e = .key k → k.down = true) : Kept s e := by
  refine ⟨key,?_⟩
  cases pass : (s.keys.event lim s.runtime.host.clock.now e).2 with
  | false => rfl
  | true =>
    obtain ⟨k,rfl,up,_⟩ := Hold.pass_holding busy key pass
    rw [down k rfl] at up
    cases up

/-! ## The runs of the backend -/

/-- Everything of this model but the connection to the service is that of the backend. -/
structure Joined (s : State σ μ ε lim) (rt : Runtime.State σ μ lim) (last : HostOutput μ ε)
    (kept : Backend.History.Kept lim) : Prop where
  runtime : s.runtime = rt
  last : s.last = last
  keeps : (s.saved.1,s.saved.2,s.keys) = kept

private theorem observed_append (xs ys : List (Event μ ρ)) : ∀ s : State σ μ ε lim,
    observed door mode p s (xs ++ ys) = observed door mode p s xs ++ observed door mode p (run door mode p s xs) ys := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => intro s; simp only [List.cons_append,observed]; rw [ih,List.append_assoc]; rfl

private theorem run_append (xs ys : List (Event μ ρ)) (s : State σ μ ε lim) :
    run door mode p s (xs ++ ys) = run door mode p (run door mode p s xs) ys := List.foldl_append

/-- The part of a call that only looks at the clock. -/
private def quiets (b : Backend.State σ μ ε ρ lim) : Call μ ρ → List (Event μ ρ)
  | .repeated now => .rest (b.time now) :: ((b.echo now).map (.echo (b.time now))).toList
  | _ => []

private theorem quiets_silent (b : Backend.State σ μ ε ρ lim) (call : Call μ ρ) (s : State σ μ ε lim) :
    observed door mode p s (quiets b call) = [] := by
  cases call with
  | repeated now => simp only [quiets]; cases b.echo now <;> rfl
  | _ => rfl

private theorem Joined.quiet {b : Backend.State σ μ ε ρ lim} {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
    (h : Joined s rt last (kept b)) (call : Call μ ρ) :
    Joined (run door mode p s (quiets b call)) rt last (kept (call.rested b)) := by
  cases call with
  | repeated now =>
    have eq := h.keeps
    simp only [kept,Prod.mk.injEq] at eq
    simp only [quiets,Call.rested,kept,State.quieted]
    cases b.echo now with
    | none => exact ⟨h.runtime,h.last,by rw [← eq.1,← eq.2.1,← eq.2.2]; rfl⟩
    | some e => exact ⟨h.runtime,h.last,by rw [← eq.1,← eq.2.1,← eq.2.2]; rfl⟩
  | _ => exact h

/-- Every selected budget is one that the filter makes. -/
private theorem filtered {b : Budget μ ρ} {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
    {before now : Backend.History.Kept lim} (saves : b.Saves rt last before now) :
    ∃ feed : Feed μ ρ, filter rt (before.1,before.2.1) before.2.2 feed = (now.2.2,b) ∧
      save rt (before.1,before.2.1) b = (now.1,now.2.1) := by
  have input {stage : Stage μ} {i : HostInput μ ρ} (h : Filtered lim before.2.2 rt.host.clock.now i now.2.2) :
      ∃ feed : Feed μ ρ, filter rt (before.1,before.2.1) before.2.2 feed = (now.2.2,.input stage i) := by
    rcases h with ⟨j,eq⟩ | ⟨same,w,rfl⟩
    · exact ⟨.input stage j,by simp only [filter]; rw [eq]⟩
    · exact ⟨.notice stage w,by rw [same]; rfl⟩
  cases b with
  | pointer late raw =>
    obtain ⟨eq,rfl,came,rfl,keys⟩ := saves
    refine ⟨.pointer came,by rw [← keys]; rfl,?_⟩
    rw [eq]; rfl
  | input stage i =>
    cases stage with
    | resize scale =>
      obtain ⟨_,rfl,_,w,rfl⟩ := saves
      exact ⟨.notice _ w,rfl,rfl⟩
    | direct => obtain ⟨eq,_,h⟩ := saves; exact (input h).imp fun _ h => ⟨h,by rw [eq]; rfl⟩
    | confirmation msg => obtain ⟨eq,_,h⟩ := saves; exact (input h).imp fun _ h => ⟨h,by rw [eq]; rfl⟩

/-- **Every recorded run of the Wayland backend is a run of this model**, if the backend was given the questions of this
door. -/
theorem recorded {cfg : Config μ lim} {startTime epoch : Instant} {calls : List (Call μ ρ)}
    {r : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε} {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (rec_ : Recorded p cfg mode startTime calls r epoch rt last entries)
    (door : Door ε ρ) (asks : r.1.asks = door.asks) (time : Instant) :
    ∃ (rc : Runtime.Config μ lim) (held : Bool) (es : List (Event μ ρ)),
      let s : State σ μ ε lim := start door mode p rc held time
      let t := run door mode p s es
      Joined t rt last (kept r.1) ∧
        s.last :: (observed door mode p s es).map (·.2) = entries.map (·.output) := by
  induction rec_ with
  | @launch ops r rc runtime report discovery init ready shown =>
    obtain ⟨s,wait,_,_,_,_,d,rt',host',_,_,made,installed⟩ := (discovery.first ready.running.active).1
    obtain ⟨held,fresh⟩ := wait.fresh
    have same : restored s rt' host' = (rt',none) := by simp [restored,wait.unstaged]
    have active := installed.active
    have unstaged := installed.staged
    rw [same] at active unstaged
    cases Option.some.inj (active.symm.trans ready.running.active)
    have records : host'.records = report.records := by
      have eq := installed.reports.symm.trans shown
      simpa [passed] using congrArg (fun a => a.toList.map HostOutput.records) eq
    refine ⟨rc,held,[],⟨?_,?_,?_⟩,?_⟩
    · simp only [run,List.foldl_nil,start,hand,init,Runtime.Native.restore_none]
    · simp only [run,List.foldl_nil,start,hand,init]
    · simp only [run,List.foldl_nil,start,hand,init,Runtime.Native.restore_none]
      unfold kept
      rw [unstaged,installed.heard,wait.unheard,installed.keys.2,fresh,records,← installed.keys.1,asks]
    · simp only [observed,List.map_nil,start,hand,init,firstEntry,List.map_cons]
  | @quiet ops prior origin runtime report log call r before ok _ silent ih =>
    have same : r.1.asks = prior.1.asks := (Call.handed ok).1.trans (by cases call <;> rfl)
    obtain ⟨rc,held,es,joined,shown⟩ := ih (same.symm.trans asks)
    refine ⟨rc,held,es ++ quiets prior.1 call,?_,?_⟩
    · rw [silent.2,run_append]; exact joined.quiet call
    · rw [observed_append,quiets_silent,List.append_nil]; exact shown
  | @commit ops prior origin runtime report log call r selected result output before ok made ready _ eq _ ih =>
    have same : r.1.asks = prior.1.asks := (Call.handed ok).1.trans (by cases call <;> rfl)
    obtain ⟨rc,held,es,joined,shown⟩ := ih (same.symm.trans asks)
    obtain ⟨staged,next,full,_,⟨_,saves⟩,ran,installed⟩ := made.installed
    have full_ : output = full := by rw [eq,ran]
    subst full_
    have active := installed.active.symm.trans ready.running.active
    obtain ⟨feed,filter_,save_⟩ := filtered saves
    have calm := joined.quiet (door := door) (mode := mode) (p := p) call
    refine ⟨rc,held,es ++ quiets prior.1 call ++ [.turn feed time],?_,?_⟩
    all_goals generalize start door mode p rc held time = s at joined calm shown ⊢
    all_goals
      rw [← run_append] at calm
      generalize before_ : run door mode p s (es ++ quiets prior.1 call) = u at calm
      have eqs := calm.keeps
      simp only [Prod.ext_iff] at eqs
      have saved_ : u.saved = ((kept (call.rested prior.1)).1,(kept (call.rested prior.1)).2.1) := Prod.ext eqs.1 eqs.2.1
      have turned : take door mode p u feed time =
          hand door time ((kept staged).1,(kept staged).2.1) (kept staged).2.2 u.desk (next,output) := by
        unfold take
        rw [calm.runtime,calm.last,saved_,eqs.2.2,filter_]
        dsimp only
        rw [save_,ran]
    · rw [run_append,before_]
      simp only [run,List.foldl_cons,List.foldl_nil,step]
      rw [turned]
      have back : restored staged next output = Runtime.Native.restore (kept staged).1 next output := restored_eq ..
      refine ⟨?_,rfl,?_⟩
      · exact (congrArg Prod.fst back).symm.trans (Option.some.inj active)
      · unfold kept at back ⊢
        rw [installed.staged,installed.heard,installed.keys.2,← installed.keys.1,asks,back]
        rfl
    · rw [observed_append,List.map_append,before_,observed_append,quiets_silent,List.append_nil,← List.cons_append,
        shown,List.map_append]
      simp only [observed,step,List.append_nil,List.map_cons,List.map_nil]
      rw [turned]
      rfl

/-- What the service does changes only the connection. An outcome that is taken is an ordinary input of the program: the end
of the effect that asked, with the reply of the door. -/
theorem fetched (s : State σ μ ε lim) :
    (∀ i, step door mode p s (.service i) = ({s with desk := s.desk.step door.config i},[])) ∧
    ∀ told desk time, s.desk.next = some (told,desk) → step door mode p s (.fetch time) =
      step door mode p {s with desk} (.turn (.input .direct (.effectDone told.effect (door.reply told))) time) :=
  ⟨fun _ => rfl,fun _ _ _ h => by simp only [step,h]⟩

end LeanGtk.Wayland.AuthSession

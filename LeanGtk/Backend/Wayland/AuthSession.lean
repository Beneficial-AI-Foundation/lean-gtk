import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Wayland.HoldHistory
import LeanGtk.Backend.Authentication.Desk

/-! # A program beside the authentication service (Plan.md §4.11 C-1, C-5, §4.9 X-6, review/PLAN.md §5c)

One program in its window on Wayland, the rule about its keys (`Authentication.Hold`), and the connection to the service
(`Authentication.Desk`), as the driver joins them. The runtime, the rule and the connection are those that run. The bytes of the
display server, the queue and the socket are not in it: an event here is what comes out of the decoder.

The connection reaches the program in one place, `Event.fetch`: an outcome for a request. What the service sends is
in `Event.service`, and no text of it has a way to the program. -/

namespace LeanGtk.Wayland.AuthSession
open LeanGtk.Authentication LeanGtk.Wayland.Backend LeanGtk.Wayland.Backend.History

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The program in its window, the keys that it may get, and the connection to the service. -/
structure State (σ μ ε : Type) (lim : Limits) where
  runtime : Runtime.State σ μ lim
  last : HostOutput μ ε
  /-- What the backend keeps beside the runtime. -/
  saved : Kept lim
  keys : Hold
  desk : Desk lim

/-- An input before `Hold` has seen it. The events of one frame of the pointer come together. -/
inductive Feed (μ ρ : Type) where
  | input (stage : Stage μ) (i : HostInput μ ρ)
  | pointer (raw : List RawEvent)

/-- What happens, in the order of the driver. -/
inductive Event (μ ρ : Type) where
  /-- An input of the program: key, pointer, focus, clock, clipboard, task, other effect. `time` is that at which the driver
  hands on the requests of this turn. -/
  | turn (feed : Feed μ ρ) (time : Instant)
  /-- Nothing that arrived is left unread. -/
  | rest (now : Instant)
  /-- Anything at the connection to the service: bytes, its beginning, its end, an error, a wake-up; or the driver's
  reading of the window. -/
  | service (input : Desk.Input)
  /-- The driver takes the oldest outcome, if there is one, and gives it to the program. -/
  | fetch (time : Instant)

/-- `Hold` decides what the runtime gets. A key that is kept away becomes an empty input. -/
def filter (rt : Runtime.State σ μ lim) (saved : Kept lim) (keys : Hold) : Feed μ ρ → Hold × Budget μ ρ
  | .input stage (.native e) =>
    let next := keys.event lim rt.host.clock.now e
    (next.1,if next.2 then .input stage (.native (keys.shown e)) else .input stage .pump)
  | .input stage (.effectDone id r) => (keys.answered id rt.host.clock.now,.input stage (.effectDone id r))
  | .input stage (.acknowledge id) => (keys.answered id rt.host.clock.now,.input stage (.acknowledge id))
  | .input stage i => (keys,.input stage i)
  | .pointer raw =>
    let seen := keys.seen lim rt.host.clock.now raw
    (keys.events lim rt.host.clock.now raw,.pointer (Runtime.Native.late rt saved.2 seen) seen)

/-- What is kept for this budget, as `Budget.Saves` says. -/
def save (rt : Runtime.State σ μ lim) (saved : Kept lim) : Budget μ ρ → Kept lim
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
def hand (door : Door ε ρ) (time : Instant) (saved : Kept lim) (keys : Hold) (desk : Desk lim)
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
  | .service i => ({s with desk := s.desk.step door.config i},[])
  | .fetch time => match s.desk.next with
    | none => (s,[])
    | some (out,desk) =>
      let t := take door mode p {s with desk} (.input .direct (.effectDone out.effect (door.reply out))) time
      (t,[(t.runtime,t.last)])

/-- Where these events lead. -/
def run (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) (es : List (Event μ ρ)) :
    State σ μ ε lim := es.foldl (fun s e => (step door mode p s e).1) s

/-- All that the application observes, turn by turn. -/
def observed (door : Door ε ρ) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε lim) :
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
    simp only [filter]
    rw [Hold.event_kept kind a.2 b,b]
    rfl
  | modifiers veiled _ ih =>
    refine turn same ?_ ih
    obtain ⟨one,two⟩ := Hold.seen_veiled veiled
    simp only [filter]
    rw [one,two]
  | release busy eq _ ih =>
    refine turn same ?_ ih
    simp only [filter]
    rw [Hold.event_plain lim busy _ eq,Hold.shown_plain busy eq]
  | turn _ ih => exact turn same rfl ih
  | rest _ ih =>
    exact ih ⟨same.1,same.2.1,same.2.2.1,congrArg (Hold.rest lim · _) same.2.2.2⟩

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

end LeanGtk.Wayland.AuthSession

import LeanGtk.App.NativeHistory
import LeanGtk.Event.Arrival

/-! # A press that waited, in the histories (Plan.md §4.6 H-8; docs/publications.md §4)

A driver keeps one `SecureAction.Arrival` for its display. Before it hands a press to a runtime it asks
`SecureAction.anyLate`. If the press was made before the rest was over, the driver starts the monitor of this
window anew, as after skipped samples. Then the router refuses the press by its old rule.

This file has the decision for a set of windows (`Machine.late`, `Machine.restrain`), and what the entries of
both kinds of history say about the clock of the display (`arrivals`). -/

namespace LeanGtk.Windows
open SecureAction

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What an input says about the display: one event for a stored window, at its gate and clock. -/
def Machine.arrived (m : Machine σ μ ε ρ lim) : Input μ ρ → Option Batch
  | .native o raw => (m.state.windows[o]?).map fun w => ⟨w.host.route.gate,w.host.clock.now,[raw]⟩
  | _ => none

/-- The monitor of the display after this input. -/
def Machine.hear (m : Machine σ μ ε ρ lim) (i : Input μ ρ) (a : Option Arrival) : Option Arrival :=
  match m.arrived i with
  | some b => hearAll lim b.now b.raw a
  | none => a

/-- The window whose rest must begin anew, because this input is a press that was made too early. -/
def Machine.late (m : Machine σ μ ε ρ lim) (a : Option Arrival) : Input μ ρ → Option WindowRoster.Owner
  | .native o raw => if (m.arrived (ρ := ρ) (.native o raw)).any fun b => anyLate lim b.gate b.now b.raw a then
      some o else none
  | _ => none

/-- Start that rest anew before the input is delivered. Nothing else changes. -/
def Machine.restrain (m : Machine σ μ ε ρ lim) (a : Option Arrival) (i : Input μ ρ) : Machine σ μ ε ρ lim :=
  match m.late a i with
  | some o => {m with state.windows := m.state.windows.modify o Runtime.Latency.interrupt}
  | none => m

/-- Nothing but a press is ever judged. -/
theorem Machine.late_quiet {m : Machine σ μ ε ρ lim} {a : Option Arrival} {i : Input μ ρ}
    (quiet : ∀ o raw, i = .native o raw → isPress raw = false) : m.late a i = none := by
  unfold late
  split
  · rename_i o raw
    have no : ((m.arrived (ρ := ρ) (.native o raw)).any fun b => anyLate lim b.gate b.now b.raw a) = false := by
      unfold arrived
      dsimp only
      cases m.state.windows[o]? with
      | none => rfl
      | some w =>
        exact anyLate_quiet fun e mem => by cases List.mem_singleton.mp mem; exact quiet o raw rfl
    rw [no]; rfl
  · rfl

/-- An event without a stamp says nothing, and is never late. -/
theorem Machine.mute {m : Machine σ μ ε ρ lim} {a : Option Arrival} {i : Input μ ρ}
    (mute : ∀ o raw, i = .native o raw → ∀ now, reading now raw = none) :
    m.hear i a = a ∧ ∀ b, m.arrived i = some b → anyLate lim b.gate b.now b.raw a = false := by
  cases i with
  | native o raw =>
    have none_ := mute o raw rfl
    unfold hear arrived
    dsimp only
    cases m.state.windows[o]? with
    | none => exact ⟨rfl,fun _ no => nomatch no⟩
    | some w =>
      refine ⟨by simp [hearAll,readings,none_,Arrival.replay],fun b eq => ?_⟩
      cases eq
      simp [anyLate,none_]
  | _ => exact ⟨rfl,fun _ no => nomatch no⟩

/-- Without a press the machine is untouched. -/
theorem Machine.restrain_quiet {m : Machine σ μ ε ρ lim} {a : Option Arrival} {i : Input μ ρ}
    (quiet : ∀ o raw, i = .native o raw → isPress raw = false) : m.restrain a i = m := by
  unfold restrain
  rw [late_quiet quiet]

/-- A new start is the change that a history already has for skipped samples. -/
theorem Machine.restrain_between {m : Machine σ μ ε ρ lim} {a : Option Arrival} {i : Input μ ρ}
    {o : WindowRoster.Owner} (late : m.late a i = some o) :
    History.Between m (.interrupt o) (m.restrain a i) := by
  unfold restrain
  rw [late]
  exact .interrupt o

/-- Everything but the gates stays. -/
theorem Machine.restrain_rest (m : Machine σ μ ε ρ lim) (a : Option Arrival) (i : Input μ ρ) :
    (m.restrain a i).clipboard = m.clipboard ∧ (m.restrain a i).scope = m.scope ∧
    (m.restrain a i).todo = m.todo ∧ (m.restrain a i).state.roster = m.state.roster ∧
    (m.restrain a i).state.serial = m.state.serial := by
  unfold restrain
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The monitor hears the same before and after a new start. -/
theorem Machine.restrain_hear (m : Machine σ μ ε ρ lim) (a b : Option Arrival) (i : Input μ ρ) :
    (m.restrain a i).hear i b = m.hear i b := by
  unfold restrain
  split
  · rename_i o late
    cases i with
    | native q raw =>
      unfold hear arrived
      dsimp only
      rw [Std.HashMap.getElem?_modify]
      by_cases eq : o = q
      · subst eq
        simp only [beq_self_eq_true,↓reduceIte]
        cases m.state.windows[o]? <;> rfl
      · simp only [beq_iff_eq,eq,↓reduceIte]
    | _ => rfl
  · rfl

/-- After it the input is not late any more. -/
theorem Machine.restrain_punctual (m : Machine σ μ ε ρ lim) (a : Option Arrival) (i : Input μ ρ) {b : Batch}
    (now : (m.restrain a i).arrived i = some b) : anyLate lim b.gate b.now b.raw a = false := by
  cases i with
  | native o raw =>
    unfold restrain at now
    split at now
    · rename_i q late
      have eq : o = q := by
        unfold Machine.late at late
        dsimp only at late
        split at late
        · exact Option.some.inj late
        · cases late
      subst eq
      unfold arrived at now
      dsimp only at now
      rw [Std.HashMap.getElem?_modify] at now
      simp only [beq_self_eq_true,↓reduceIte,Option.map_eq_some_iff] at now
      obtain ⟨_,⟨w,_,rfl⟩,rfl⟩ := now
      exact anyLate_empty _ _ _
    · rename_i late
      unfold Machine.late at late
      dsimp only at late
      split at late
      · cases late
      · rename_i no
        rw [now] at no
        exact Bool.eq_false_iff.mpr no
  | _ => unfold arrived at now; cases now

namespace History

/-- What an entry says about the display. Only an input that ran a budget does. -/
def Entry.arrived (e : Entry σ μ ε ρ lim) : Option Batch :=
  match e.prior,e.stage with
  | some m,.step i _ => m.arrived i
  | _,_ => none

/-- Everything that the runs of the budgets got from the display, with the gates and clocks at that time. -/
def arrivals (entries : List (Entry σ μ ε ρ lim)) : List Batch := entries.filterMap Entry.arrived

theorem arrivals_append (xs ys : List (Entry σ μ ε ρ lim)) : arrivals (xs ++ ys) = arrivals xs ++ arrivals ys :=
  List.filterMap_append

/-- The driver's monitor is the replay of the history, and the history has no late press. -/
structure Attended (a : Option Arrival) (entries : List (Entry σ μ ε ρ lim)) : Prop where
  known : a = Arrival.replay lim (SecureAction.heard (arrivals entries))
  punctual : Punctual lim (arrivals entries)

theorem Attended.nil : Attended (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (lim := lim) none [] := ⟨rfl,.nil⟩

/-- Entries that say nothing about the display. -/
theorem Attended.quiet {a : Option Arrival} {entries more : List (Entry σ μ ε ρ lim)} (h : Attended a entries)
    (none_ : ∀ e ∈ more, e.arrived = none) : Attended a (entries ++ more) := by
  have eq : arrivals (entries ++ more) = arrivals entries := by
    rw [arrivals_append,show arrivals more = [] from List.filterMap_eq_nil_iff.mpr none_,List.append_nil]
  exact ⟨by rw [eq]; exact h.known,by rw [eq]; exact h.punctual⟩

/-- An input of a driver that asked first. -/
theorem Attended.input {a : Option Arrival} {entries : List (Entry σ μ ε ρ lim)} (h : Attended a entries)
    {m next : Machine σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : ∀ b, m.arrived i = some b → anyLate lim b.gate b.now b.raw a = false) :
    Attended (m.hear i a) (entries ++ [⟨some m,.step i out,next⟩]) := by
  have one : arrivals [(⟨some m,.step i out,next⟩ : Entry σ μ ε ρ lim)] = (m.arrived i).toList := by
    unfold arrivals
    simp only [List.filterMap_cons,List.filterMap_nil,Entry.arrived]
    cases m.arrived i <;> rfl
  unfold Machine.hear
  cases now : m.arrived i with
  | none =>
    refine h.quiet fun e mem => ?_
    cases List.mem_singleton.mp mem
    exact now
  | some b =>
    rw [now] at one
    refine ⟨?_,?_⟩
    · rw [arrivals_append,one,h.known]
      exact hearAll_heard _ b
    · rw [arrivals_append,one]
      exact h.punctual.snoc (by rw [← h.known]; exact ok b now)

/-! ### A press comes from the input of its own entry

A budget can leave messages for the next one, but never an event of the display. So nothing that a run routes
is missing in `arrivals`. -/

private theorem staged_calm (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (rest : Calm {m with todo := m.todo.tail}) : Calm (proceed profile p m mode).1 := by
  rw [proceed_eq]
  refine afterStage_calm _ _ _ _ ?_
  cases profile with
  | none => exact serve_calm _ _ _ rest
  | some cfg => exact stage_calm _ _ _ _ rest

/-- Admission makes an event of the display wait only at the head of the queue, and only if it is the input. -/
theorem accept_calm {m t : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error}
    (ok : accept m i = .ok (t,errors)) (calm : Calm m) : Calm {t with todo := t.todo.tail} := by
  intro x mem raw eq
  obtain ⟨o,e⟩ := x
  cases eq
  rcases native_origin ok (List.mem_of_mem_tail mem) with old | rfl
  · exact calm _ old raw rfl
  · have one := (accept_addressed ok rfl).1
    simp only [one,List.tail_cons] at mem
    cases mem

theorem Calm.tail {m : Machine σ μ ε ρ lim} (calm : Calm m) : Calm {m with todo := m.todo.tail} :=
  fun x mem => calm x (List.mem_of_mem_tail mem)

/-- No entry begins with an event of the display that waited. -/
def Direct (entries : List (Entry σ μ ε ρ lim)) : Prop := ∀ e ∈ entries, ∀ m, e.prior = some m → Calm m

theorem Direct.nil : Direct ([] : List (Entry σ μ ε ρ lim)) := fun _ mem => nomatch mem

theorem Direct.snoc {entries : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (h : Direct entries)
    (calm : ∀ m, e.prior = some m → Calm m) : Direct (entries ++ [e]) := by
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · exact h x mem
  · cases List.mem_singleton.mp mem; exact calm

/-- So an event that a budget routes is the input of the entry itself, for a window that had this state. -/
theorem Direct.native {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool}
    {t : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim}
    {o : WindowRoster.Owner} {raw : RawEvent} {w : WindowState μ lim} (h : Direct entries) (mem : e ∈ entries)
    (source : e.source? p cfg serialize = some t) (turn : t.turn? = some (o,.native raw,w)) :
    ∃ n out, e.prior = some n ∧ e.stage = .step (.native o raw) out ∧ n.state.windows[o]? = some w := by
  obtain ⟨⟨_,_⟩,head,eq⟩ := Option.bind_eq_some_iff.mp turn
  obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
  cases eq
  have pending := List.mem_of_mem_head? head
  have calm := h e mem
  unfold Entry.source? at source
  split at source
  · cases got : seed p cfg serialize with
    | error => rw [got] at source; cases source
    | ok first =>
      rw [got] at source
      cases source
      rw [(seed_opened got).todo] at pending
      cases pending
  · rename_i n i out has kind
    cases got : accept n i with
    | error => rw [got] at source; cases source
    | ok pair =>
      obtain ⟨u,errors⟩ := pair
      rw [got] at source
      cases source
      rcases native_origin got pending with old | rfl
      · exact (calm n has _ old raw rfl).elim
      · exact ⟨n,out,has,kind,(accept_addressed got rfl).2.1 ▸ stored⟩
  · rename_i n _ has _
    cases source
    exact (calm _ has _ pending raw rfl).elim
  · cases source

/-- In no machine of a run does an event of the display wait. -/
theorem Run.calm {profile : Option Restricted.Profile} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {mode : Runtime.Mode μ} {serialize : Bool} {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}
    (run : Run profile p cfg mode serialize m entries) : Calm m ∧ Direct entries := by
  induction run with
  | start ok =>
    obtain ⟨first,opened,eq⟩ := launch_opened ok
    have h := staged_calm profile mode p first (by
      intro x mem; simp only [opened.todo,List.tail_nil] at mem; cases mem)
    rw [← eq] at h
    exact ⟨h,Direct.snoc .nil fun _ no => nomatch no⟩
  | step _ ok ih =>
    obtain ⟨_,t,_,_,got,turn,_⟩ := advance_accepted ok
    have h := staged_calm profile mode p t (accept_calm got ih.1)
    rw [turn] at h
    exact ⟨h,ih.2.snoc fun _ eq => by cases eq; exact ih.1⟩
  | @resume m _ _ _ _ turn ih =>
    have h := staged_calm profile mode p m ih.1.tail
    rw [turn] at h
    exact ⟨h,ih.2.snoc fun _ eq => by cases eq; exact ih.1⟩
  | host _ change ih =>
    refine ⟨?_,ih.2.snoc fun _ eq => by cases eq; exact ih.1⟩
    cases change with
    | clipboard ok => exact complete_calm ok ih.1
    | paste ok =>
      obtain ⟨_,_,_,_,_,_,_,_,_,todo⟩ := completePaste_ok ok
      intro x mem
      rcases todo with none_ | ⟨_,_,one⟩
      · rw [none_] at mem; cases mem
      · rw [one] at mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no
    | drop ok =>
      obtain ⟨_,_,_,_,_,one⟩ := Machine.fileDrop_queued _ _ _ _ ok
      intro x mem
      rw [one] at mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no
    | drive | interrupt | discard => exact ih.1
  | rejected _ _ ih => exact ⟨ih.1,ih.2.snoc fun _ eq => by cases eq; exact ih.1⟩

end History
end LeanGtk.Windows

namespace LeanGtk.Runtime.Native
open SecureAction

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The events of the display in one budget of a native driver. -/
def Feed.raw : Feed μ ρ → List RawEvent
  | .input (.native raw) => [raw]
  | .group raw => raw
  | _ => []

/-- What an entry says about the display, with the gate and clock that the budget had and the stamp that the
driver had. -/
def Entry.arrived (e : Entry σ μ ε ρ lim) : Batch :=
  ⟨e.prior.host.route.gate,e.prior.host.clock.now,dated e.stamp e.feed.raw⟩

/-- Everything that a run got from the display. -/
def arrivals (entries : List (Entry σ μ ε ρ lim)) : List Batch := entries.map Entry.arrived

/-- Start the rest of a protected target anew if `late`. Nothing else changes. -/
def restrain (late : Bool) (s : State σ μ lim) : State σ μ lim :=
  {s with host.route.gate := if late then {} else s.host.route.gate}

/-- What a driver does with events for its window: it asks for each press if it was made too early. -/
def late (s : State σ μ lim) (a : Option Arrival) (raw : List RawEvent) : Bool :=
  anyLate lim s.host.route.gate s.host.clock.now raw a

/-- Events without a stamp tell the monitor nothing, and none of them is late. -/
theorem unread {raw : List RawEvent} {now : Nat} (none_ : ∀ e ∈ raw, reading now e = none)
    (gate : SecureAction.State) (a : Option Arrival) :
    hearAll lim now raw a = a ∧ anyLate lim gate now raw a = false := by
  constructor
  · rw [hearAll,readings,List.filterMap_eq_nil_iff.mpr none_]
    rfl
  · induction raw with
    | nil => rfl
    | cons e es ih =>
      rw [anyLate,none_ e List.mem_cons_self]
      exact ih fun x mem => none_ x (List.mem_cons_of_mem _ mem)

/-- An event that is no pointer event with a stamp, for a driver that has its stamp beside it. -/
theorem unread_one {stamp : Option UInt32} {e : RawEvent} {now : Nat}
    (plain : ∀ q, e = .pointer q → stamp.or q.gestureTimeMs = none) : ∀ x ∈ dated stamp [e], reading now x = none := by
  intro x mem
  cases e with
  | pointer q =>
    have none_ := plain q rfl
    cases stamp with
    | some => cases none_
    | none => cases List.mem_singleton.mp mem; simp only [reading,show q.gestureTimeMs = none from none_,Option.map_none]
  | _ => cases stamp <;> (cases List.mem_singleton.mp mem; rfl)

/-- A single event makes a driver start the monitor anew only if it is a press with a stamp. -/
theorem late_press {s : State σ μ lim} {a : Option Arrival} {stamp : Option UInt32} {e : RawEvent}
    (yes : late s a (dated stamp [e]) = true) :
    ∃ q b, e = .pointer q ∧ q.action = .down b ∧ (stamp.or q.gestureTimeMs).isSome = true := by
  by_cases plain : ∀ q, e = .pointer q → stamp.or q.gestureTimeMs = none
  · have no := (unread (lim := lim) (unread_one (now := s.host.clock.now) plain) s.host.route.gate a).2
    exact absurd (no.symm.trans yes) (by decide)
  obtain ⟨q,h⟩ := Classical.not_forall.mp plain
  obtain ⟨rfl,has⟩ := Classical.not_imp.mp h
  have has := Option.isSome_iff_ne_none.mpr has
  cases act : q.action with
  | down b => exact ⟨q,b,rfl,act,has⟩
  | _ =>
    have no : late s a (dated stamp [.pointer q]) = false := by
      refine anyLate_quiet fun x mem => ?_
      cases stamp <;> (cases List.mem_singleton.mp mem; simp [isPress,act])
    rw [no] at yes
    cases yes

/-- After it no press of these events is late. -/
theorem restrain_punctual (s : State σ μ lim) (a : Option Arrival) (raw : List RawEvent) :
    let t := restrain (late s a raw) s
    anyLate lim t.host.route.gate t.host.clock.now raw a = false := by
  intro t
  cases eq : late s a raw with
  | true =>
    have gate : t.host.route.gate = {} := by simp only [t,restrain,eq,↓reduceIte]
    rw [gate]
    exact anyLate_empty _ _ _
  | false =>
    have gate : t.host.route.gate = s.host.route.gate := by simp only [t,restrain,eq,Bool.false_eq_true,↓reduceIte]
    rw [gate]
    exact eq

/-- For a history this is the change of a driver that skipped samples. -/
theorem restrain_between (late : Bool) (s : State σ μ lim) : Between late s (restrain late s) := by
  cases late <;> exact ⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩

/-! ## The time between a press and its release

The drivers of Windows and macOS keep the stamps of the records beside the events, so that no tap and no gesture of the program
depends on them. They remember the stamp of the last press of each button. Just before a release they mark the hold that it ends,
if the two stamps are too far apart (`Grab.tooLong`). The router then gives the holder a cancellation, if it is protected. -/

/-- The stamp of the last press of each button, or none if that press had none. -/
abbrev Presses := List (UInt8 × Option UInt32)

/-- The stamp of the last press of this button. -/
def Presses.stamp (d : Presses) (b : UInt8) : Option UInt32 := (d.find? (·.1 == b)).bind (·.2)

/-- One more event, with the stamp beside it and the buttons that were held before it. A second press of a held button is none:
the router does not get it either. -/
def Presses.hear (d : Presses) (held : List UInt8) (stamp : Option UInt32) (raw : RawEvent) : Presses :=
  match raw with
  | .pointer p => match p.action with
    | .down b => if b ∈ held then d else (b,stamp) :: d.filter (·.1 != b)
    | _ => d
  | _ => d

/-- The presses after an entry of a run. -/
def Entry.hear (d : Presses) (e : Entry σ μ ε ρ lim) : Presses :=
  e.feed.raw.foldl (·.hear e.prior.host.route.stream.held e.stamp) d

/-- The last press of each button in a run. -/
def presses (entries : List (Entry σ μ ε ρ lim)) : Presses := entries.foldl Entry.hear []

/-- One more entry. -/
theorem presses_snoc (entries : List (Entry σ μ ε ρ lim)) (e : Entry σ μ ε ρ lim) :
    presses (entries ++ [e]) = e.hear (presses entries) := List.foldl_append ..

/-- What a driver remembers of the records: what they said about the clock of the display, and the last press of each button. -/
abbrev Memory := Option Arrival × Presses

/-- What it remembers after these events, with the stamp beside them. -/
def hear (s : State σ μ lim) (stamp : Option UInt32) (raw : List RawEvent) (m : Memory) : Memory :=
  (hearAll lim s.host.clock.now (dated stamp raw) m.1,raw.foldl (·.hear s.host.route.stream.held stamp) m.2)

/-- What it remembers of a whole run. -/
def memory (entries : List (Entry σ μ ε ρ lim)) : Memory :=
  (Arrival.replay lim (SecureAction.heard (arrivals entries)),presses entries)

/-- One more entry. -/
theorem memory_snoc (entries : List (Entry σ μ ε ρ lim)) (e : Entry σ μ ε ρ lim) :
    memory (entries ++ [e]) = hear e.prior e.stamp e.feed.raw (memory entries) := by
  refine Prod.ext ?_ (presses_snoc entries e)
  unfold memory arrivals
  rw [List.map_append]
  exact (hearAll_heard _ e.arrived).symm

/-- An input that is no pointer event leaves it. -/
theorem hear_aside {i : HostInput μ ρ} (no : ∀ q, i ≠ .native (.pointer q)) (s : State σ μ lim) (stamp : Option UInt32)
    (m : Memory) : hear s stamp (Feed.input i).raw m = m := by
  cases i with
  | native raw =>
    cases raw with
    | pointer q => exact absurd rfl (no q)
    | _ => cases stamp <;> rfl
  | _ => cases stamp <;> rfl

/-- This event releases the button of the hold, and by the stamps the press of that button was too long ago. -/
def outlasts (s : State σ μ lim) (d : Presses) (stamp : Option UInt32) (raw : RawEvent) : Bool :=
  match raw with
  | .pointer p => s.host.route.grab.any fun h => p.action == .up h.button && Grab.tooLong lim (d.stamp h.button) stamp
  | _ => false

/-- Mark the hold if `late`. Nothing else changes. Only the backends of Windows and macOS call this, with `outlasts` as `late`. -/
def spend (late : Bool) (s : State σ μ lim) : State σ μ lim :=
  {s with host.route.grab := Grab.spend late s.host.route.grab}

/-- For a history this is one of the changes that a driver may make. -/
theorem spend_between (late : Bool) (s : State σ μ lim) : Between false s (spend late s) :=
  ⟨.refl _,rfl,rfl,⟨late,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩

/-- Without a stamp beside the event nothing is marked. -/
theorem outlasts_none (s : State σ μ lim) (d : Presses) (raw : RawEvent) : outlasts s d none raw = false := by
  unfold outlasts
  split
  · simp [show ∀ a, Grab.tooLong lim a none = false from fun a => by cases a <;> rfl]
  · rfl

/-- The driver compared the stamps of each release with those of its press: every budget has one input, and a hold that such a
release ends too late was marked before it. This is no assumption about the two loops that need it. It is proved for every
initialized run of the Win32 loop by `win_made`, and of the AppKit loop by `mac_made`. -/
def Measured (entries : List (Entry σ μ ε ρ lim)) : Prop :=
  ∀ pre e post, entries = pre ++ e :: post → ∃ i, e.feed = .input i ∧ ∀ raw, i = .native raw →
    outlasts e.prior (presses pre) e.stamp raw = true → ∀ h, e.prior.host.route.grab = some h → h.recipient.spent = true

/-- One more entry of such a run. -/
theorem Measured.snoc {entries : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} {i : HostInput μ ρ} (prior : Measured entries)
    (one : e.feed = .input i) (marked : ∀ raw, i = .native raw → outlasts e.prior (presses entries) e.stamp raw = true →
      ∀ h, e.prior.host.route.grab = some h → h.recipient.spent = true) : Measured (entries ++ [e]) := by
  intro pre x post cut
  rcases List.eq_nil_or_concat post with rfl | ⟨post,y,rfl⟩
  · obtain ⟨rfl,same⟩ := List.append_inj' cut rfl
    cases same
    exact ⟨i,one,marked⟩
  · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at cut
    exact prior pre x post (List.append_inj' cut rfl).1

/-- A run with one budget that is no event is such a run. -/
theorem Measured.first {e : Entry σ μ ε ρ lim} (pump : e.feed = .input .pump) : Measured [e] :=
  Measured.snoc (entries := []) (i := .pump) (fun pre _ _ cut => absurd cut (by simp)) pump fun _ no => by cases no

/-- A driver that marks the hold before the event does so. The marked hold is the one that the event finds. -/
theorem spend_marks {s t : State σ μ lim} {d : Presses} {stamp : Option UInt32} {raw : RawEvent}
    (same : t.host.route.grab = Grab.spend (outlasts s d stamp raw) s.host.route.grab) (late : outlasts t d stamp raw = true) :
    ∀ h, t.host.route.grab = some h → h.recipient.spent = true := by
  intro h held
  obtain ⟨⟨k,here,button,_⟩,marks⟩ := Grab.spend_held (same.symm.trans held)
  refine marks ?_
  unfold outlasts at late ⊢
  split at late
  · rw [held] at late; rw [here,Option.any_some,← button]; exact late
  · cases late

/-- A release that reaches a protected view ends a hold that nobody has marked. -/
theorem release_unspent {s : State σ μ lim} {raw : RawEvent} {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent} {tap : Bool}
    (mem : d ∈ (Feed.input (ρ := ρ) (.native raw)).sent s) (up : d.signal = .up b q tap) (kept : d.recipient.press.isSome = true) :
    (∃ p, raw = .pointer p ∧ p.action = .up b) ∧ ∃ h, s.host.route.grab = some h ∧ h.button = b ∧ h.recipient.spent = false := by
  obtain ⟨pre,post,events,action,token,same,near⟩ := Route.dealt_up _ _ _ d b q tap mem up
  obtain ⟨rfl,p,rfl,act,_⟩ := Route.native_alone _ raw pre post q events
  obtain ⟨h,held,eq⟩ := Option.map_eq_some_iff.mp token
  refine ⟨⟨p,rfl,act.trans action⟩,h,held,congrArg (·.button) eq,?_⟩
  obtain ⟨g,has⟩ := Option.isSome_iff_exists.mp kept
  have here : h.recipient.press = some g := by
    rw [← has,same]; unfold Route.State.pressed; rw [held]; rfl
  have both : (g.spent || Grab.tooLong lim g.stamp q.gestureTimeMs) = false := by
    simpa only [Grab.Recipient.overheld,has,Option.any_some] using near
  simpa [Grab.Recipient.spent,here] using (Bool.or_eq_false_iff.mp both).1

/-- In a run whose driver compares the stamps, the stamps of a release that reaches a protected view are not too far from those of
the last press of its button. -/
theorem Measured.release {entries pre post : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (all : Measured entries)
    (cut : entries = pre ++ e :: post) {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent} {tap : Bool}
    (mem : d ∈ e.feed.sent e.prior) (up : d.signal = .up b q tap) (kept : d.recipient.press.isSome = true) :
    Grab.tooLong lim ((presses pre).stamp b) e.stamp = false := by
  obtain ⟨i,feed,marked⟩ := all pre e post cut
  rw [feed] at mem
  cases i with
  | native raw =>
    obtain ⟨⟨p,rfl,act⟩,h,held,rfl,unspent⟩ := release_unspent mem up kept
    refine Bool.eq_false_iff.mpr fun late => ?_
    have := marked _ rfl (by simp only [outlasts,held,Option.any_some,act,BEq.rfl,late,Bool.and_self]) h held
    rw [unspent] at this
    cases this
  | clock t =>
    obtain ⟨_,_,rfl⟩ := Route.clockSent_cancel _ _ _ d mem
    cases up
  | _ => cases mem

end LeanGtk.Runtime.Native

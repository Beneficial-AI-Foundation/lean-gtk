import LeanGtk.Event.Input

/-! # Runtime activation records (Plan.md §3.3, §4.11 C-1)

Only the input side of the runtime advances this state. A token names an event,
never a time supplied by the application. The current clock and issuance records
belong to the runtime. The trace proof in App/Cmd relates them to the input history.

A choice in the menu bar of macOS arrives as a record and not as an input event, because AppKit
follows the menu itself. `State.choose` issues for it what `State.observe` issues for a key, if a
mouse or key event of the system caused the choice. No other function issues a token.
-/

namespace LeanGtk

/-- A reading of the runtime's monotonic clock, in nanoseconds. -/
abbrev Instant := Nat

/-- A time interval in nanoseconds. -/
abbrev Duration := Nat

/-- An opaque serial scoped to one runtime. Authorization always checks the record. -/
structure UserActivation where
  private mk ::
  /-- Counts the accepted user actions. It carries no authority: the runtime looks up when it issued
  the number, and accepts it for `Limits.activationWindow` nanoseconds. -/
  serial : Nat
  deriving DecidableEq, Repr

namespace Activation

/-- Explicit user gestures on the validated input channel. Synthetic releases,
passive motion, wheel scrolling, repeats and composition updates confer no authority. -/
def genuine (event : Event) : Bool :=
  !event.synthetic && match event.raw with
    | .pointer { action := .down _, .. } | .pointer { action := .up _, .. } => true
    | .key key => key.down && !key.repeat
    | _ => false

/-- What the user did just before a row of the system menu was chosen. -/
inductive Cause where
  /-- Neither of the others: a script, an accessibility client, or not known. -/
  | other
  /-- The user released a mouse button. -/
  | mouse
  /-- The user pressed a key. -/
  | key
  deriving DecidableEq, Repr

/-- Whether the choice counts as a user action. -/
def Cause.byUser : Cause → Bool
  | .other => false
  | .mouse | .key => true

/-- Runtime state is external to the app model. Serial numbers are never recycled. -/
structure State where
  private mk ::
  now : Instant
  issued : Nat
  private records : List (UserActivation × Instant)
  /-- How many records there are. It is stored, so that a host can compare it with
  `Limits.activations` in every turn (`docs/resource-bounds.md`). -/
  size : Nat
  private sized : size = records.length

namespace State

/-- A new runtime has no outstanding authority. -/
def initial : State := ⟨0,0,[],0,rfl⟩

/-- Advance the clock monotonically and forget expired records. Equal-to-deadline
tokens remain valid. A backward clock reading never extends a deadline. -/
def tick (s : State) (lim : Limits) (time : Instant) : State :=
  let now := max s.now time
  let kept := s.records.filter fun entry => decide (now ≤ entry.2 + lim.activationWindow)
  ⟨now, s.issued, kept, kept.length, rfl⟩

-- The only place that makes a token.
private def issue (s : State) : State × Option UserActivation :=
  let token := UserActivation.mk s.issued
  (⟨s.now, s.issued + 1, (token,s.now) :: s.records, s.size + 1, by simp [s.sized]⟩, some token)

/-- Issue one token per accepted user gesture, timestamped by the runtime. -/
def observe (s : State) (event : Event) : State × Option UserActivation :=
  if genuine event then s.issue else (s,none)

/-- Issue one token for a choice in the system menu that the user made with the mouse or a key. The
caller must have found the row in the menu that is installed. Any other cause issues nothing. -/
def choose (s : State) (cause : Cause) : State × Option UserActivation :=
  if cause.byUser then s.issue else (s,none)

/-- A record ties an issued serial to its original timestamp. -/
def Recorded (s : State) (token : UserActivation) (time : Instant) : Prop :=
  (token,time) ∈ s.records

/-- `size` counts the records: one list has them all, and it is that long. -/
theorem size_exact (s : State) : ∃ all : List (UserActivation × Instant), all.length = s.size ∧
    ∀ token time, s.Recorded token time ↔ (token,time) ∈ all :=
  ⟨s.records,s.sized.symm,fun _ _ => Iff.rfl⟩

/-- An input adds at most one record. -/
theorem observe_size (s : State) (event : Event) :
    (s.observe event).1.size = s.size + if genuine event then 1 else 0 := by
  unfold observe issue
  split <;> simp_all

/-- Time adds none. -/
theorem tick_size (s : State) (lim : Limits) (time : Instant) : (s.tick lim time).size ≤ s.size := by
  rw [s.sized]
  exact List.length_filter_le ..

/-- Execution-time check. Knowing an identifier alone supplies no timestamp. -/
def accepts (s : State) (lim : Limits) (token : UserActivation) : Bool :=
  s.records.any fun entry =>
    decide (entry.1 = token ∧ entry.2 ≤ s.now ∧ s.now ≤ entry.2 + lim.activationWindow)

/-- The inclusive runtime deadline for an accepted gesture. A host passing
work to another thread must check the deadline again at handoff, using the
same clock origin. No caller-supplied timestamp can extend the record. -/
def deadline? (s : State) (lim : Limits) (token : UserActivation) : Option Instant :=
  (s.records.find? fun entry =>
    decide (entry.1 = token ∧ entry.2 ≤ s.now ∧ s.now ≤ entry.2 + lim.activationWindow)).map
      (fun entry => entry.2 + lim.activationWindow)

/-- A deadline is available exactly when the execution check succeeds. -/
theorem deadline_isSome (s : State) (lim : Limits) (token : UserActivation) :
    (s.deadline? lim token).isSome = s.accepts lim token := by
  simp [deadline?,accepts,List.isSome_find?]

/-- A returned deadline belongs to an unexpired record of this token. -/
theorem deadline_recorded (s : State) (lim : Limits) (token : UserActivation)
    {deadline : Instant} (found : s.deadline? lim token = some deadline) :
    ∃ time, s.Recorded token time ∧ time ≤ s.now ∧ s.now ≤ deadline ∧
      deadline = time + lim.activationWindow := by
  obtain ⟨⟨id,time⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  have h : id = token ∧ time ≤ s.now ∧ s.now ≤ time + lim.activationWindow := by
    simpa using List.find?_some hit
  exact ⟨time, h.1 ▸ List.mem_of_find?_eq_some hit, h.2.1, h.2.2, rfl⟩

/-- Reserve serials used by other windows without importing their authority.
The multi-window host supplies the next application-wide serial before input. -/
def reserve (s : State) (next : Nat) : State := {s with issued := max s.issued next}

/-- Synchronizing the allocator leaves every authorization decision unchanged. -/
theorem reserve_accepts (s : State) (next : Nat) (lim : Limits) (token : UserActivation) :
    (s.reserve next).accepts lim token = s.accepts lim token := rfl

/-- The execution check is exactly membership in the current, unexpired records. -/
theorem accepts_iff (s : State) (lim : Limits) (token : UserActivation) :
    s.accepts lim token = true ↔ ∃ time, s.Recorded token time ∧
      time ≤ s.now ∧ s.now ≤ time + lim.activationWindow := by
  simp only [accepts, List.any_eq_true, decide_eq_true_eq, Recorded]
  constructor
  · rintro ⟨⟨id,t⟩,hm,rfl,ht⟩
    exact ⟨t,hm,ht⟩
  · rintro ⟨t,hm,ht⟩
    exact ⟨⟨token,t⟩,hm,rfl,ht⟩

/-- No startup record can authorize a request. -/
theorem initial_empty (token : UserActivation) (time : Instant) :
    ¬ initial.Recorded token time := by simp [Recorded, initial]

/-- Advancing the clock never adds an issuance. -/
theorem tick_recorded (s : State) (lim : Limits) (now : Instant)
    {token : UserActivation} {time : Instant} (h : (s.tick lim now).Recorded token time) :
    s.Recorded token time := (List.mem_filter.mp h).1

/-- New records come only from genuine input, never synthesized cancellations. -/
theorem observe_recorded (s : State) (e : Event) {token : UserActivation} {time : Instant}
    (h : (s.observe e).1.Recorded token time) :
    s.Recorded token time ∨
      genuine e = true ∧ (s.observe e).2 = some token ∧ time = s.now := by
  unfold observe issue at *
  split at h
  · rename_i hg
    simp only [Recorded, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | hm
    · exact .inr ⟨hg, by simp [hg], rfl⟩
    · exact .inl hm
  · exact .inl h

/-- A genuine event advances the serial exactly once and issues a usable token. -/
theorem minted (s : State) (lim : Limits) (e : Event) (h : genuine e = true) :
    let out := s.observe e
    out.1.issued = s.issued + 1 ∧ ∃ token, out.2 = some token ∧
      token.serial = s.issued ∧ out.1.accepts lim token = true := by
  unfold observe issue
  rw [h]
  refine ⟨rfl, _, rfl, rfl, (accepts_iff _ _ _).mpr ⟨s.now, ?_, Nat.le_refl _, Nat.le_add_right _ _⟩⟩
  exact List.mem_cons_self

/-- A choice of the user has the same effect as a genuine event: the same token and the same record. -/
theorem choose_observe (s : State) (e : Event) (cause : Cause) (h : genuine e = true)
    (user : cause.byUser = true) : s.choose cause = s.observe e := by
  simp [choose,observe,h,user]

/-- A new record comes from a choice of the user, and is timestamped by the runtime. -/
theorem choose_recorded (s : State) (cause : Cause) {token : UserActivation} {time : Instant}
    (h : (s.choose cause).1.Recorded token time) :
    s.Recorded token time ∨
      cause.byUser = true ∧ (s.choose cause).2 = some token ∧ time = s.now := by
  unfold choose issue at *
  split at h
  · rename_i user
    simp only [Recorded, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | old
    · exact .inr ⟨user, by simp [user], rfl⟩
    · exact .inl old
  · exact .inl h

/-- A choice of the user advances the serial once and issues a usable token. -/
theorem choose_minted (s : State) (lim : Limits) (cause : Cause) (h : cause.byUser = true) :
    let out := s.choose cause
    out.1.issued = s.issued + 1 ∧ ∃ token, out.2 = some token ∧ token.serial = s.issued ∧
      out.1.Recorded token s.now ∧ out.1.accepts lim token = true := by
  unfold choose issue
  rw [ite_eq_left h]
  have new : (⟨s.now,s.issued+1,(⟨s.issued⟩,s.now) :: s.records,s.size+1,by simp [s.sized]⟩ : State).Recorded ⟨s.issued⟩ s.now :=
    List.mem_cons_self
  exact ⟨rfl, _, rfl, rfl, new,
    (accepts_iff _ _ _).mpr ⟨s.now, new, Nat.le_refl _, Nat.le_add_right _ _⟩⟩

end State

/-- What can change the ledger of a window whose system has a menu bar of its own. `Activation.Action`
has the same without the menu. -/
inductive Happening where
  | clock (time : Instant)
  | input (event : Event)
  /-- A row of the installed menu was chosen, and its command asks for the token. -/
  | choice (cause : Cause)

/-- Whether it is an action of the user, which alone issues a token. -/
def Happening.byUser : Happening → Bool
  | .clock _ => false
  | .input event => genuine event
  | .choice cause => cause.byUser

/-- The ledger afterwards. -/
def State.after (lim : Limits) (s : State) : Happening → State
  | .clock time => s.tick lim time
  | .input event => (s.observe event).1
  | .choice cause => (s.choose cause).1

/-- The ledger of a new window after all of these, the oldest first. -/
def State.history (lim : Limits) (all : List Happening) : State := all.foldl (·.after lim) .initial

end Activation
end LeanGtk

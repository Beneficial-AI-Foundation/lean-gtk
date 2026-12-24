import LeanGtk.Event.Input

/-! # Runtime activation records (Plan.md §3.3, §4.11 C-1)

Only the input side of the runtime advances this state. A token names an event,
never a time supplied by the application. The current clock and issuance records
belong to the runtime. The trace proof in App/Cmd relates them to the input history.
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

/-- Runtime state is external to the app model. Serial numbers are never recycled. -/
structure State where
  private mk ::
  now : Instant
  issued : Nat
  private records : List (UserActivation × Instant)

namespace State

/-- A new runtime has no outstanding authority. -/
def initial : State := ⟨0,0,[]⟩

/-- Advance the clock monotonically and forget expired records. Equal-to-deadline
tokens remain valid. A backward clock reading never extends a deadline. -/
def tick (s : State) (lim : Limits) (time : Instant) : State :=
  let now := max s.now time
  ⟨now, s.issued, s.records.filter fun entry => decide (now ≤ entry.2 + lim.activationWindow)⟩

/-- Issue one token per accepted user gesture, timestamped by the runtime. -/
def observe (s : State) (event : Event) : State × Option UserActivation :=
  if genuine event then
    let token := UserActivation.mk s.issued
    (⟨s.now, s.issued + 1, (token,s.now) :: s.records⟩, some token)
  else (s,none)

/-- A record ties an issued serial to its original timestamp. -/
def Recorded (s : State) (token : UserActivation) (time : Instant) : Prop :=
  (token,time) ∈ s.records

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
  unfold observe at *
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
  unfold observe
  rw [h]
  refine ⟨rfl, _, rfl, rfl, (accepts_iff _ _ _).mpr ⟨s.now, ?_, Nat.le_refl _, Nat.le_add_right _ _⟩⟩
  exact List.mem_cons_self

end State
end Activation
end LeanGtk

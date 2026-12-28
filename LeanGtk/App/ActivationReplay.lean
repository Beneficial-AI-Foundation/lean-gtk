import LeanGtk.App.Activation

/-! # Replay for a single window lifetime (Plan.md §4.11 C-1, review/PLAN.md §3b)

Use one chronological list per key and generation. The window runtime reserves
the global serial before a drain. A reservation can skip serials without giving
this window any of its siblings' records. Menu choices use the distinct
`Activation.Happening` channel. Relating this list to driver inputs and to the
portal's trace requires separate proofs.
-/

namespace LeanGtk.Activation.Trace

/-- Allocator synchronization, runtime clock samples and validated events. -/
inductive Action where
  | reserve (serial : Nat)
  | clock (time : Instant)
  | input (event : Event)

/-- Apply the corresponding production ledger operation. -/
def advance (lim : Limits) (s : State) : Action → State
  | .reserve n => s.reserve n
  | .clock t => s.tick lim t
  | .input e => (s.observe e).1

/-- Every lifetime begins without authority, including one reusing a key. -/
def replay (lim : Limits) (history : List Action) : State :=
  history.foldl (advance lim) State.initial

/-- An actual issuance position in this list, even after expiry. -/
def Mint (lim : Limits) (history : List Action) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre e post, history = pre ++ .input e :: post ∧ genuine e = true ∧
    ((replay lim pre).observe e).2 = some token ∧ (replay lim pre).now = time

variable {lim : Limits} {token : UserActivation} {time : Instant}

/-- The ledger installed by opening at time zero or by a later replacement. -/
theorem fresh (lim : Limits) (now : Instant) :
    replay lim [.clock now] = State.initial.tick lim now ∧
    (replay lim [.clock now]).now = now ∧ (replay lim [.clock now]).issued = 0 ∧
    ∀ token time, ¬ (replay lim [.clock now]).Recorded token time := by
  refine ⟨rfl,Nat.zero_max _,rfl,fun tok t h => ?_⟩
  exact State.initial_empty tok t (State.initial.tick_recorded lim now h)

/-- Replay a suffix directly from the prefix result. -/
theorem append (lim : Limits) (pre post : List Action) :
    replay lim (pre ++ post) = post.foldl (advance lim) (replay lim pre) :=
  List.foldl_append

/-- The ledger just after a single further action. -/
theorem snoc (lim : Limits) (pre : List Action) (a : Action) :
    replay lim (pre ++ [a]) = advance lim (replay lim pre) a := by
  rw [append]
  rfl

/-- A reservation takes the larger allocator value and never imports another
window's records, even if the supplied value is stale. -/
theorem reserve (lim : Limits) (pre : List Action) (n : Nat) :
    let prior := replay lim pre
    let next := replay lim (pre ++ [.reserve n])
    next.issued = max prior.issued n ∧ next.now = prior.now ∧
    (∀ tok t, next.Recorded tok t ↔ prior.Recorded tok t) ∧
    ∀ tok, next.accepts lim tok = prior.accepts lim tok := by
  rw [snoc]
  exact ⟨rfl,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩

/-- Backward samples cannot turn back time, recycle serials or revive records. -/
theorem clock (lim : Limits) (pre : List Action) (t : Instant) :
    let prior := replay lim pre
    let next := replay lim (pre ++ [.clock t])
    next.now = max prior.now t ∧ next.issued = prior.issued ∧
    ∀ tok atTime, next.Recorded tok atTime → prior.Recorded tok atTime := by
  rw [snoc]
  exact ⟨rfl,rfl,fun _ _ => State.tick_recorded _ lim t⟩

/-- Both counters are monotone across every prefix, including clock rollback,
synthetic events and reservations below the current serial. -/
theorem mono (lim : Limits) (pre post : List Action) :
    (replay lim pre).now ≤ (replay lim (pre ++ post)).now ∧
    (replay lim pre).issued ≤ (replay lim (pre ++ post)).issued := by
  rw [append]
  generalize replay lim pre = s
  induction post generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a rest ih =>
    have one : s.now ≤ (advance lim s a).now ∧ s.issued ≤ (advance lim s a).issued := by
      cases a with
      | reserve n => exact ⟨Nat.le_refl _,Nat.le_max_left _ _⟩
      | clock t => exact ⟨Nat.le_max_left _ _,Nat.le_refl _⟩
      | input e =>
        cases h : genuine e with
        | false => simp [advance,State.observe,h]
        | true => exact ⟨by rw [advance,State.observe,ite_eq_left h]; exact Nat.le_refl _,by
            rw [advance,(s.minted lim e h).1]
            exact Nat.le_succ _⟩
    have later := ih (advance lim s a)
    exact ⟨Nat.le_trans one.1 later.1,Nat.le_trans one.2 later.2⟩

/-- All earlier samples and reservations remain lower bounds. -/
theorem bounds (lim : Limits) (history : List Action) :
    (∀ t, Action.clock t ∈ history → t ≤ (replay lim history).now) ∧
    (∀ n, Action.reserve n ∈ history → n ≤ (replay lim history).issued) := by
  constructor
  · intro t h
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
    have later := (mono lim (pre ++ [.clock t]) post).1
    rw [List.append_assoc,List.singleton_append] at later
    exact Nat.le_trans (by rw [(clock lim pre t).1]; exact Nat.le_max_right _ _) later
  · intro n h
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
    have later := (mono lim (pre ++ [.reserve n]) post).2
    rw [List.append_assoc,List.singleton_append] at later
    exact Nat.le_trans (by rw [(reserve lim pre n).1]; exact Nat.le_max_right _ _) later

/-- An actual issuance consumes precisely the serial at this position. -/
theorem serial {pre : List Action} {e : Event} (g : genuine e = true)
    (hit : ((replay lim pre).observe e).2 = some token) :
    token.serial = (replay lim pre).issued ∧
    (replay lim (pre ++ [.input e])).issued = token.serial + 1 := by
  obtain ⟨inc,tok,eq,id,_⟩ := (replay lim pre).minted lim e g
  rw [hit] at eq
  cases Option.some.inj eq
  rw [snoc,advance,id,inc]
  exact ⟨rfl,rfl⟩

/-- Every issued serial stays strictly below the allocator, even when the
record has expired. The issuance time also precedes the final clock. -/
theorem Mint.bounds {history : List Action} (h : Mint lim history token time) :
    token.serial < (replay lim history).issued ∧ time ≤ (replay lim history).now := by
  obtain ⟨pre,e,post,rfl,g,hit,rfl⟩ := h
  have later := (mono lim (pre ++ [.input e]) post).2
  rw [(serial g hit).2,List.append_assoc,List.singleton_append] at later
  exact ⟨later,(mono lim pre _).1⟩

/-- An issuance after synchronization cannot use any serial below the
reservation, including serials never observed by this window. -/
theorem reserved_serial (lim : Limits) (pre rest : List Action) (n : Nat) (e : Event)
    (g : genuine e = true)
    (hit : ((replay lim (pre ++ .reserve n :: rest)).observe e).2 = some token) :
    n ≤ token.serial := by
  rw [(serial g hit).1]
  exact (bounds lim _).2 n (by simp)

/-- Appending work cannot erase the fact of an earlier issuance. -/
theorem Mint.append {history : List Action} (h : Mint lim history token time) (post : List Action) :
    Mint lim (history ++ post) token time := by
  obtain ⟨pre,e,rest,rfl,g,hit,stamp⟩ := h
  exact ⟨pre,e,rest ++ post,by rw [List.append_assoc]; rfl,g,hit,stamp⟩

/-- A stored record must originate at a genuine input in the same trace.
Neither a clock nor a reservation supplies a witness. -/
theorem recorded {history : List Action} (h : (replay lim history).Recorded token time) :
    Mint lim history token time := by
  suffices aux : ∀ rev : List Action, (replay lim rev.reverse).Recorded token time →
      Mint lim rev.reverse token time by
    simpa only [List.reverse_reverse] using aux history.reverse (by simpa using h)
  intro rev
  induction rev with
  | nil => exact fun seen => absurd seen (State.initial_empty _ _)
  | cons a rest ih =>
    rw [List.reverse_cons,snoc]
    intro seen
    cases a with
    | reserve n => exact (ih seen).append _
    | clock t => exact (ih (State.tick_recorded _ lim t seen)).append _
    | input e =>
      rcases State.observe_recorded _ e seen with old | ⟨g,hit,stamp⟩
      · exact (ih old).append _
      · exact ⟨_,e,[],rfl,g,hit,stamp.symm⟩

/-- Every recorded serial is below the next one, including after gaps. -/
theorem fresh_serial {history : List Action} (h : (replay lim history).Recorded token time) :
    token.serial < (replay lim history).issued :=
  (recorded h).bounds.1

private theorem samePrefix {left right xs ys : List Action} {e f : Event}
    (eq : left ++ .input e :: xs = right ++ .input f :: ys)
    (pre : left <+: right) (g : genuine e = true)
    (counters : (replay lim left).issued = (replay lim right).issued) : left = right := by
  obtain ⟨extra,rfl⟩ := pre
  cases extra with
  | nil => exact (List.append_nil _).symm
  | cons a rest =>
    rw [List.append_assoc] at eq
    obtain ⟨rfl,_⟩ := List.cons.inj (List.append_cancel_left eq)
    have later := (mono lim (left ++ [.input e]) rest).2
    rw [List.append_assoc,List.singleton_append,← counters,snoc,advance,
      ((replay lim left).minted lim e g).1] at later
    exact absurd later (Nat.not_succ_le_self _)

/-- Any two actual issuances of the same serial in a lifetime must be the
same list position, even if their input values and clock samples repeat. -/
theorem unique_position {left right xs ys : List Action} {e f : Event} {other : UserActivation}
    (eq : left ++ .input e :: xs = right ++ .input f :: ys)
    (g : genuine e = true) (hit : ((replay lim left).observe e).2 = some token)
    (g' : genuine f = true) (hit' : ((replay lim right).observe f).2 = some other)
    (same : token.serial = other.serial) :
    left = right ∧ e = f ∧ xs = ys := by
  rw [(serial g hit).1,(serial g' hit').1] at same
  have pre : left <+: right ++ .input f :: ys := ⟨_,eq⟩
  have equal : left = right := by
    rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append right _) with h | h
    · exact samePrefix eq h g same
    · exact (samePrefix eq.symm h g' same.symm).symm
  subst right
  obtain ⟨sameInput,tail⟩ := List.cons.inj (List.append_cancel_left eq)
  exact ⟨rfl,Action.input.inj sameInput,tail⟩

end LeanGtk.Activation.Trace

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

/-- Progress even when starting from an arbitrary incoming ledger. -/
theorem advance_mono (lim : Limits) (s : State) (a : Action) :
    s.now ≤ (advance lim s a).now ∧ s.issued ≤ (advance lim s a).issued := by
  cases a with
  | reserve n => exact ⟨Nat.le_refl _,Nat.le_max_left _ _⟩
  | clock t => exact ⟨Nat.le_max_left _ _,Nat.le_refl _⟩
  | input e =>
    cases h : genuine e with
    | false => simp [advance,State.observe,h]
    | true =>
      rw [advance,(s.minted lim e h).1,State.observe,ite_eq_left h]
      exact ⟨Nat.le_refl _,Nat.le_succ _⟩

/-- Neither time nor allocation can go backward during a budget. -/
theorem fold_mono (lim : Limits) (s : State) (xs : List Action) :
    s.now ≤ (xs.foldl (advance lim) s).now ∧ s.issued ≤ (xs.foldl (advance lim) s).issued := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a rest ih =>
    have one := advance_mono lim s a
    have later := ih (advance lim s a)
    exact ⟨Nat.le_trans one.1 later.1,Nat.le_trans one.2 later.2⟩

/-- Both counters are monotone across every prefix, including clock rollback,
synthetic events and reservations below the current serial. -/
theorem mono (lim : Limits) (pre post : List Action) :
    (replay lim pre).now ≤ (replay lim (pre ++ post)).now ∧
    (replay lim pre).issued ≤ (replay lim (pre ++ post)).issued := by
  rw [append]
  exact fold_mono lim _ _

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

-- An unexpired record survives the whole suffix, including backward ticks.
private theorem retain (s : State) (xs : List Action) (stored : s.Recorded token time)
    (live : (xs.foldl (advance lim) s).now ≤ time + lim.activationWindow) :
    (xs.foldl (advance lim) s).Recorded token time := by
  induction xs generalizing s with
  | nil => exact stored
  | cons a rest ih =>
    refine ih _ ?_ live
    cases a with
    | reserve n => exact stored
    | clock t =>
      have bound := Nat.le_trans (fold_mono lim (s.tick lim t) rest).1 live
      exact List.mem_filter.mpr ⟨stored,decide_eq_true bound⟩
    | input e =>
      rw [advance,State.observe]
      split
      · exact List.mem_cons_of_mem _ stored
      · exact stored

/-- The check succeeds exactly for an issuance in this lifetime whose
inclusive deadline has not passed. This also proves usability at equality. -/
theorem accepts_iff_mint (lim : Limits) (xs : List Action) (token : UserActivation) :
    (replay lim xs).accepts lim token = true ↔ ∃ t, Mint lim xs token t ∧
      t ≤ (replay lim xs).now ∧ (replay lim xs).now ≤ t + lim.activationWindow := by
  rw [State.accepts_iff]
  constructor
  · rintro ⟨t,h,live⟩
    exact ⟨t,recorded h,live⟩
  · rintro ⟨t,⟨pre,e,post,rfl,g,hit,rfl⟩,lo,hi⟩
    refine ⟨_,?_,lo,hi⟩
    let s := replay lim pre
    obtain ⟨_,tok,new,_,stored,_⟩ := s.choose_minted lim .mouse rfl
    rw [s.choose_observe e .mouse g rfl] at new stored
    rw [hit] at new
    cases Option.some.inj new
    rw [append,List.foldl_cons,advance] at hi ⊢
    exact retain _ _ stored hi

/-- One serial has just one issuance time, regardless of clock rollback. -/
theorem Mint.same_time {xs : List Action} {t : Instant} (h : Mint lim xs token time)
    (h' : Mint lim xs token t) : time = t := by
  obtain ⟨pre,e,post,rfl,g,hit,rfl⟩ := h
  obtain ⟨left,f,right,eq,g',hit',rfl⟩ := h'
  rw [(unique_position eq g hit g' hit' rfl).1]

/-- At and before the deadline the original token works. Beyond the deadline
a later issuance cannot make the old serial usable again. -/
theorem Mint.accepts_iff {xs : List Action} (h : Mint lim xs token time) :
    (replay lim xs).accepts lim token = true ↔
      (replay lim xs).now ≤ time + lim.activationWindow := by
  rw [accepts_iff_mint]
  constructor
  · rintro ⟨t,h',_,live⟩
    rw [h.same_time h']
    exact live
  · exact fun live => ⟨_,h,h.bounds.2,live⟩

/-- In an arbitrary budget a new record requires an actual input action at
an exact position. Its serial is between the incoming and outgoing counters. -/
theorem provenance (s : State) (xs : List Action)
    (stored : (xs.foldl (advance lim) s).Recorded token time) :
    s.Recorded token time ∨
      ∃ pre e post, xs = pre ++ .input e :: post ∧ genuine e = true ∧
        ((pre.foldl (advance lim) s).observe e).2 = some token ∧
        (pre.foldl (advance lim) s).now = time ∧
        s.issued ≤ token.serial ∧ token.serial < (xs.foldl (advance lim) s).issued := by
  induction xs generalizing s with
  | nil => exact .inl stored
  | cons a rest ih =>
    rcases ih (advance lim s a) stored with old | ⟨pre,e,post,eq,g,hit,stamp,lo,hi⟩
    · cases a with
      | reserve _ => exact .inl old
      | clock t => exact .inl (s.tick_recorded lim t old)
      | input e =>
        rcases s.observe_recorded e old with prior | ⟨g,hit,stamp⟩
        · exact .inl prior
        obtain ⟨inc,tok,eq,id,_⟩ := s.minted lim e g
        rw [hit] at eq
        cases Option.some.inj eq
        have bound := (fold_mono lim (s.observe e).1 rest).2
        rw [inc] at bound
        exact .inr ⟨[],e,rest,rfl,g,hit,stamp.symm,Nat.le_of_eq id.symm,id.symm ▸ bound⟩
    · exact .inr ⟨a :: pre,e,post,by rw [eq]; rfl,g,hit,stamp,
        Nat.le_trans (advance_mono lim s a).2 lo,hi⟩

private theorem input_time (lim : Limits) (s : State) (events : List Event) :
    ((events.map Action.input).foldl (advance lim) s).now = s.now := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rw [List.map_cons,List.foldl_cons,ih,advance,State.observe]
    split <;> rfl

/-- Every genuine position in a batch issues a token. Observations after
that position do not advance time, and a later check still succeeds through
the inclusive deadline. This direction requires no incoming invariant. -/
theorem input_mint (lim : Limits) (s : State) (pre : List Event) (e : Event) (post : List Event)
    (g : genuine e = true) :
    let prior := (pre.map Action.input).foldl (advance lim) s
    let out := ((pre ++ e :: post).map Action.input).foldl (advance lim) s
    ∃ token, (prior.observe e).2 = some token ∧ token.serial = prior.issued ∧
      s.issued ≤ token.serial ∧ token.serial < out.issued ∧
      out.Recorded token s.now ∧ out.accepts lim token = true ∧
      ∀ t, t ≤ s.now + lim.activationWindow → (out.tick lim t).accepts lim token = true := by
  intro prior out
  obtain ⟨inc,tok,hit,id,record,_⟩ := prior.choose_minted lim .mouse rfl
  rw [prior.choose_observe e .mouse g rfl] at inc hit record
  have same : prior.now = s.now := input_time _ _ _
  rw [same] at record
  have clock : out.now = s.now := input_time _ _ _
  have eq : out = (post.map Action.input).foldl (advance lim) (prior.observe e).1 := by
    simp only [out,List.map_append,List.foldl_append,List.map_cons,List.foldl_cons,advance,prior]
  have bound := (fold_mono lim (prior.observe e).1 (post.map Action.input)).2
  rw [← eq,inc] at bound
  have saved : out.Recorded tok s.now := by
    rw [eq]
    refine retain _ _ record ?_
    rw [← eq,clock]
    exact Nat.le_add_right _ _
  refine ⟨tok,hit,id,?_,?_,saved,?_,?_⟩
  · rw [id]
    exact (fold_mono lim s _).2
  · rw [id]
    exact bound
  · exact (State.accepts_iff _ _ _).mpr ⟨_,saved,by rw [clock]; exact Nat.le_refl _,by rw [clock]; exact Nat.le_add_right _ _⟩
  · intro t within
    have live : (out.tick lim t).now ≤ s.now + lim.activationWindow := by
      change max out.now t ≤ _
      rw [clock]
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _,within⟩
    exact (State.accepts_iff _ _ _).mpr ⟨s.now,
      List.mem_filter.mpr ⟨saved,decide_eq_true live⟩,
      Nat.le_trans (Nat.le_of_eq clock.symm) (Nat.le_max_left _ _),live⟩

/-- Recover the exact entry and its local offset for an occurrence in the
flat list. Equal event values at different positions need not be unique. -/
theorem split_occurrence {α β : Type} (f : α → List β)
    (xs : List α) (left right : List β) (event : β)
    (eq : xs.flatMap f = left ++ event :: right) :
    ∃ pre x post front back, xs = pre ++ x :: post ∧ f x = front ++ event :: back ∧
      left = pre.flatMap f ++ front ∧ right = back ++ post.flatMap f := by
  induction xs generalizing left with
  | nil => simp at eq
  | cons x xs ih =>
    have tail (rest : List β) (l : left = f x ++ rest)
        (r : xs.flatMap f = rest ++ event :: right) :
        ∃ pre y post front back, x :: xs = pre ++ y :: post ∧ f y = front ++ event :: back ∧
          left = pre.flatMap f ++ front ∧ right = back ++ post.flatMap f := by
      obtain ⟨pre,y,post,front,back,all,loc,before,after⟩ := ih rest r
      exact ⟨x :: pre,y,post,front,back,by rw [all]; rfl,loc,
        by rw [l,before,List.flatMap_cons,List.append_assoc],after⟩
    rw [List.flatMap_cons] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨rest,l,r⟩ | ⟨more,l,r⟩
    · exact tail rest l r
    cases more with
    | nil => exact tail [] (by simp [l]) r.symm
    | cons b bs =>
      obtain ⟨rfl,after⟩ := List.cons.inj r
      exact ⟨[],x,xs,left,bs,rfl,l,rfl,after⟩

end LeanGtk.Activation.Trace

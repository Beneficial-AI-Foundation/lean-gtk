import LeanGtk.App.HistoryFresh

/-! # One issuance per activation serial (review/PLAN.md §3b)

The global counter separates calls. Within one call, the validated
stream has a single full address and starts after a reservation. The
proof uses the actual allocator bound independently of ledger replay.
It therefore applies equally to expired records and retired generations.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}
  {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {c : Entry σ μ ε ρ lim → Contribution}

-- Split a specific issuance at a call boundary. The fresh case uses the
-- actual reservation before the input, not the preceding local counter.
private theorem mint_split {n : Nat} {c : Contribution} {o : Owner} {xs : List Action}
    {token : UserActivation} {time : Instant} (reserved : Reserved n c)
    (mint : Mint lim (xs ++ c.actions o) token time) :
    Mint lim xs token time ∨ (n ≤ token.serial ∧ ∃ e, Action.input e ∈ c.actions o) := by
  obtain ⟨pre,e,post,eq,g,hit,stamp⟩ := mint
  rcases List.append_eq_append_iff.mp eq with ⟨localPre,rfl,pos⟩ | ⟨tail,rfl,pos⟩
  · have inside : Action.input e ∈ c.actions o := by simp [pos]
    obtain ⟨rest,head⟩ := (reserved _ _ inside).1
    rw [head] at pos
    cases localPre with
    | nil => simp at pos
    | cons first more =>
      simp only [List.cons_append,List.cons.injEq] at pos
      rw [← pos.1] at hit
      exact .inr ⟨reserved_serial lim xs more n e g hit,e,inside⟩
  · cases tail with
    | nil =>
      simp only [List.nil_append] at pos
      have inside : Action.input e ∈ c.actions o := by simp [← pos]
      obtain ⟨rest,head⟩ := (reserved _ _ inside).1
      rw [head] at pos
      cases pos
    | cons first more =>
      simp only [List.cons_append,List.cons.injEq] at pos
      exact .inl ⟨pre,e,more,by rw [← pos.1],g,hit,stamp⟩

private def Exclusive (lim : Limits) (history : Owner → List Action) : Prop :=
  ∀ {o q : Owner} {a b : UserActivation} {t u : Instant},
    Mint lim (history o) a t → Mint lim (history q) b u → a.serial = b.serial → o = q

private theorem exclusive (run : Calls c m entries) : Exclusive lim (traceBy c entries) := by
  induction run with
  | start init =>
    intro o _ _ _ _ _ mint
    have low := (Calls.start init).minted_below mint
    rw [init.serial] at low
    exact False.elim (Nat.not_lt_zero _ low)
  | call run sound ih =>
    intro o q a b t u left right same
    simp only [traceBy,List.flatMap_append,List.flatMap_singleton] at left right
    rcases mint_split sound.reserved left with old | ⟨lower,e,inside⟩ <;>
      rcases mint_split sound.reserved right with before | ⟨later,f,also⟩
    · exact ih old before same
    · have upper := run.minted_below (o := o) old
      omega
    · have upper := run.minted_below (o := q) before
      omega
    · exact (sound.reserved _ _ inside).2 _ _ also
  | quiet _ _ ih => exact ih

variable {o q : Owner} {a b : UserActivation} {t u : Instant}

/-- Equal serials imply the same full owner and the same action position,
even with indistinguishable repeated inputs or equal clock samples. -/
theorem Calls.unique_position (run : Calls c m entries)
    {left right xs ys : List Action} {e f : Event}
    (first : traceBy c entries o = left ++ .input e :: xs)
    (second : traceBy c entries q = right ++ .input f :: ys)
    (g : Activation.genuine e = true) (issued : ((replay lim left).observe e).2 = some a)
    (h : Activation.genuine f = true) (other : ((replay lim right).observe f).2 = some b)
    (same : a.serial = b.serial) :
    o = q ∧ left = right ∧ e = f ∧ xs = ys ∧ a = b := by
  have owner : o = q := exclusive run ⟨_,_,_,first,g,issued,rfl⟩
    ⟨_,_,_,second,h,other,rfl⟩ same
  subst q
  obtain ⟨rfl,rfl,rfl⟩ := Activation.Trace.unique_position (first.symm.trans second)
    g issued h other same
  exact ⟨rfl,rfl,rfl,rfl,Option.some.inj (issued.symm.trans other)⟩

/-- Historical mints with equal serials agree on the complete address,
the actual token and its original time. Neither mint needs to be live. -/
theorem Calls.mint_unique (run : Calls c m entries)
    (first : Mint lim (traceBy c entries o) a t)
    (second : Mint lim (traceBy c entries q) b u)
    (same : a.serial = b.serial) : o = q ∧ a = b ∧ t = u := by
  obtain ⟨left,e,xs,pos,g,issued,rfl⟩ := first
  obtain ⟨right,f,ys,other,h,produced,rfl⟩ := second
  obtain ⟨owner,rfl,_,_,token⟩ := run.unique_position pos other g issued h produced same
  exact ⟨owner,token,rfl⟩

/-- An old serial can be accepted by replay only in the original lifetime
and through the inclusive deadline. No live storage or ledger equality is
assumed. Actual command authorization additionally requires the live ledger. -/
theorem Calls.mint_scope (run : Calls c m entries)
    (first : Mint lim (traceBy c entries o) a t)
    (target : Owner) :
    let state := replay lim (traceBy c entries target)
    state.accepts lim a = true ↔ o = target ∧ state.now ≤ t + lim.activationWindow := by
  dsimp only
  constructor
  · intro accepted
    obtain ⟨_,mint,_,live⟩ := (Activation.Trace.accepts_iff_mint _ _ _).mp accepted
    obtain ⟨eq,_,rfl⟩ := run.mint_unique first mint rfl
    exact ⟨eq,live⟩
  · rintro ⟨rfl,live⟩
    exact first.accepts_iff.mpr live

/-- An exact call in the global history and an exact action inside its
contribution. Silent calls are retained on both sides. -/
structure Position (σ μ ε ρ : Type) (lim : Limits) where
  before : List (Entry σ μ ε ρ lim)
  call : Entry σ μ ε ρ lim
  after : List (Entry σ μ ε ρ lim)
  left : List Action
  event : Event
  right : List Action

/-- Check one issuance against the contributions `c` of any launch. `Position.Issues` is this for an
ordinary and a class-only application (`Position.Issues.by`). -/
structure Position.IssuesBy (c : Entry σ μ ε ρ lim → Contribution)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (a : UserActivation) (t : Instant)
    (pos : Position σ μ ε ρ lim) : Prop where
  calls : entries = pos.before ++ pos.call :: pos.after
  actions : (c pos.call).actions o =
    pos.left ++ .input pos.event :: pos.right
  genuine : Activation.genuine pos.event = true
  issued : ((replay lim (traceBy c pos.before o ++ pos.left)).observe
    pos.event).2 = some a
  stamp : (replay lim (traceBy c pos.before o ++ pos.left)).now = t

/-- Check one issuance against the actual recorded call arguments. -/
structure Position.Issues (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (a : UserActivation) (t : Instant)
    (pos : Position σ μ ε ρ lim) : Prop where
  calls : entries = pos.before ++ pos.call :: pos.after
  actions : (pos.call.contribution profile mode p cfg serialize).actions o =
    pos.left ++ .input pos.event :: pos.right
  genuine : Activation.genuine pos.event = true
  issued : ((replay lim (traceActions profile mode p cfg serialize pos.before o ++ pos.left)).observe
    pos.event).2 = some a
  stamp : (replay lim (traceActions profile mode p cfg serialize pos.before o ++ pos.left)).now = t

variable {pos other : Position σ μ ε ρ lim}

/-- The general form of `Position.Issues`. -/
theorem Position.Issues.by (h : pos.Issues profile mode p cfg serialize entries o a t) :
    pos.IssuesBy (Entry.contribution profile mode p cfg serialize) entries o a t :=
  ⟨h.calls,h.actions,h.genuine,h.issued,h.stamp⟩

/-- And back. -/
theorem Position.IssuesBy.issues
    (h : pos.IssuesBy (Entry.contribution profile mode p cfg serialize) entries o a t) :
    pos.Issues profile mode p cfg serialize entries o a t :=
  ⟨h.calls,h.actions,h.genuine,h.issued,h.stamp⟩

/-- Flattening a call position retains its event and both exact action lists. -/
theorem Position.IssuesBy.flatten (h : pos.IssuesBy c entries o a t) :
    traceBy c entries o =
      (traceBy c pos.before o ++ pos.left) ++
        .input pos.event :: (pos.right ++ traceBy c pos.after o) := by
  simp only [traceBy,h.calls,List.flatMap_append,List.flatMap_cons,h.actions,
    List.append_assoc,List.cons_append]

/-- Every call witness is an actual mint, independently of later expiry. -/
theorem Position.IssuesBy.mint (h : pos.IssuesBy c entries o a t) :
    Mint lim (traceBy c entries o) a t :=
  ⟨_,_,_,h.flatten,h.genuine,h.issued,h.stamp⟩

private theorem locate {α : Type} (f : α → List Action) (xs : List α)
    (left : List Action) (e : Event) (right : List Action)
    (hit : xs.flatMap f = left ++ .input e :: right) :
    ∃ pre x post localLeft localRight, xs = pre ++ x :: post ∧
      f x = localLeft ++ .input e :: localRight ∧ left = pre.flatMap f ++ localLeft := by
  induction xs generalizing left with
  | nil => simp at hit
  | cons a xs ih =>
    rw [List.flatMap_cons] at hit
    have later (rest : List Action) (eq : left = f a ++ rest)
        (tail : xs.flatMap f = rest ++ .input e :: right) :
        ∃ pre x post localLeft localRight, a :: xs = pre ++ x :: post ∧
          f x = localLeft ++ .input e :: localRight ∧ left = pre.flatMap f ++ localLeft := by
      obtain ⟨pre,x,post,l,r,hx,hf,hl⟩ := ih rest tail
      exact ⟨a :: pre,x,post,l,r,by rw [hx]; rfl,hf,by simp [eq,hl]⟩
    rcases List.append_eq_append_iff.mp hit with ⟨rest,eq,tail⟩ | ⟨rest,eq,tail⟩
    · exact later rest eq tail
    cases rest with
    | nil =>
      simp only [List.append_nil] at eq
      exact later [] (by simp [eq]) tail.symm
    | cons first rest =>
      rw [List.cons_append,List.cons.injEq] at tail
      exact ⟨[],a,xs,left,rest,rfl,by rw [eq,tail.1],rfl⟩

/-- A mint in the reconstructed action list always has a call position.
The position is recovered from the split at its issuance, not by looking
up the input value, which may occur more than once. -/
theorem mint_position_by (mint : Mint lim (traceBy c entries o) a t) :
    ∃ pos, Position.IssuesBy c entries o a t pos := by
  obtain ⟨left,e,right,hit,g,issued,stamp⟩ := mint
  unfold traceBy at hit
  obtain ⟨pre,call,post,l,r,calls,actions,eq⟩ := locate _ _ _ _ _ hit
  rw [eq] at issued stamp
  exact ⟨⟨pre,call,post,l,e,r⟩,calls,actions,g,issued,stamp⟩

-- Flattening can erase silent calls. Crossing a call containing this
-- input still strictly increases the offset of every later position.
private theorem Position.IssuesBy.before_prefix
    (h : pos.IssuesBy c entries o a t)
    (eq : traceBy c pos.before o ++ pos.left =
      traceBy c other.before o ++ other.left)
    {tail : List (Entry σ μ ε ρ lim)} (later : other.before = pos.before ++ tail)
    (order : pos.call :: pos.after = tail ++ other.call :: other.after) :
    pos.before = other.before := by
  cases tail with
  | nil => simp [later]
  | cons call tail =>
    simp only [List.cons_append,List.cons.injEq] at order
    rw [later,← order.1] at eq
    simp only [traceBy,List.flatMap_append,List.flatMap_cons,h.actions,
      List.append_assoc,List.cons_append] at eq
    have lengths := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at lengths
    omega

/-- Equal historical serials select the same global call, the same
generation and the same local event position inside the call. -/
theorem Calls.unique_entry (run : Calls c m entries)
    (first : pos.IssuesBy c entries o a t)
    (second : other.IssuesBy c entries q b u)
    (same : a.serial = b.serial) :
    o = q ∧ pos = other ∧ a = b ∧ t = u := by
  obtain ⟨rfl,eq,event,_,token⟩ := run.unique_position first.flatten second.flatten
    first.genuine first.issued second.genuine second.issued same
  have before : pos.before = other.before := by
    rcases List.append_eq_append_iff.mp (first.calls.symm.trans second.calls) with
      ⟨_,later,order⟩ | ⟨_,later,order⟩
    · exact first.before_prefix eq later order
    · exact (second.before_prefix eq.symm later order).symm
  have stamp := (run.mint_unique first.mint second.mint same).2.2
  refine ⟨rfl,?_,token,stamp⟩
  have calls := first.calls.symm.trans second.calls
  rw [before] at calls eq
  obtain ⟨call,after⟩ := List.cons.inj (List.append_cancel_left calls)
  have left := List.append_cancel_left eq
  have actions := first.actions
  rw [call,second.actions,left,event] at actions
  have right := (List.cons.inj (List.append_cancel_left actions)).2
  cases pos
  cases other
  simp_all only

/-- Cross-window uniqueness includes a common witness in the original
call list and uniqueness against every other position for that serial.
All terms refer to trace actions, including those of retired lifetimes. -/
theorem Calls.serial_unique_across_windows (run : Calls c m entries)
    (first : Mint lim (traceBy c entries o) a t)
    (second : Mint lim (traceBy c entries q) b u)
    (same : a.serial = b.serial) :
    o = q ∧ a = b ∧ t = u ∧
    ∃ pos, Position.IssuesBy c entries o a t pos ∧
      Position.IssuesBy c entries q b u pos ∧
      ∀ owner token time other,
        Position.IssuesBy c entries owner token time other →
        a.serial = token.serial → owner = o ∧ other = pos ∧ token = a ∧ time = t := by
  obtain ⟨rfl,rfl,rfl⟩ := run.mint_unique first second same
  obtain ⟨pos,h⟩ := mint_position_by first
  exact ⟨rfl,rfl,rfl,pos,h,h,fun _ _ _ _ k eq => run.unique_entry k h eq.symm⟩

variable {earlier later : List (Entry σ μ ε ρ lim)}

/-- Prefix extension does not change the call, its owner or its local
action offset. Only the later calls are appended. -/
theorem Position.IssuesBy.append
    (h : pos.IssuesBy c earlier o a t)
    (tail : List (Entry σ μ ε ρ lim)) :
    Position.IssuesBy c (earlier ++ tail) o a t
      {pos with after := pos.after ++ tail} := by
  refine ⟨?_,h.actions,h.genuine,h.issued,h.stamp⟩
  simp only [h.calls,List.append_assoc,List.cons_append]

/-- Mints witnessed at two arbitrary prefixes of the same run identify
the same call and action, even if storage or authority expired between
the observations. No replay ledger of either prefix is assumed live. -/
theorem Calls.unique_prefix (run : Calls c m entries)
    (left : earlier <+: entries) (right : later <+: entries)
    (first : pos.IssuesBy c earlier o a t)
    (second : other.IssuesBy c later q b u)
    (same : a.serial = b.serial) :
    o = q ∧ a = b ∧ t = u ∧ pos.before = other.before ∧ pos.call = other.call ∧
      pos.left = other.left ∧ pos.event = other.event ∧ pos.right = other.right := by
  obtain ⟨xs,hx⟩ := left
  obtain ⟨ys,hy⟩ := right
  have early := first.append xs
  have late := second.append ys
  rw [hx] at early
  rw [hy] at late
  obtain ⟨owner,eq,token,stamp⟩ := run.unique_entry early late same
  rw [Position.mk.injEq] at eq
  exact ⟨owner,token,stamp,eq.1,eq.2.1,eq.2.2.2⟩

/-- Zero-based index among the validator's events. Reservations, the
input clock sample and publication clocks are not events. -/
def Position.eventIndex (pos : Position σ μ ε ρ lim) : Nat :=
  (pos.left.filterMap eventOf?).length

/-- The exact position identifies the original validator index and the
same addressed occurrence in the reported output, even when the batch
contains repairs or repeated equal events. -/
theorem Calls.issued_event (run : Calls c m entries)
    (issue : pos.IssuesBy c entries o a t) :
    ∃ prior raw w out, pos.call.prior = some prior ∧ prior.state.windows[o]? = some w ∧
      pos.call.report? = some out ∧
      ((pos.call.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
       (pos.call.stage = .resume out ∧ prior.turn? = some (o,.native raw,w))) ∧
      (Validator.run lim w.host.route.stream [raw]).events[pos.eventIndex]? = some pos.event ∧
      out.events[pos.eventIndex]? = some (o,pos.event) := by
  have inside : Action.input pos.event ∈ (c pos.call).actions o := by rw [issue.actions]; simp
  obtain ⟨prior,raw,w,out,source,stored,report,address,batch,events⟩ :=
    run.reported (o := o) (by rw [issue.calls]; simp) inside
  refine ⟨prior,raw,w,out,source,stored,report,address,?_⟩
  rw [issue.actions,List.filterMap_append,List.filterMap_cons] at batch
  simp [events,← batch,eventOf?,Position.eventIndex]

/-! ### An ordinary and a class-only application -/

/-- Equal serials imply the same full owner and the same action position,
even with indistinguishable repeated inputs or equal clock samples. -/
theorem Run.unique_position (run : Run profile p cfg mode serialize m entries)
    {left right xs ys : List Action} {e f : Event}
    (first : traceActions profile mode p cfg serialize entries o = left ++ .input e :: xs)
    (second : traceActions profile mode p cfg serialize entries q = right ++ .input f :: ys)
    (g : Activation.genuine e = true) (issued : ((replay lim left).observe e).2 = some a)
    (h : Activation.genuine f = true) (other : ((replay lim right).observe f).2 = some b)
    (same : a.serial = b.serial) :
    o = q ∧ left = right ∧ e = f ∧ xs = ys ∧ a = b := run.calls.unique_position first second g issued h other same

/-- Historical mints with equal serials agree on the complete address,
the actual token and its original time. Neither mint needs to be live. -/
theorem Run.mint_unique (run : Run profile p cfg mode serialize m entries)
    (first : Mint lim (traceActions profile mode p cfg serialize entries o) a t)
    (second : Mint lim (traceActions profile mode p cfg serialize entries q) b u)
    (same : a.serial = b.serial) : o = q ∧ a = b ∧ t = u := run.calls.mint_unique first second same

/-- An old serial can be accepted by replay only in the original lifetime
and through the inclusive deadline. No live storage or ledger equality is
assumed. Actual command authorization additionally requires the live ledger. -/
theorem Run.mint_scope (run : Run profile p cfg mode serialize m entries)
    (first : Mint lim (traceActions profile mode p cfg serialize entries o) a t)
    (target : Owner) :
    let state := replay lim (traceActions profile mode p cfg serialize entries target)
    state.accepts lim a = true ↔ o = target ∧ state.now ≤ t + lim.activationWindow :=
  run.calls.mint_scope first target

/-- Flattening a call position retains its event and both exact action lists. -/
theorem Position.Issues.flatten (h : pos.Issues profile mode p cfg serialize entries o a t) :
    traceActions profile mode p cfg serialize entries o =
      (traceActions profile mode p cfg serialize pos.before o ++ pos.left) ++
        .input pos.event :: (pos.right ++ traceActions profile mode p cfg serialize pos.after o) :=
  h.by.flatten

/-- Every call witness is an actual mint, independently of later expiry. -/
theorem Position.Issues.mint (h : pos.Issues profile mode p cfg serialize entries o a t) :
    Mint lim (traceActions profile mode p cfg serialize entries o) a t := h.by.mint

/-- A mint in the reconstructed action list always has a call position.
The position is recovered from the split at its issuance, not by looking
up the input value, which may occur more than once. -/
theorem mint_position (mint : Mint lim (traceActions profile mode p cfg serialize entries o) a t) :
    ∃ pos, Position.Issues profile mode p cfg serialize entries o a t pos :=
  let ⟨pos,h⟩ := mint_position_by mint
  ⟨pos,h.issues⟩

/-- Equal historical serials select the same global call, the same
generation and the same local event position inside the call. -/
theorem Run.unique_entry (run : Run profile p cfg mode serialize m entries)
    (first : pos.Issues profile mode p cfg serialize entries o a t)
    (second : other.Issues profile mode p cfg serialize entries q b u)
    (same : a.serial = b.serial) :
    o = q ∧ pos = other ∧ a = b ∧ t = u :=
  run.calls.unique_entry first.by second.by same

/-- Cross-window uniqueness includes a common witness in the original
call list and uniqueness against every other position for that serial.
All terms refer to trace actions, including those of retired lifetimes. -/
theorem Run.serial_unique_across_windows (run : Run profile p cfg mode serialize m entries)
    (first : Mint lim (traceActions profile mode p cfg serialize entries o) a t)
    (second : Mint lim (traceActions profile mode p cfg serialize entries q) b u)
    (same : a.serial = b.serial) :
    o = q ∧ a = b ∧ t = u ∧
    ∃ pos, Position.Issues profile mode p cfg serialize entries o a t pos ∧
      Position.Issues profile mode p cfg serialize entries q b u pos ∧
      ∀ owner token time other,
        Position.Issues profile mode p cfg serialize entries owner token time other →
        a.serial = token.serial → owner = o ∧ other = pos ∧ token = a ∧ time = t := by
  obtain ⟨x,y,z,pos,h,k,rest⟩ := run.calls.serial_unique_across_windows first second same
  exact ⟨x,y,z,pos,h.issues,k.issues,fun _ _ _ _ l => rest _ _ _ _ l.by⟩

/-- Prefix extension does not change the call, its owner or its local
action offset. Only the later calls are appended. -/
theorem Position.Issues.append
    (h : pos.Issues profile mode p cfg serialize earlier o a t)
    (tail : List (Entry σ μ ε ρ lim)) :
    Position.Issues profile mode p cfg serialize (earlier ++ tail) o a t
      {pos with after := pos.after ++ tail} :=
  (h.by.append tail).issues

/-- Mints witnessed at two arbitrary prefixes of the same run identify
the same call and action, even if storage or authority expired between
the observations. No replay ledger of either prefix is assumed live. -/
theorem Run.unique_prefix (run : Run profile p cfg mode serialize m entries)
    (left : earlier <+: entries) (right : later <+: entries)
    (first : pos.Issues profile mode p cfg serialize earlier o a t)
    (second : other.Issues profile mode p cfg serialize later q b u)
    (same : a.serial = b.serial) :
    o = q ∧ a = b ∧ t = u ∧ pos.before = other.before ∧ pos.call = other.call ∧
      pos.left = other.left ∧ pos.event = other.event ∧ pos.right = other.right :=
  run.calls.unique_prefix left right first.by second.by same

/-- The exact position identifies the original validator index and the
same addressed occurrence in the reported output, even when the batch
contains repairs or repeated equal events. -/
theorem Run.issued_event (run : Run profile p cfg mode serialize m entries)
    (issue : pos.Issues profile mode p cfg serialize entries o a t) :
    ∃ prior raw w out, pos.call.prior = some prior ∧ prior.state.windows[o]? = some w ∧
      pos.call.report? = some out ∧
      ((pos.call.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
       (pos.call.stage = .resume out ∧ prior.turn? = some (o,.native raw,w))) ∧
      (Validator.run lim w.host.route.stream [raw]).events[pos.eventIndex]? = some pos.event ∧
      out.events[pos.eventIndex]? = some (o,pos.event) :=
  run.calls.issued_event issue.by

end LeanGtk.Windows.History

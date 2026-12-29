import LeanGtk.App.NativeHistory
import LeanGtk.App.ScopedHistory

/-! # The paste key behind a field paste, on the native drivers (Plan.md §4.11 C-1, review/PLAN.md §2c)

A native driver has one window, and its runtime asks for the paste of a text field with a receipt. The receipt
has a ticket. This file finds the budget that asked for it, in any `Run` of a driver: its input was the paste
key, in a text field without an open composition.

The driver has no part in this. A budget of a group of pointer events or of a lost device asks for nothing, and
between two budgets the driver keeps the paste that waits (`Between.paste`). -/

namespace LeanGtk.Runtime.Native

variable {σ μ ε ρ : Type} {lim : Limits} {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim}
  {s : State σ μ lim} {saved : Option Scale} {entries : List (Entry σ μ ε ρ lim)}

/-- The tickets of the field pastes that a budget hands to the host. -/
def Entry.pastes (e : Entry σ μ ε ρ lim) : List Nat :=
  e.output.records.filterMap (·.request.ticket?)

/-- The budget that asked for the paste of a text field with this ticket. No such paste waited before it, and it
has waited before each budget since then. Its input was the paste key. A text field without an open composition
had the keyboard, and the ticket is the next one that the router had to give. `turn` is the number of the
budgets before that one. -/
def Pressed (entries : List (Entry σ μ ε ρ lim)) (ticket turn : Nat) : Prop :=
  ∃ pre e post key field, entries = pre ++ e :: post ∧ pre.length = turn ∧
    e.feed = .input (.native (.key key)) ∧ Route.fieldChord key = some .paste ∧
    e.prior.host.route.liveField = some field ∧ field.text.composing = false ∧
    ticket = e.prior.host.route.tickets ∧ e.prior.paste ≠ some ticket ∧
    ∀ x ∈ post, x.prior.paste = some ticket

/-- One budget only is the one that asked for this paste. -/
theorem Pressed.unique {ticket i j : Nat} (one : Pressed entries ticket i) (two : Pressed entries ticket j) :
    i = j := by
  obtain ⟨_,_,_,_,_,split,rfl,_,_,_,_,_,new,kept⟩ := one
  obtain ⟨_,_,_,_,_,split',rfl,_,_,_,_,_,new',kept'⟩ := two
  exact congrArg List.length (Windows.Restricted.Scoped.one_start split split' new new' kept kept').1

private theorem Pressed.later {ticket turn : Nat} (h : Pressed entries ticket turn) {e : Entry σ μ ε ρ lim}
    (waits : e.prior.paste = some ticket) : Pressed (entries ++ [e]) ticket turn := by
  obtain ⟨pre,x,post,key,field,split,len,rest,chord,live,free,next,new,kept⟩ := h
  refine ⟨pre,x,post ++ [e],key,field,by rw [split]; simp,len,rest,chord,live,free,next,new,fun y mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact kept y mem
  · cases List.mem_singleton.mp mem; exact waits

/-- A budget asks for a paste only for the paste key. Every other feed asks for none. -/
theorem Feed.reads (p : Program σ μ ε ρ) (s : State σ μ lim) (f : Feed μ ρ) {ticket : Nat}
    (h : ticket ∈ (f.incoming p s).reads) :
    ticket = s.host.route.tickets ∧ ∃ key field, f = .input (.native (.key key)) ∧
      Route.fieldChord key = some .paste ∧ s.host.route.liveField = some field ∧
      field.text.composing = false := by
  cases f with
  | group raw => exact (List.not_mem_nil h).elim
  | lost => exact (List.not_mem_nil h).elim
  | input i =>
    obtain ⟨clip,mem,eq⟩ := List.mem_filterMap.mp h
    cases clip with
    | write => cases eq
    | read t =>
      cases eq
      cases i with
      | native raw =>
        obtain ⟨same,k,f,rfl,chord,live,free⟩ := Route.native_reads _
          (s.host.route.arm s.stagedDrag) _ raw ticket mem
        rw [Route.State.arm_liveField] at live
        exact ⟨same.trans (by unfold Route.State.arm; repeat' split <;> rfl),k,f,rfl,chord,live,free⟩
      | clock now => exact (List.not_mem_nil (Host.clock_clips .. ▸ mem)).elim
      | pasted ticket text =>
        have none : (receiveInput p s (.pasted ticket text)).clips = [] :=
          (Route.pasted_activation _ _ ticket text).2
        exact (List.not_mem_nil (none ▸ mem)).elim
      | scale value =>
        have none : (receiveInput p s (.scale value)).clips = [] := by
          unfold receiveInput State.heed
          dsimp only
          repeat' split
          all_goals rfl
        exact (List.not_mem_nil (none ▸ mem)).elim
      | _ => exact (List.not_mem_nil mem).elim

/-- The key in such a field does ask, unless it only repeats while a paste waits. -/
theorem Feed.asks (p : Program σ μ ε ρ) (s : State σ μ lim) {key : KeyEvent} {field}
    (chord : Route.fieldChord key = some .paste) (live : s.host.route.liveField = some field)
    (free : field.text.composing = false) (ready : key.repeat = false ∨ s.host.route.pasting = none) :
    ((Feed.input (.native (.key key)) : Feed μ ρ).incoming p s).reads = [s.host.route.tickets] := by
  have same : (s.host.route.arm s.stagedDrag).pasting = s.host.route.pasting ∧
      (s.host.route.arm s.stagedDrag).tickets = s.host.route.tickets := by
    unfold Route.State.arm
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  have clips := congrArg Route.Output.clips (Route.native_field_paste (Host.routing s.cfg.host s.subscriptions)
    (s.host.route.arm s.stagedDrag) s.host.clock.now key field chord
    ((Route.State.arm_liveField ..).trans live) free (by rw [same.1]; exact ready))
  rw [same.2] at clips
  exact congrArg (List.filterMap fun | .read ticket => some ticket | .write .. => none) clips

/-- What a budget hands over, and what waits after it. One paste is open: that of this input, or else the one
that waited. It is handed over once no command waits. -/
theorem Entry.Actual.pastes {e : Entry σ μ ε ρ lim} (h : e.Actual mode p) :
    e.pastes = (if e.output.retryCommands.isEmpty then
      (openPaste e.prior (e.feed.incoming p e.prior)).toList else []) ∧
    e.result.paste = if e.output.retryCommands.isEmpty then none
      else openPaste e.prior (e.feed.incoming p e.prior) := by
  have r := finish_receipts mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host
  have eq : finish (e.feed.incoming p e.prior) (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host)
      (publish mode p (e.feed.incoming p e.prior)
        (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host)) = (e.result,e.output) := h
  dsimp only at r
  rw [eq] at r
  obtain ⟨retry,records,waits⟩ := r
  dsimp only at retry records waits
  rw [retry]
  refine ⟨?_,waits⟩
  have own : (update mode p e.prior (e.feed.incoming p e.prior) e.commands e.feed.host).issued.records.filterMap
      (·.request.ticket?) = [] :=
    List.filterMap_eq_nil_iff.mpr fun r mem => Commands.run_ticket _ _ _ _ _ r mem
  unfold Entry.pastes
  rw [records,List.filterMap_append,own,List.nil_append,List.filterMap_map]
  exact List.filterMap_some

private theorem opened {e : Entry σ μ ε ρ lim} {ticket : Nat}
    (old : e.prior.paste = some ticket → ∃ turn, Pressed entries ticket turn)
    (now : openPaste e.prior (e.feed.incoming p e.prior) = some ticket) :
    ∃ turn, Pressed (entries ++ [e]) ticket turn := by
  by_cases waits : e.prior.paste = some ticket
  · obtain ⟨turn,h⟩ := old waits
    exact ⟨turn,h.later waits⟩
  · unfold openPaste at now
    cases last : (e.feed.incoming p e.prior).reads.getLast? with
    | none => rw [last] at now; exact (waits now).elim
    | some t =>
      rw [last] at now
      cases (Option.some.inj now : t = ticket)
      obtain ⟨next,key,field,fed,chord,live,free⟩ := Feed.reads p e.prior e.feed (List.mem_of_getLast? last)
      exact ⟨_,entries,e,[],key,field,rfl,rfl,fed,chord,live,free,next,waits,fun _ no => (List.not_mem_nil no).elim⟩

private theorem given {e : Entry σ μ ε ρ lim} (actual : e.Actual mode p)
    (old : ∀ ticket, e.prior.paste = some ticket → ∃ turn, Pressed entries ticket turn) :
    (∀ ticket, e.result.paste = some ticket → ∃ turn, Pressed (entries ++ [e]) ticket turn) ∧
    ∀ ticket ∈ e.pastes, e.pastes = [ticket] ∧ e.result.paste = none ∧
      ∃ turn, Pressed (entries ++ [e]) ticket turn := by
  obtain ⟨now,waits⟩ := actual.pastes
  cases idle : e.output.retryCommands.isEmpty with
  | false =>
    rw [idle] at now waits
    refine ⟨fun ticket h => opened (old ticket) (waits.symm.trans h),fun ticket mem => ?_⟩
    rw [now] at mem
    exact (List.not_mem_nil mem).elim
  | true =>
    rw [idle] at now waits
    refine ⟨fun ticket h => ?_,fun ticket mem => ?_⟩
    · rw [waits] at h; cases h
    · rw [now] at mem ⊢
      have is := Option.mem_toList.mp mem
      exact ⟨by rw [is]; rfl,waits,opened (old ticket) is⟩

/-- Each paste that a budget hands over, and the one that waits after the run, has the budget that asked for it.
A budget hands over one paste at most, and then none waits. -/
private theorem Run.known (run : Run mode p cfg s saved entries) :
    (∀ ticket, s.paste = some ticket → ∃ turn, Pressed entries ticket turn) ∧
    (∀ e, entries.getLast? = some e → s.paste = e.result.paste) ∧
    ∀ pre e post, entries = pre ++ e :: post →
      (∀ ticket ∈ e.pastes, e.pastes = [ticket] ∧ e.result.paste = none ∧
        ∃ turn, Pressed (pre ++ [e]) ticket turn) ∧
      ∀ x, post.head? = some x → x.prior.paste = e.result.paste := by
  induction run with
  | @start e t saved _ prior _ _ actual after _ =>
    have h := given (entries := []) actual (fun ticket no => by rw [prior] at no; cases no)
    refine ⟨fun ticket waits => h.1 ticket (after.paste.symm.trans waits),
      fun _ is => by cases is; exact after.paste,fun pre x post split => ?_⟩
    rcases List.append_eq_singleton_iff.mp split.symm with ⟨rfl,eq⟩ | ⟨_,no⟩
    · cases eq; exact ⟨h.2,fun _ no => by cases no⟩
    · cases no
  | @step s saved entries mid t next e _ between _ _ actual after _ ih =>
    obtain ⟨waits,last,before⟩ := ih
    have h := given actual fun ticket now => waits ticket (between.paste.symm.trans now)
    refine ⟨fun ticket now => h.1 ticket (after.paste.symm.trans now),
      fun x is => ?_,fun pre x post split => ?_⟩
    · rw [List.getLast?_concat] at is; cases is; exact after.paste
    · rcases List.eq_nil_or_concat post with rfl | ⟨rest,z,rfl⟩
      · obtain ⟨rfl,eq⟩ := List.append_singleton_inj.mp split
        cases eq; exact ⟨h.2,fun _ no => by cases no⟩
      · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
        obtain ⟨front,rfl⟩ := List.append_singleton_inj.mp split
        obtain ⟨one,two⟩ := before pre x rest front
        refine ⟨one,fun y is => ?_⟩
        rw [List.concat_eq_append] at is
        cases rest with
        | cons a as => exact two y is
        | nil =>
          cases is
          exact between.paste.trans (last x (by rw [front,List.getLast?_concat]))

/-- A paste that a budget of a run hands over is its only one, and one budget asked for it. -/
theorem Run.pressed (run : Run mode p cfg s saved entries) {pre post : List (Entry σ μ ε ρ lim)}
    {e : Entry σ μ ε ρ lim} (split : entries = pre ++ e :: post) {ticket : Nat} (gives : ticket ∈ e.pastes) :
    e.pastes = [ticket] ∧ ∃ turn, Pressed (pre ++ [e]) ticket turn ∧
      ∀ other, Pressed (pre ++ [e]) ticket other → other = turn := by
  obtain ⟨one,_,turn,h⟩ := (run.known.2.2 pre e post split).1 ticket gives
  exact ⟨one,turn,h,fun _ k => k.unique h⟩

/-- Two pastes never share a key: the key of the later one was pressed after the earlier one was handed over. -/
theorem Run.apart (run : Run mode p cfg s saved entries) {a b c : List (Entry σ μ ε ρ lim)}
    {x y : Entry σ μ ε ρ lim} (split : entries = a ++ x :: b ++ y :: c) {first second turn : Nat}
    (gives : first ∈ x.pastes) (h : Pressed (a ++ x :: b ++ [y]) second turn) : a.length < turn := by
  obtain ⟨_,known,_⟩ := (run.known.2.2 a x (b ++ y :: c) (by rw [split]; simp)).1 first gives
  have next := (run.known.2.2 a x (b ++ y :: c) (by rw [split]; simp)).2
  obtain ⟨pre,e,post,_,_,eq,rfl,_,_,_,_,_,_,kept⟩ := h
  refine Nat.lt_of_not_le fun le => ?_
  obtain ⟨z,rest,more⟩ : ∃ z rest, b ++ [y] = z :: rest := by cases b <;> exact ⟨_,_,rfl⟩
  have none_ : z.prior.paste = none := by
    refine (next z ?_).trans known
    cases b with
    | nil => cases more; rfl
    | cons => cases more; rfl
  have mem : z ∈ post := by
    rw [List.append_assoc,List.cons_append,more] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨m,rfl,q⟩ | ⟨m,rfl,q⟩
    · cases m with
      | nil => cases q; exact List.mem_cons_self
      | cons => simp at le; omega
    · cases m with
      | nil => cases q; exact List.mem_cons_self
      | cons w ws => cases q; simp
  rw [kept z mem] at none_
  cases none_

/-- A press in a run is answered: its budget hands the paste over, or it waits because a command waits. -/
theorem Entry.Actual.answers {e : Entry σ μ ε ρ lim} (h : e.Actual mode p) {key : KeyEvent} {field}
    (fed : e.feed = .input (.native (.key key))) (chord : Route.fieldChord key = some .paste)
    (live : e.prior.host.route.liveField = some field) (free : field.text.composing = false)
    (ready : key.repeat = false ∨ e.prior.host.route.pasting = none) :
    if e.output.retryCommands.isEmpty then e.pastes = [e.prior.host.route.tickets] ∧ e.result.paste = none
    else e.pastes = [] ∧ e.result.paste = some e.prior.host.route.tickets := by
  have now : openPaste e.prior (e.feed.incoming p e.prior) = some e.prior.host.route.tickets := by
    unfold openPaste
    rw [fed,Feed.asks p e.prior chord live free ready]
    rfl
  obtain ⟨gives,waits⟩ := h.pastes
  rw [now] at gives waits
  split <;> simp_all

/-- The receipt of a field paste stands for its ticket. -/
theorem Entry.paste_mem {e : Entry σ μ ε ρ lim} {r : Commands.Receipt μ ε} {ticket : Nat}
    (mem : r ∈ e.output.records) (is : r.request = .fieldPaste ticket) : ticket ∈ e.pastes :=
  List.mem_filterMap.mpr ⟨r,mem,by rw [is]; rfl⟩

/-- For the last budget of a run. -/
theorem Run.pressed_last (run : Run mode p cfg s saved entries) {e : Entry σ μ ε ρ lim}
    (last : entries.getLast? = some e) {r : Commands.Receipt μ ε} {ticket : Nat}
    (mem : r ∈ e.output.records) (is : r.request = .fieldPaste ticket) :
    ∃ turn, Pressed entries ticket turn ∧ ∀ other, Pressed entries ticket other → other = turn := by
  obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp last
  exact (run.pressed rfl (Entry.paste_mem mem is)).2

end LeanGtk.Runtime.Native

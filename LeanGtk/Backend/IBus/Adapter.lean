import LeanGtk.Backend.IBus.Service
import LeanGtk.App.Runtime

/-! # Host-side IBus field filtering (Plan.md §3.7, §4.6 H-10, §4.9 X-6)

Pair one adapter with one Service.config pump. Resolve the active roster
owner and its installed Runtime.State before every operation. Call sync on
every focus or publication change, blur on loss of native focus or removal.
A barrier invalidates local tickets immediately. Prioritize its focus input
over new keys when the pump can accept work. Collapse superseded barriers
to the latest generation. The adapter never stores an editor or its text.

Offer each physical key with its untranslated IBus key and the optional
printable companion from the same backend translation. Commit a held key
only together with a successful Pump.step application. On backpressure
retain it at the producer. Local Compose sequences stay local. Schedule
deadline? on the same monotone clock as offer. Submit timeout if due. If
the pump is stalled, abandon the connection and drain Service.State.disconnected
from its last committed model. Drain every output in order, settling runtime
continuations and syncing focus before processing the next one.

Deliver text via HostInput.native (.text ...). Route fallback through the
existing local physical path once, bypassing this filter, rechecking live
focus before any trailing commit. Forwarded keys belong only in a synthetic
editor path. Never turn them into native presses or activation tokens.
-/

namespace LeanGtk.IBus.Adapter

variable {σ μ : Type} {lim : Limits}

/-- Identity of a public single-line field across window and node reuse. -/
structure Focus where
  private mk ::
  target : Service.Target
  lifetime : Lifecycle.Owner
  deriving DecidableEq, Repr

/-- Inspect the installed dispatch target, current buffer, ancestors and
effective host policy. Never evaluate a secret initializer. -/
def focused (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim) : Option Focus := do
  guard (!w.closed && !w.closing)
  let route := w.host.route
  let ed ← route.editor
  guard (!ed.input.secret && ed.compose == .idle)
  let t ← Route.focused route
  guard (t.node.source.kind == .textField && Lifecycle.owner? route.session t.id == some ed.owner)
  let cfg := Host.routing w.cfg.host w.subscriptions
  guard (!t.path.any fun n => cfg.secure n.id || n.style.hidden || n.style.disabled ||
    n.source.handlers.secretInput.isSome || A11y.roleOf n.source == .secureField)
  return ⟨← Service.Target.ofEditor owner t.node.source ed.input,ed.owner⟩

/-- Only the original physical event and at most one translated scalar.
No arbitrary raw events or application callbacks can be queued. -/
structure Native where
  key : KeyEvent
  printable : Option Char := none
  deriving DecidableEq, Repr

private structure Held where
  id : Nat
  native : Native
  deadline : Instant

/-- Host-local key FIFO and focus barrier, independent of the daemon. -/
structure State (lim : Limits) where
  private mk ::
  private focus : Option Focus := none
  private generation : Nat := 0
  private next : Nat := 1
  private wait : Duration
  private keys : Array Held := #[]
  private few : keys.size ≤ lim.eventQueue := by simp

/-- A new connection starts with no editor and no held events. -/
def start (lim : Limits) (timeout : Duration) : State lim := {wait := timeout}

/-- Identity used by the companion service. -/
def State.ticket (s : State lim) : Option Service.Ticket :=
  s.focus.map fun f => ⟨s.generation,f.target⟩

/-- Inspect the local queue for producer backpressure. -/
def State.held (s : State lim) : Nat := s.keys.size

/-- No more keys wait for the service than the limit allows. -/
theorem State.held_le (s : State lim) : s.held ≤ lim.eventQueue := s.few

private def change (s : State lim) (focus : Option Focus) : State lim × Option Service.Input :=
  if s.focus == focus then (s,none)
  else
    let generation := s.generation + 1
    ({s with focus,generation,keys := #[],few := Nat.zero_le _},some (.focus generation (focus.map (·.target))))

/-- Invalidate old keys before accepting any output on a new lifetime. -/
def State.sync (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim) :
    State lim × Option Service.Input := change s (focused owner w)

/-- Explicit barrier when there is no active native window. -/
def State.blur (s : State lim) : State lim × Option Service.Input := change s none

/-- None means bypass the service and use the local translation. On a
limit error leave the event with its producer until earlier keys settle.
Reserve the same cancellation and fallback capacity as Service. -/
def State.offer (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (now : Instant) (native : Native) (wire : Wire.Key) :
    Result (State lim × Option Service.Input) := do
  let some current := focused owner w | return (s,none)
  if s.focus != some current then throw (.invalidArgument "synchronize IBus focus first")
  let some ticket := s.ticket | return (s,none)
  if native.key.composition != .plain then return (s,none)
  if wire.release == native.key.down || wire.state &&& 0x5f001fff != wire.state ||
      (native.printable.isSome && !native.key.down) then
    throw (.invalidArgument "inconsistent IBus key")
  let key := Held.mk s.next native (now + s.wait)
  if room : s.held + 3 ≤ lim.eventQueue then
    let few := by rw [Array.size_push]; unfold State.held at room; omega
    return ({s with next := s.next+1,keys := s.keys.push key,few},some (.key ticket key.id wire))
  else throw (.limitExceeded .eventQueue (s.held + 3) lim.eventQueue)

/-- Earliest deadline for a FIFO fed by monotone host samples. -/
def State.deadline? (s : State lim) : Option Instant := s.keys[0]?.map (·.deadline)

/-- Only Service knows whether the first key already produced a commit
or a forwarded event. Let it decide which native keys may be replayed. -/
def State.timeout (s : State lim) (now : Instant) : Option Service.Input := do
  let first ← s.keys[0]?
  guard (now ≥ first.deadline)
  return .timeout (← s.ticket) first.id

/-- Synthetic forwarding cannot be mistaken for a native event. The
ticket scopes a possible trailing commit to the original editor. -/
inductive Delivery where
  | fallback (ticket : Service.Ticket) (native : Native)
  | text (event : TextEvent)
  | synthetic (key : Wire.Key)
  deriving DecidableEq, Repr

/-- Check again between a physical fallback and its printable companion. -/
def State.live (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (t : Service.Ticket) : Bool :=
  s.ticket == some t && focused owner w == s.focus

/-- Limits of a text of the engine, and a trial of the edit on the editor of now. A commit loses its line ends. -/
def checkText (input : TextInput lim) (event : TextEvent) : Result TextEvent := do
  let text := match event with
    | .preedit value _ | .commit value | .replace _ value => value
    | .cancel => ""
  lim.check .paragraphBytes text.utf8ByteSize
  lim.check .displayReply text.utf8ByteSize
  if text.contains '\x00' then throw (.invalidArgument "IBus text contains NUL")
  let event ← match event with
    | .commit value => pure (.commit (Field.singleLine value))
    | .preedit value cursor => do
      if cursor > value.length then throw (.invalidArgument "IBus preedit cursor")
      pure event
    | .replace old value => pure (.replace old (Field.singleLine value))
    | .cancel => pure event
  let _ ← input.step event
  return event

/-- Consume one ordered service output. Validate the edit against the
actual current selection and paragraph limit without mutating the host.
The runtime performs the edit once, through its ordinary text channel. -/
def State.accept (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (out : Service.Output) : Result (State lim × Option Delivery) := do
  let idle := (s,none)
  match out with
  | .key t id outcome =>
    let some first := s.keys[0]? | return idle
    if s.ticket != some t || first.id != id then return idle
    let next := {s with
      keys := s.keys.extract 1 s.keys.size,few := by rw [Array.size_extract]; have := s.few; omega}
    if outcome == .fallback && s.live owner w t then
      return (next,some (.fallback t first.native))
    return (next,none)
  | .text t event =>
    if !s.live owner w t then return idle
    let some editor := w.host.route.editor | return idle
    return (s,some (.text (← checkText editor.input event)))
  | .forward t key =>
    if !s.live owner w t || key.state &&& 0x5f001fff != key.state then return idle
    return (s,some (.synthetic key))

/-! ## What the adapter lets through (Plan.md §4.10 B-6, §4.6 H-10; docs/readers-ibus.md) -/

/-- The text that an event brings. -/
def content : TextEvent → String
  | .preedit value _ | .commit value | .replace _ value => value
  | .cancel => ""

/-- The event for a field of one line. -/
def prepared : TextEvent → TextEvent
  | .commit value => .commit (Field.singleLine value)
  | .replace old value => .replace old (Field.singleLine value)
  | e => e

/-- What an event must hold for this editor: the limits, no NUL, a cursor inside the text, counted in
characters, and an edit that the editor accepts. -/
structure Suits (input : TextInput lim) (e : TextEvent) : Prop where
  bytes : (content e).utf8ByteSize ≤ lim.paragraphBytes
  reply : (content e).utf8ByteSize ≤ lim.displayReply
  nul : '\x00' ∉ (content e).toList
  cursor : ∀ value i, e = .preedit value i → i ≤ value.length
  edit : ∃ next, input.step (prepared e) = .ok next

/-- A check of a limit is a comparison. -/
theorem limit_ok {k : LimitKind} {n : Nat} {u : Unit} : lim.check k n = .ok u ↔ n ≤ lim.get k :=
  Limits.check_eq_ok_iff lim k n

/-- The check accepts exactly these events, and only a line end is changed. -/
theorem checkText_iff {input : TextInput lim} {e r : TextEvent} :
    checkText input e = .ok r ↔ r = prepared e ∧ Suits input e := by
  constructor
  · intro ok
    cases e with
    | preedit value i =>
      simp only [checkText,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i bytes
      split at ok <;> try contradiction
      rename_i reply
      split at ok <;> try contradiction
      rename_i nul
      split at ok <;> try contradiction
      rename_i inside
      split at ok <;> try contradiction
      rename_i next step
      cases ok
      exact ⟨rfl,limit_ok.mp bytes,limit_ok.mp reply,by simpa [content] using nul,
        fun _ _ h => by cases h; exact Nat.le_of_not_lt inside,next,step⟩
    | _ =>
      simp only [checkText,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i bytes
      split at ok <;> try contradiction
      rename_i reply
      split at ok <;> try contradiction
      rename_i nul
      split at ok <;> try contradiction
      rename_i next step
      cases ok
      exact ⟨rfl,limit_ok.mp bytes,limit_ok.mp reply,fun m => nul (by first | exact String.contains_char_eq ▸ decide_eq_true m | simp [content] at m),
        fun _ _ h => (nomatch h),next,step⟩
  · rintro ⟨rfl,bytes,reply,nul,cursor,next,step⟩
    have b : lim.check .paragraphBytes (content e).utf8ByteSize = .ok () := limit_ok.mpr bytes
    have r : lim.check .displayReply (content e).utf8ByteSize = .ok () := limit_ok.mpr reply
    have z : (content e).contains '\x00' = false := by simpa using nul
    unfold checkText
    cases e with
    | preedit value i =>
      have inside : ¬ i > value.length := Nat.not_lt.mpr (cursor _ _ rfl)
      simp only [content,prepared] at b r z step
      simp only [bind,Except.bind,pure,Except.pure,b,r,z,inside,step,Bool.false_eq_true,↓reduceIte,prepared]
    | _ =>
      simp only [content,prepared] at b r z step
      simp only [bind,Except.bind,pure,Except.pure,b,r,z,step,Bool.false_eq_true,↓reduceIte,prepared]

/-- The field that the adapter follows. -/
def State.Follows (s : State lim) (f : Focus) : Prop := s.focus = some f

/-- What the followed field is: that of an open window, with an editor that is not secret and has no local
composition, in the life of the view that this editor belongs to. -/
theorem focused_public {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim} {f : Focus}
    (h : focused owner w = some f) : w.closed = false ∧ w.closing = false ∧ ∃ editor,
      w.host.route.editor = some editor ∧ editor.input.secret = false ∧ editor.compose = .idle ∧
      f.target.owner = owner ∧ f.lifetime = editor.owner := by
  simp only [focused,guard,bind,Option.bind_eq_some_iff,pure,failure,Service.Target.ofEditor] at h
  obtain ⟨_,open_,editor,ed,_,plain,t,_,_,_,_,_,target,⟨_,_,made⟩,eq⟩ := h
  split at open_ <;> try contradiction
  split at plain <;> try contradiction
  rename_i a b
  cases eq
  cases made
  simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq] at a b
  exact ⟨a.1,a.2,editor,ed,b.1,b.2,rfl,rfl⟩

/-- The ticket is that of now, and its field is still the focused one: the same editor in the same life of the same
view in the same window, and not a secret, hidden or disabled one. -/
theorem State.live_iff {s : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim}
    {t : Service.Ticket} : s.live owner w t = true ↔ s.ticket = some t ∧
      ∃ f, s.Follows f ∧ focused owner w = some f := by
  unfold State.live State.Follows
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨ticket,same⟩
    cases f : s.focus with
    | none => simp [State.ticket,f] at ticket
    | some f' => exact ⟨ticket,f',rfl,same.trans f⟩
  · rintro ⟨ticket,f,here,same⟩
    exact ⟨ticket,same.trans here.symm⟩

/-- A text is delivered exactly for the live field, if it suits its editor. The adapter does not change. -/
theorem State.accept_text {s next : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim}
    {t : Service.Ticket} {e : TextEvent} {d : Delivery} :
    s.accept owner w (.text t e) = .ok (next,some d) ↔ next = s ∧ s.live owner w t = true ∧
      ∃ editor, w.host.route.editor = some editor ∧ d = .text (prepared e) ∧ Suits editor.input e := by
  simp only [State.accept]
  cases live : s.live owner w t with
  | false => simp [pure,Except.pure]
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    cases ed : w.host.route.editor with
    | none => simp [pure,Except.pure]
    | some editor =>
      simp only [bind,Except.bind,pure,Except.pure,Option.some.injEq,exists_eq_left']
      cases c : checkText editor.input e with
      | error =>
        simp only [reduceCtorEq,false_iff]
        rintro ⟨_,_,suits⟩
        rw [checkText_iff.mpr ⟨rfl,suits⟩] at c; cases c
      | ok r =>
        obtain ⟨rfl,suits⟩ := checkText_iff.mp c
        simp only [Except.ok.injEq,Prod.mk.injEq,Option.some.injEq,suits,and_true]
        exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

/-- A key of the engine is delivered exactly for the live field and with known state bits. It stays marked as made by the engine. -/
theorem State.accept_forward {s next : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim}
    {t : Service.Ticket} {k : Wire.Key} {d : Delivery} :
    s.accept owner w (.forward t k) = .ok (next,some d) ↔ next = s ∧ s.live owner w t = true ∧ k.Known ∧
      d = .synthetic k := by
  simp only [State.accept]
  by_cases h : (!s.live owner w t || k.state &&& 0x5f001fff != k.state) = true
  · simp only [h,↓reduceIte,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,reduceCtorEq,and_false,false_iff]
    rintro ⟨_,live,known,_⟩
    unfold Wire.Key.Known at known
    simp [live,known] at h
  · simp only [h,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,Option.some.injEq]
    simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,bne_iff_ne,ne_eq,not_or,
      Decidable.not_not,Bool.not_eq_false] at h
    exact ⟨fun ⟨a,b⟩ => ⟨a.symm,h.1,h.2,b.symm⟩,fun ⟨a,_,_,b⟩ => ⟨a.symm,b.symm⟩⟩

/-- An output for another ticket, or for a field that is no longer the focused one, gives no error and no delivery, and
changes nothing. -/
theorem State.accept_stale {s : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim}
    {t : Service.Ticket} (dead : s.live owner w t = false) :
    (∀ e, s.accept owner w (.text t e) = .ok (s,none)) ∧ (∀ k, s.accept owner w (.forward t k) = .ok (s,none)) ∧
    ∀ id outcome, ∃ next, s.accept owner w (.key t id outcome) = .ok (next,none) := by
  refine ⟨fun e => by simp [State.accept,dead,pure,Except.pure],
    fun k => by simp [State.accept,dead,pure,Except.pure],fun id outcome => ?_⟩
  simp only [State.accept,pure,Except.pure]
  split
  · split
    · exact ⟨_,rfl⟩
    · simp only [dead,Bool.and_false,Bool.false_eq_true,↓reduceIte]; exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- The only refusal is that of a text which does not suit the live editor. It has no successor. -/
theorem State.accept_error {s : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim}
    {out : Service.Output} : (∃ e, s.accept owner w out = .error e) ↔ ∃ t event editor, out = .text t event ∧
      s.live owner w t = true ∧ w.host.route.editor = some editor ∧ ¬ Suits editor.input event := by
  constructor
  · rintro ⟨e,ok⟩
    cases out with
    | key t id outcome =>
      simp only [State.accept,pure,Except.pure] at ok
      repeat' first | contradiction | split at ok
    | forward t k =>
      simp only [State.accept,pure,Except.pure] at ok
      split at ok <;> cases ok
    | text t event =>
      cases live : s.live owner w t with
      | false => rw [(State.accept_stale live).1] at ok; cases ok
      | true =>
        cases ed : w.host.route.editor with
        | none => simp [State.accept,live,ed,pure,Except.pure] at ok
        | some editor =>
          refine ⟨t,event,editor,rfl,live,rfl,fun suits => ?_⟩
          rw [State.accept_text.mpr ⟨rfl,live,editor,ed,rfl,suits⟩] at ok
          cases ok
  · rintro ⟨t,event,editor,rfl,live,ed,bad⟩
    cases c : checkText editor.input event with
    | error e => exact ⟨e,by simp only [State.accept,live,ed,c,Bool.not_true,Bool.false_eq_true,↓reduceIte,bind,Except.bind]⟩
    | ok r => exact (bad (checkText_iff.mp c).2).elim

/-! ### A ticket that is over stays over -/

/-- One use of the adapter by its host, with any window and any output. -/
inductive Step : State lim → State lim → Prop where
  | sync (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim) : Step s (s.sync owner w).1
  | blur (s : State lim) : Step s s.blur.1
  | offer {s t : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim} {now : Instant} {native : Native}
      {wire : Wire.Key} {i : Option Service.Input} : s.offer owner w now native wire = .ok (t,i) → Step s t
  | accept {s t : State lim} {owner : WindowRoster.Owner} {w : Runtime.State σ μ lim} {o : Service.Output}
      {d : Option Delivery} : s.accept owner w o = .ok (t,d) → Step s t

/-- Any number of uses. -/
inductive Uses : State lim → State lim → Prop where
  | refl (s : State lim) : Uses s s
  | next {s t u : State lim} : Uses s t → Step (σ := σ) (μ := μ) t u → Uses s u

private theorem change_view (s : State lim) (f : Option Focus) :
    ((change s f).1.focus = s.focus ∧ (change s f).1.generation = s.generation) ∨
      s.generation < (change s f).1.generation := by
  unfold change
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (Nat.lt_succ_self _)

private theorem step_view {s t : State lim} (h : Step (σ := σ) (μ := μ) s t) :
    (t.focus = s.focus ∧ t.generation = s.generation) ∨ s.generation < t.generation := by
  cases h with
  | sync => exact change_view ..
  | blur => exact change_view ..
  | offer ok =>
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; exact .inl ⟨rfl,rfl⟩
  | accept ok =>
    rename_i o _
    cases o <;> simp only [State.accept,bind,Except.bind,pure,Except.pure] at ok
    all_goals
      repeat' first | contradiction | split at ok
      all_goals cases ok; exact .inl ⟨rfl,rfl⟩

private theorem uses_view {s t : State lim} (h : Uses (σ := σ) (μ := μ) s t) :
    (t.focus = s.focus ∧ t.generation = s.generation) ∨ s.generation < t.generation := by
  induction h with
  | refl => exact .inl ⟨rfl,rfl⟩
  | next _ step ih =>
    have := step_view step
    grind

/-- After the field of a ticket was left, even for a moment, this ticket is never that of the adapter again, not even
when the same field gets the focus back. -/
theorem Uses.retired {s t u : State lim} (first : Uses (σ := σ) (μ := μ) s t) (rest : Uses (σ := σ) (μ := μ) t u)
    {ticket : Service.Ticket} (had : s.ticket = some ticket) (left : t.ticket ≠ some ticket) :
    u.ticket ≠ some ticket := by
  intro back
  have a := uses_view first
  have b := uses_view rest
  obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp had
  obtain ⟨g,_,e⟩ := Option.map_eq_some_iff.mp back
  have gen := congrArg Service.Ticket.generation e
  dsimp only at gen
  rcases a with ⟨a,a'⟩ | a
  · exact left (by rw [← had]; simp only [State.ticket,a,a'])
  · rcases b with ⟨_,b⟩ | b <;> omega

end LeanGtk.IBus.Adapter

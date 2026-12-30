import LeanGtk.App.Arrivals
import LeanGtk.Backend.Win.Clipboard
import LeanGtk.Backend.Interface
import LeanGtk.Backend.Mac.Surfaces
import LeanGtk.Backend.Win.Event
import LeanGtk.Backend.Win.Pointer

/-! # Single-window Win32 runtime bridge (Plan.md §3.3–4, §4.10 B-9; docs/windows.md)

A copy of `Mac/Backend.lean` without the services, which come with 22.9 to 22.12. The first
record of a window must be its geometry; `start` takes it. Every record after it is one
`HostInput.display`. Sample the monotone clock before external input and on a wake-up, and drain
`more` with `pump` first. A `present` operation holds the whole frame, and `damage` says which
part of it is new.

A record of the pointer can say when its message was made. The backend asks with that whether a press was made
before the rest of a protected target was over, and then starts that rest anew (docs/publications.md §4). The
runtime gets the event without the stamp.
-/

namespace LeanGtk.Win.Backend
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The host chooses style and scheduling. Size and density come from the geometry record. -/
structure Config (μ : Type) (lim : Limits) where
  /-- The fonts of the program. -/
  fonts : LayoutFonts lim
  /-- The first environment: colours, contrast, text size. -/
  env : Env := {}
  /-- What is behind the content. -/
  background : Rgba := .ofRgb 255 255 255
  /-- Limits and policies of the event host. -/
  host : Host.Config μ lim := {}
  /-- Animate hover, press, focus and switches. -/
  controlMotion : Bool := true
  /-- The name of the program for the system. -/
  applicationName : String := "LeanGtk"

/-- A window and its program between two inputs. -/
structure State (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  /-- The program and what is on the screen. -/
  runtime : Runtime.State σ μ lim
  private advance : Runtime.State σ μ lim → HostInput μ ρ → List (Cmd μ ε) →
    Runtime.State σ μ lim × HostOutput μ ε
  /-- What the decoder remembers between records. -/
  decoder : Win.State
  /-- Halves of characters that had no partner, since the start. -/
  dropped : Nat := 0
  /-- Covers what this budget's frame changed since the one presented last. -/
  damage : IRect := .empty
  private epoch : Instant
  private commands : List (Cmd μ ε) := []
  -- The number and the text bytes of `commands`. A turn counts what it adds and decides, not what waits.
  private weight : Runtime.Weight commands := .count _
  private balanced : ∀ rt e cmds, Runtime.Balanced cmds (advance rt e cmds).2
  -- The host has said that the native window is gone. Nothing new comes in then.
  private gone : Bool := false
  private next : Option (HostInput μ ρ) := none
  private pending : List RawEvent := []
  private previous : Option (Snapshot.Context lim × Presentation.Target) := none
  private finished : Bool := false
  -- What the records said about the clock of the messages, and the last press of each button (docs/publications.md §4).
  private arrivals : Runtime.Native.Memory := (none,[])

-- The shim has its own upper bound. Check it even when a caller gives limits above the defaults.
private def target (scale : Scale) (size : Size) (bg : Rgba) : Result Presentation.Target := do
  let w := (scale.edge size.w).toNat
  let h := (scale.edge size.h).toNat
  Limits.default.check .side (max w h)
  return { w, h, background := bg }

-- What a turn does with its result, when the limits allow it.
private def settle (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (weight : Runtime.Weight out.retryCommands) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let mut present := #[]
  let mut damage : IRect := .empty
  if out.published then
    let some front := rt.front | throw (.protocol "Win32" "publication without a front")
    let image := front.surface
    if image.w != 0 && image.h != 0 then
      present := #[PresentOp.mk image.bounds .rgba image.bytes]
      damage := Mac.Surfaces.damage (s.runtime.front.map (·.surface)) image out.present
  let next := Runtime.continuation (ρ := ρ) rt out
  let pending := if rt.closed || rt.closing then [] else s.pending
  let finished := out.exit.isSome
  let more := !finished && (next.isSome || !pending.isEmpty)
  let previous := if out.published || rt.closed then none else s.previous
  -- A geometry that could not be published keeps the front that is shown. Restore the target
  -- and the logical context after the last budget of that input.
  let (rt, previous) := match previous with
    | some (context, t) =>
      if next.isNone then
        ({ rt with cfg.context := context, cfg.target := t, beforeScale := none }, none)
      else (rt, previous)
    | none => (rt, none)
  let state := { s with
    runtime := rt, commands := out.retryCommands, weight, next, pending, finished, previous, damage }
  let idle := !more && !finished
  let external := { out with
    present, retryCommands := [], retry := [], wakeAt := none, exit := none }
  return (state, {
    outputs := #[external], uploaded := present.size, more, exit := out.exit
    readLimit := if idle then 136 else 0
    wakeAt := if idle then out.wakeAt.map (s.epoch + ·) else none })

-- Every turn of the program comes through here. One that asks for more than the limits allow is an error
-- before anything of it is kept or carried out. The last output is not refused, because the end must not fail for a
-- limit. The turns after the connection or the window is gone are checked like all others: answers to effects can
-- still come then, and a program could answer each with more commands.
private def commit (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (weight : Runtime.Weight out.retryCommands := .count _) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if out.exit.isNone then Runtime.allow rt out weight
  settle s rt out weight

private theorem commit_split {s : State σ μ ε ρ lim} {rt : Runtime.State σ μ lim} {out : HostOutput μ ε}
    {w : Runtime.Weight out.retryCommands} {r : State σ μ ε ρ lim × Output μ ε}
    (h : commit s rt out w = .ok r) :
    (out.exit = none → Runtime.allow rt out w = .ok ()) ∧ settle s rt out w = .ok r := by
  simp only [commit,bind,Except.bind] at h
  split at h
  · split at h
    · contradiction
    · exact ⟨fun _ => by assumption,h⟩
  · rename_i free
    exact ⟨fun last => absurd (by rw [last]; rfl) free,h⟩

-- One turn of the program with this input. Here the load of what waits is counted anew.
private def turn (s : State σ μ ε ρ lim) (e : HostInput μ ρ) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let r := s.advance s.runtime e s.commands
  commit s r.1 r.2

-- What runs: the load is carried on.
private def turnFast (s : State σ μ ε ρ lim) (e : HostInput μ ρ) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let r := s.advance s.runtime e s.commands
  commit s r.1 r.2 (s.weight.next (s.balanced s.runtime e s.commands))

@[csimp] private theorem turn_fast : @turn = @turnFast := by
  funext _ _ _ _ _ s e
  exact congrArg (fun w => commit s _ _ w) (Subsingleton.elim _ _)

/-- The commands that wait: their table was full in the last turn. -/
def State.deferred (s : State σ μ ε ρ lim) : List (Cmd μ ε) := s.commands

/-- The messages that found no room in the queue. The next turn brings them back. -/
def State.leftover (s : State σ μ ε ρ lim) : List (Host.Pending μ) := HostInput.leftover s.next

/-- The last output has not been made. A program whose window is gone still runs, until its last effects are out.
After the last output every step is an error. -/
def State.running (s : State σ μ ε ρ lim) : Bool := !s.finished

/-- Launch from the first geometry record. Runtime time starts at zero at the host's sample. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if lim.eventQueue == 0 || lim.msgsPerFrame == 0 then
    throw (.invalidArgument "Win32 requires positive input and message budgets")
  let ⟨[.window (.resized size)], decoder, _⟩ ← Event.decode lim {} geometry
    | throw (.protocol "Win32" "initial geometry required")
  let config : Runtime.Config μ lim := {
    context := {
      fonts := cfg.fonts, env := cfg.env, scale := decoder.scale, constraints := .tight size }
    target := ← target decoder.scale size cfg.background
    host := cfg.host, controlMotion := cfg.controlMotion, applicationName := cfg.applicationName }
  let (rt, out) := Runtime.startWith mode p config
  commit {
    runtime := rt, epoch := now, decoder
    advance := fun s e cmds => Runtime.stepWith mode p s e cmds
    balanced := fun s e cmds => Runtime.step_balanced mode p s e cmds } rt out

private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × HostInput μ ρ) := do
  if s.finished then throw (.invalidArgument "Win32 window has exited")
  if s.next.isSome || !s.pending.isEmpty then
    let .pump := input | throw (.invalidArgument "Win32 continuation must be pumped")
    if let some e := s.next then return (s, e)
    if let e :: rest := s.pending then
      return ({ s with pending := rest, arrivals := Runtime.Native.hear s.runtime none [e] s.arrivals }, .native e)
  match input with
  | .display b =>
    let ⟨events, decoder, dropped⟩ ← Event.decode lim s.decoder b
    let s := { s with dropped := s.dropped + dropped }
    if let [.window (.resized size)] := events then
      let rt := s.runtime
      let scale := decoder.scale
      let _ ← target scale size rt.cfg.target.background
      -- Positions reach the runtime as logical points. So a new density comes as one resize with
      -- the new scale. Keep the old context for the case that it cannot be published.
      let context := { rt.cfg.context with scale }
      let beforeScale := if scale == rt.cfg.context.scale then none else some context
      let staged := { rt with cfg.context := context, beforeScale }
      return ({ s with
        decoder, runtime := staged, previous := some (rt.cfg.context, rt.cfg.target) },
        .native (.window (.resized size)))
    lim.check .eventQueue events.length
    let e :: rest := events | throw (.protocol "Win32" "empty event")
    -- A press that was made before the rest of its target was over starts that rest anew.
    let stamp := Event.stamp? b
    let late := Runtime.Native.late s.runtime s.arrivals.1 (SecureAction.dated stamp [e])
    -- A release that comes too long after its press ends the hold of a protected view with a cancellation.
    let long := Runtime.Native.outlasts s.runtime s.arrivals.2 stamp e
    return ({ s with
      decoder, pending := rest, runtime := Runtime.Native.spend long (Runtime.Native.restrain late s.runtime)
      arrivals := Runtime.Native.hear s.runtime stamp [e] s.arrivals }, .native e)
  | .native (.window .closed) | .native (.window .disconnected) => return ({ s with gone := true }, input)
  | .native _ | .scale _ | .retry _ =>
    throw (.invalidArgument "Win32 requires validated native records")
  | .clock time => return (s, .clock (time - s.epoch))
  | _ => return (s, input)

/-- One bounded turn. All native input except the end goes through the event decoder. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s, e) ← accept state input
  turn s e

/-- After the last output a step is an error. -/
theorem step_ended {s : State σ μ ε ρ lim} {i : HostInput μ ρ} (ended : s.running = false) :
    ∃ e, step s i = .error e := by
  have over : s.finished = true := by simpa [State.running] using ended
  exact ⟨_,by simp only [step,accept,over,↓reduceIte,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]; rfl⟩

/-- The runtime's clock and its record of user input at this moment, for a check just before a
protected request is handed over. -/
def State.permission (s : State σ μ ε ρ lim) (now : Instant) : Result (Mac.Transfer.Clock lim) :=
  Mac.Transfer.clock s.runtime s.epoch now

/-- Give the program the message for a paste, when no other work of the runtime waits. It is an
ordinary message and never counts as user input. -/
def State.deliver (s : State σ μ ε ρ lim) (msg : μ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.runtime.closed || s.runtime.closing then
    throw (.protocol "Win32" "unexpected paste")
  let offered := Host.enqueue s.runtime.host [msg]
  unless offered.retry.isEmpty do throw (.protocol "Win32" "message queue not empty")
  step { s with runtime.host := offered.state } .pump

/-- Give the editor with the focus a text of an input method, when no other work of the runtime
waits. `Ime.deliver` checks before that the text belongs to this editor. -/
def State.write (s : State σ μ ε ρ lim) (text : TextEvent) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.finished then
    throw (.protocol "Win32" "unexpected text of an input method")
  turn s (.native (.text text))

/-- Give the program a message of an accessibility action, with the lifetime of its view.
`Uia.State.action` has checked it. -/
def State.resume (s : State σ μ ε ρ lim) (pending : Host.Pending μ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.finished then
    throw (.protocol "Win32" "unexpected accessibility action")
  turn s (.retry [pending])

/-- Move the focus for an accessibility action. -/
def State.focus (s : State σ μ ε ρ lim) (id : NodeId) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty then
    throw (.protocol "Win32" "unexpected accessibility action")
  step { s with runtime.focus := some id, runtime.dirty := true } .pump

/-! ## What a turn says about the shape of the pointer -/

/-- Every turn of the program reports a changed shape. This holds from the start on. -/
def State.Tells (s : State σ μ ε ρ lim) : Prop :=
  ∀ rt e cmds, Pointer.Follows rt (s.advance rt e cmds).1 (s.advance rt e cmds).2.pointer

/-- The result of a turn that began with this runtime: one output, with the report. -/
def Told (old : Runtime.State σ μ lim) (r : State σ μ ε ρ lim × Output μ ε) : Prop :=
  r.1.Tells ∧ ∀ out, r.2.outputs = #[out] → Pointer.Follows old r.1.runtime out.pointer

private theorem commit_told (s : State σ μ ε ρ lim) (old rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (r : State σ μ ε ρ lim × Output μ ε) (h : commit s rt out = .ok r)
    (tells : s.Tells) (f : Pointer.Follows old rt out.pointer) : Told old r := by
  replace h := (commit_split h).2
  simp only [settle, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨tells, fun o one => ?_⟩
       cases one
       first
         | exact f
         | exact ⟨f.over, f.kept⟩
         | (dsimp only; repeat' split
            all_goals exact ⟨f.over, f.kept⟩))

private theorem accept_told (s s' : State σ μ ε ρ lim) (input e : HostInput μ ρ)
    (h : accept s input = .ok (s', e)) :
    s'.advance = s.advance ∧ s'.runtime.closed = s.runtime.closed ∧ s'.runtime.pointed = s.runtime.pointed := by
  simp only [accept, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl⟩)

/-- One turn reports the shape. -/
theorem step_told (s : State σ μ ε ρ lim) (input : HostInput μ ρ) (r : State σ μ ε ρ lim × Output μ ε)
    (h : step s input = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [step, bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i x a
    obtain ⟨s', e⟩ := x
    obtain ⟨same, closed, pointed⟩ := accept_told s s' input e a
    have t : s'.Tells := by unfold State.Tells; rw [same]; exact tells
    have f := t s'.runtime e s'.commands
    exact commit_told s' s.runtime _ _ r h t
      ⟨fun c => f.over (closed ▸ c), by rw [← pointed]; exact f.kept⟩

/-- So does the turn for a paste. -/
theorem State.deliver_told (s : State σ μ ε ρ lim) (msg : μ) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.deliver msg = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [State.deliver, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (have t := step_told _ _ r h tells
       exact ⟨t.1, fun o one => ⟨(t.2 o one).over, (t.2 o one).kept⟩⟩)

/-- So does the turn for a text of an input method. -/
theorem State.write_told (s : State σ μ ε ρ lim) (text : TextEvent) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.write text = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [State.write, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact commit_told s s.runtime _ _ r h tells (tells ..)

/-- So does the turn for a message of a screen reader. -/
theorem State.resume_told (s : State σ μ ε ρ lim) (pending : Host.Pending μ)
    (r : State σ μ ε ρ lim × Output μ ε) (h : s.resume pending = .ok r) (tells : s.Tells) :
    Told s.runtime r := by
  simp only [State.resume, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact commit_told s s.runtime _ _ r h tells (tells ..)

/-- So does the turn that moves the focus. -/
theorem State.focus_told (s : State σ μ ε ρ lim) (id : NodeId) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.focus id = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [State.focus, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (have t := step_told _ _ r h tells
       exact ⟨t.1, fun o one => ⟨(t.2 o one).over, (t.2 o one).kept⟩⟩)

/-- And so does the start, for a host that shows the arrow. -/
theorem start_told (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ) (now : Instant) (r : State σ μ ε ρ lim × Output μ ε)
    (h : start p cfg geometry mode now = .ok r) :
    r.1.Tells ∧ ∀ out, r.2.outputs = #[out] →
      r.1.runtime.closed = true ∨ r.1.runtime.pointed = out.pointer.getD .arrow := by
  simp only [start, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (have t := commit_told _ _ _ _ r h (fun rt e cmds => Pointer.stepWith_follows mode p rt e cmds)
         (Pointer.stepWith_follows mode p _ .pump _)
       exact ⟨t.1, fun out one => (t.2 out one).kept⟩)

/-- The same transition for scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

/-! ## Runtime boundaries of the Win32 driver (review/PLAN.md §3c) -/

namespace History

/-- A launched backend retains its exact step function and clock origin. -/
def Configured (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (epoch : Instant)
    (s : State σ μ ε ρ lim) : Prop :=
  s.advance = (fun rt input cmds => Runtime.stepWith mode p rt input cmds) ∧ s.epoch = epoch

/-- Private deferred work belongs to the last unredacted runtime budget. -/
def Stored (s : State σ μ ε ρ lim) (last : HostOutput μ ε) : Prop :=
  s.commands = last.retryCommands ∧ s.next = Runtime.continuation s.runtime last ∧
  s.finished = last.exit.isSome

/-- Changes allowed after the runtime call. An unpublished geometry may
restore the previous logical context and target at the last continuation. -/
def Restored (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (next : Runtime.State σ μ lim) : Prop :=
  next = rt ∨ ∃ context t, s.previous = some (context,t) ∧
    (out.published || rt.closed) = false ∧ Runtime.continuation (ρ := ρ) rt out = none ∧
    next = {rt with cfg.context := context, cfg.target := t, beforeScale := none}

/-- The driver hides retry work and wake/exit metadata and replaces the
presentation. All other fields, including ordered receipts, stay intact. -/
def Exported (out : HostOutput μ ε) (report : Output μ ε) : Prop :=
  ∃ present, report.outputs = #[{out with present, retryCommands := [], retry := [], wakeAt := none, exit := none}] ∧ report.exit = out.exit

/-- The actual commit, including its private presentation state. -/
def Committed (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (r : State σ μ ε ρ lim × Output μ ε) : Prop := commit s rt out = .ok r

variable {s staged : State σ μ ε ρ lim} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {epoch : Instant} {last out : HostOutput μ ε} {rt : Runtime.State σ μ lim}
  {r : State σ μ ε ρ lim × Output μ ε} {input e : HostInput μ ρ}

/-- A rollback preserves the entire host, including clock, validator
state, input queue and activation ledger. -/
theorem Restored.host {next : Runtime.State σ μ lim} (h : Restored s rt out next) :
    next.host = rt.host := by
  rcases h with rfl | ⟨_,_,_,_,_,rfl⟩ <;> rfl

/-- Nor does it touch the subscriptions. -/
theorem Restored.subscriptions {next : Runtime.State σ μ lim} (h : Restored s rt out next) :
    next.subscriptions = rt.subscriptions := by
  rcases h with rfl | ⟨_,_,_,_,_,rfl⟩ <;> rfl

/-- Commit exposes a singleton report, preserves the program and stores
the exact continuation and suffix of this runtime turn. -/
theorem Committed.result (ok : Committed s rt out r) (cfg : Configured p mode epoch s) :
    Configured p mode epoch r.1 ∧ Stored r.1 out ∧
    Restored s rt out r.1.runtime ∧ Exported out r.2 := by
  replace ok := (commit_split ok).2
  simp only [settle, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine ⟨cfg,⟨rfl,rfl,rfl⟩,?_,⟨_,rfl,rfl⟩⟩
       first | exact .inl rfl | exact .inr ⟨_,_,by simp_all,by simp_all,by simp_all,rfl⟩)

/-- The actual end of a turn with this result of the runtime, also when it fails. -/
def Turned (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := commit s rt out = result

/-- What a turn does with its result when no limit is in the way. -/
def Settled (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := settle s rt out (.count _) = result

/-- The check of the limits comes first in every turn. It is left out for the last output and after the window
is gone. A turn over a limit is an error with nothing kept. Any other turn is what it would be without the
check. -/
theorem turn_checked (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) :
    Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Settled s rt out result
      else Settled s rt out result := by
  unfold Turned Settled
  simp only [commit,bind,Except.bind]
  cases last : out.exit <;> simp
  cases Runtime.allow rt out <;> simp [eq_comm]

/-- In a window in use every turn was allowed. -/
theorem Committed.allowed (ok : Committed s rt out r) (use : r.1.running = true) :
    Runtime.allow rt out = .ok () := by
  obtain ⟨first,done⟩ := commit_split ok
  simp only [settle, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at done
  repeat' split at done
  all_goals first
    | contradiction
    | (cases done
       simp only [State.running,Bool.not_eq_true'] at use
       exact first (by simpa using use))

/-- So what it keeps fits. -/
theorem Committed.fits (ok : Committed s rt out r) (stored : Stored r.1 out)
    (moved : Restored s rt out r.1.runtime) (use : r.1.running = true) :
    Runtime.Fits r.1.runtime r.1.deferred r.1.leftover := by
  have f := Runtime.allow_fits (ok.allowed use)
  have same : r.1.deferred = out.retryCommands := stored.1
  have left : r.1.leftover = out.retry := by
    rw [State.leftover,stored.2.1]; exact Runtime.continuation_unread ..
  exact ⟨same ▸ f.count,same ▸ f.bytes,by rw [moved.host]; exact f.activations,left ▸ f.messages,
    by rw [moved.subscriptions]; exact f.subscriptions⟩

/-- The exact private admission relation, retained for decoder projections. -/
def Accepted (s : State σ μ ε ρ lim) (input : HostInput μ ρ)
    (staged : State σ μ ε ρ lim) (e : HostInput μ ρ) : Prop :=
  accept s input = .ok (staged,e)

/-- Admission changes nothing in the host but the monitor of protected actions and the mark of a press that is too long,
and not the retry suffix. It
can stage geometry before the call, but cannot bypass a pending continuation. -/
private theorem Accepted.result (ok : Accepted s input staged e)
    (cfg : Configured p mode epoch s) (stored : Stored s last) :
    Configured p mode epoch staged ∧
    (∃ gate long, staged.runtime.host = {s.runtime.host with
      route.gate := gate,route.grab := Grab.spend long s.runtime.host.route.grab}) ∧
    staged.commands = last.retryCommands ∧
    (Runtime.continuation (ρ := ρ) s.runtime last = none ∨
      input = .pump ∧ Runtime.continuation s.runtime last = some e) := by
  have work : s.next = none ∨ input = .pump ∧ s.next = some e := by
    cases h : s.next with
    | none => exact .inl rfl
    | some i =>
      cases input <;> simp [Accepted,accept,h,bind,Except.bind,pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] at ok
      all_goals split at ok <;> first | contradiction | simp_all
  rw [stored.2.1] at work
  simp only [Accepted, accept, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; first | exact ⟨cfg,⟨_,false,rfl⟩,stored.1,work⟩ | exact ⟨cfg,⟨_,_,rfl⟩,stored.1,work⟩)

/-- An actual driver operation. IME, accessibility and delivery have
separate entry points, each with its own admission checks. -/
inductive Operation (μ ρ : Type) where
  | step (input : HostInput μ ρ)
  | write (text : TextEvent)
  | resume (pending : Host.Pending μ)
  | focus (id : NodeId)
  | deliver (msg : μ)

/-- The production result of this operation. -/
def Operation.run (s : State σ μ ε ρ lim) : Operation μ ρ →
    Result (State σ μ ε ρ lim × Output μ ε)
  | .step i => Backend.step s i
  | .write t => s.write t
  | .resume m => s.resume m
  | .focus id => s.focus id
  | .deliver m => s.deliver m

/-- The exact state and input used by the private step function. -/
inductive Admitted (s : State σ μ ε ρ lim) :
    Operation μ ρ → State σ μ ε ρ lim → HostInput μ ρ → Prop where
  | step {input staged e : _} : Accepted s input staged e → Admitted s (.step input) staged e
  | write (text : TextEvent) : Admitted s (.write text) s (.native (.text text))
  | resume (pending : Host.Pending μ) : Admitted s (.resume pending) s (.retry [pending])
  | focus (id : NodeId) : Admitted s (.focus id)
      {s with runtime.focus := some id, runtime.dirty := true} .pump
  | deliver (msg : μ) : (Host.enqueue s.runtime.host [msg]).retry.isEmpty = true →
      Admitted s (.deliver msg)
        {s with runtime.host := (Host.enqueue s.runtime.host [msg]).state} .pump

/-- Decompose an ordinary step without evaluating the runtime itself. -/
private theorem step_parts (ok : step s input = .ok r) :
    ∃ staged e, Accepted s input staged e ∧
      Committed staged (staged.advance staged.runtime e staged.commands).1
        (staged.advance staged.runtime e staged.commands).2 r := by
  simp only [step, bind, Except.bind] at ok
  split at ok
  · contradiction
  rename_i pair a
  obtain ⟨staged,e⟩ := pair
  exact ⟨_,_,a,ok⟩

private theorem idle_pump (none_ : s.next.isSome = false) (empty : s.pending.isEmpty = true)
    (ok : step s .pump = .ok r) :
    Committed s (s.advance s.runtime .pump s.commands).1
      (s.advance s.runtime .pump s.commands).2 r := by
  obtain ⟨b,i,a,commit⟩ := step_parts ok
  simp [Accepted,accept,none_,empty,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at a
  split at a <;> first | contradiction | (cases a; exact commit)

/-- All successful entries execute one and only one runtime budget. -/
private theorem Operation.parts {op : Operation μ ρ} (ok : op.run s = .ok r)
    (cfg : Configured p mode epoch s) (stored : Stored s last) :
    ∃ staged e, Admitted s op staged e ∧
      (Runtime.continuation (ρ := ρ) s.runtime last = none ∨
        op = .step .pump ∧ Runtime.continuation s.runtime last = some e) ∧
      staged.runtime.host.route.activation = s.runtime.host.route.activation ∧
      staged.runtime.host.clock = s.runtime.host.clock ∧
      Configured p mode epoch staged ∧ staged.commands = last.retryCommands ∧
      Committed staged (staged.advance staged.runtime e staged.commands).1
        (staged.advance staged.runtime e staged.commands).2 r := by
  have idle (h : s.next.isSome = false) : Runtime.continuation (ρ := ρ) s.runtime last = none := by
    rw [← stored.2.1]
    simpa using h
  cases op with
  | step input =>
    obtain ⟨b,i,a,commit⟩ := step_parts ok
    obtain ⟨installed,host,cs,work⟩ := a.result cfg stored
    obtain ⟨_,_,host⟩ := host
    exact ⟨b,i,.step a,work.imp_right fun h => ⟨congrArg Operation.step h.1,h.2⟩,
      congrArg (·.route.activation) host,congrArg (·.clock) host,installed,cs,commit⟩
  | write text =>
    simp only [run,State.write,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok
    · contradiction
    rename_i live
    simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at live
    exact ⟨_,_,.write text,.inl (idle live.1.1),rfl,rfl,cfg,stored.1,ok⟩
  | resume pending =>
    simp only [run,State.resume,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok
    · contradiction
    rename_i live
    simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at live
    exact ⟨_,_,.resume pending,.inl (idle live.1.1),rfl,rfl,cfg,stored.1,ok⟩
  | focus id =>
    simp only [run,State.focus,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok
    · contradiction
    rename_i live
    simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at live
    exact ⟨_,_,.focus id,.inl (idle live.1),rfl,rfl,cfg,stored.1,idle_pump live.1 (by simpa using live.2) ok⟩
  | deliver msg =>
    simp only [run,State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok
    · contradiction
    rename_i live
    split at ok <;> try contradiction
    rename_i room
    simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at live
    exact ⟨_,_,.deliver msg room,.inl (idle live.1.1.1),rfl,rfl,cfg,stored.1,
      idle_pump live.1.1.1 (by simpa using live.1.1.2) ok⟩

/-- The event used by the program and the full output before Win32
redaction. This statement exposes no private functions of the backend. -/
theorem Operation.budget {op : Operation μ ρ} (ok : op.run s = .ok r)
    (cfg : Configured p mode epoch s) (stored : Stored s last) :
    ∃ staged e rt out, Admitted s op staged e ∧
      (Runtime.continuation (ρ := ρ) s.runtime last = none ∨
        op = .step .pump ∧ Runtime.continuation s.runtime last = some e) ∧
      staged.runtime.host.route.activation = s.runtime.host.route.activation ∧
      staged.runtime.host.clock = s.runtime.host.clock ∧
      Runtime.stepWith mode p staged.runtime e last.retryCommands = (rt,out) ∧
      Committed staged rt out r ∧ Configured p mode epoch r.1 ∧ Stored r.1 out ∧
      Restored staged rt out r.1.runtime ∧ Exported out r.2 := by
  obtain ⟨b,i,a,work,route,clock,c,cmds,committed⟩ := parts ok cfg stored
  rw [c.1,cmds] at committed
  exact ⟨b,i,_,_,a,work,route,clock,rfl,committed,committed.result c⟩

/-- The initial configuration and decoder are determined by the first
validated resize record and the requested style. -/
def Geometry (cfg : Config μ lim) (bytes : ByteArray) (decoder : Win.State)
    (config : Runtime.Config μ lim) : Prop :=
  ∃ size dropped t, Event.decode lim {} bytes = .ok ⟨[.window (.resized size)],decoder,dropped⟩ ∧
    target decoder.scale size cfg.background = .ok t ∧
    config = {
      context := {
        fonts := cfg.fonts, env := cfg.env, scale := decoder.scale, constraints := .tight size }
      target := t
      host := cfg.host, controlMotion := cfg.controlMotion, applicationName := cfg.applicationName }

/-- Before the initial commit there is no geometry to undo or raw input to drain. -/
def Pristine (s : State σ μ ε ρ lim) : Prop :=
  s.previous = none ∧ s.pending = [] ∧ s.arrivals = (none,[])

/-- Launch uses the configured program, mode and geometry with the
caller's clock origin and the unmodified runtime initialization result. -/
theorem launch {cfg : Config μ lim} {bytes : ByteArray}
    (ok : start p cfg bytes mode epoch = .ok r) :
    ∃ config initial rt out, Geometry cfg bytes initial.decoder config ∧
      Runtime.startWith mode p config = (rt,out) ∧ initial.runtime = rt ∧ Pristine initial ∧
      Committed initial rt out r ∧ Configured p mode epoch r.1 ∧ Stored r.1 out ∧
      Restored initial rt out r.1.runtime ∧ Exported out r.2 := by
  simp only [start,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  rename_i t made
  refine ⟨_,_,_,_,?_,rfl,rfl,⟨rfl,rfl,rfl⟩,ok,Committed.result ok ⟨rfl,rfl⟩⟩
  exact ⟨_,_,_,by assumption,made,rfl⟩

/-- A raw event from a validated decoder batch. -/
def Decoded (lim : Limits) (raw : RawEvent) : Prop :=
  ∃ before bytes result, Event.decode lim before bytes = .ok result ∧ raw ∈ result.events

/-- Any buffered tail still belongs to a validated input record. -/
def Buffered (s : State σ μ ε ρ lim) : Prop :=
  ∀ raw ∈ s.pending, Decoded lim raw

/-- Runtime admission of native events has only these three sources. -/
inductive Source (lim : Limits) : Operation μ ρ → RawEvent → Prop where
  | record {i : HostInput μ ρ} {raw : RawEvent} : Decoded lim raw → Source lim (.step i) raw
  | endWindow {event : WindowEvent} : (event = .closed ∨ event = .disconnected) →
      Source lim (.step (.native (.window event))) (.window event)
  | ime (text : TextEvent) : Source lim (.write text) (.text text)

/-- Carry position-sensitive evidence for each remaining raw input. -/
def Tail (s : State σ μ ε ρ lim) (P : RawEvent → Prop) : Prop :=
  ∀ raw ∈ s.pending, P raw

/-- The first window has no queued raw input. -/
theorem Pristine.tail (h : Pristine s) (P : RawEvent → Prop) : Tail s P := by
  intro raw mem
  rw [h.2.1] at mem
  cases mem

/-- Extending a history can preserve earlier record positions. -/
theorem Tail.map {P Q : RawEvent → Prop} (prior : Tail s P)
    (f : ∀ raw, P raw → Q raw) : Tail s Q :=
  fun raw h => f raw (prior raw h)

/-- A commit cannot introduce new raw events. -/
theorem Committed.tail {P : RawEvent → Prop} (ok : Committed s rt out r) (prior : Tail s P) :
    Tail r.1 P := by
  replace ok := (commit_split ok).2
  simp only [settle,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; first | exact prior | exact fun _ h => by cases h)

/-- Commit clears the tail on shutdown and otherwise leaves it alone. -/
theorem Committed.buffered (ok : Committed s rt out r) (prior : Buffered s) :
    Buffered r.1 := ok.tail (P := Decoded lim) prior

private theorem Accepted.events (a : Accepted s input staged e)
    (stored : Stored s last) (prior : Buffered s) :
    Buffered staged ∧ ∀ raw, e = .native raw → Source lim (.step input) raw := by
  simp only [Accepted,accept,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at a
  repeat' split at a
  all_goals first | contradiction | cases a
  all_goals first | refine ⟨prior,?_⟩ | skip
  all_goals try (intro raw heq; cases heq)
  · rename_i _ h
    rw [stored.2.1] at h
    unfold Runtime.continuation at h
    repeat' split at h
    all_goals cases h
  · rename_i head rest h
    refine ⟨fun x hx => prior x ?_,?_⟩
    · rw [h]; exact List.mem_cons_of_mem _ hx
    · intro x hx
      cases hx
      exact .record (prior _ (by rw [h]; exact List.mem_cons_self))
  · rename_i decoded _ _ events _ _ _ _
    exact .record ⟨_,_,_,decoded,by rw [events]; exact List.mem_cons_self⟩
  · rename_i decoded _ _ events _ _ _ _
    exact .record ⟨_,_,_,decoded,by rw [events]; exact List.mem_cons_self⟩
  · rename_i decoded _ _ _ _ _ _ _ _ events
    refine ⟨fun x hx => ⟨_,_,_,decoded,?_⟩,?_⟩
    · rw [events]; exact List.mem_cons_of_mem _ hx
    · intro raw h
      cases h
      exact .record ⟨_,_,_,decoded,by rw [events]; exact List.mem_cons_self⟩
  · exact .endWindow (.inl rfl)
  · exact .endWindow (.inr rfl)
  · rename_i bad _ _ _
    exact (bad _ rfl).elim

/-- Any staging of geometry by ordinary admission comes from a decoded singleton geometry and saves the exact
context and target for rollback. Else the only changes are a new start of the monitor and the mark of a press that is
too long. -/
theorem Accepted.geometry (a : Accepted s input staged e) :
    (∃ late long, staged.runtime = Runtime.Native.spend long (Runtime.Native.restrain late s.runtime)) ∨
      ∃ bytes size dropped, input = .display bytes ∧ e = .native (.window (.resized size)) ∧
        Event.decode lim s.decoder bytes = .ok ⟨[.window (.resized size)],staged.decoder,dropped⟩ ∧
        staged.previous = some (s.runtime.cfg.context,s.runtime.cfg.target) ∧
        let context := {s.runtime.cfg.context with scale := staged.decoder.scale}
        staged.runtime = {s.runtime with
          cfg.context := context
          beforeScale := if staged.decoder.scale == s.runtime.cfg.context.scale then none else some context} := by
  simp only [Accepted,accept,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at a
  repeat' split at a
  all_goals first | contradiction | (cases a; try first | exact .inl ⟨false,false,rfl⟩ | exact .inl ⟨_,_,rfl⟩)
  all_goals
    rename_i result decoded _ _ events _ _ _ density
    refine .inr ⟨_,_,result.dropped,rfl,rfl,?_,rfl,?_⟩
    · rw [decoded,← events]
    · dsimp only
      simp [density]

/-- The actual input tail stays validated, even on continuation, delivery
and accessibility budgets. Classify every admitted native input. -/
theorem Admitted.events {op : Operation μ ρ} (a : Admitted s op staged e)
    (stored : Stored s last) (prior : Buffered s) :
    Buffered staged ∧ ∀ raw, e = .native raw → Source lim op raw := by
  cases a with
  | step accepted => exact accepted.events stored prior
  | write text => exact ⟨prior,fun raw h => by cases h; exact .ime text⟩
  | resume | deliver | focus => exact ⟨prior,fun raw h => by cases h⟩

/-- The first commit has no older presentation to restore and no buffered input. -/
theorem Pristine.initial (init : Pristine s) (commit : Committed s rt out r)
    (post : Restored s rt out r.1.runtime) :
    r.1.runtime = rt ∧ Buffered r.1 := by
  refine ⟨?_,commit.buffered (fun raw h => by rw [init.2.1] at h; cases h)⟩
  rcases post with h | ⟨_,_,prior,_⟩
  · exact h
  rw [init.1] at prior
  contradiction

/-- A native clock record uses the same epoch throughout the session. -/
theorem Accepted.clock {sample : Instant} (a : Accepted s (.clock sample) staged e)
    (cfg : Configured p mode epoch s) : staged = s ∧ e = .clock (sample - epoch) := by
  simp only [Accepted,accept,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at a
  repeat' split at a
  all_goals first | contradiction | (cases a; exact ⟨rfl,by rw [cfg.2]⟩)

/-- Rechecking an external operation uses this backend's runtime and the
same epoch as the clock records. -/
theorem Configured.permission (cfg : Configured p mode epoch s) (sample : Instant) :
    s.permission sample = Mac.Transfer.clock s.runtime epoch sample := by
  rw [State.permission,cfg.2]

private theorem Accepted.tail {P : RawEvent → Prop} (a : Accepted s input staged e)
    (stored : Stored s last) (prior : Tail s P)
    (window : ∀ event, P (.window event))
    (record : ∀ bytes result, input = .display bytes →
      Event.decode lim s.decoder bytes = .ok result → ∀ raw ∈ result.events, P raw) :
    Tail staged P ∧ ∀ raw, e = .native raw → P raw := by
  simp only [Accepted,accept,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at a
  repeat' split at a
  all_goals first | contradiction | cases a
  all_goals first | refine ⟨prior,?_⟩ | skip
  all_goals try (intro raw heq; cases heq)
  · rename_i _ h
    rw [stored.2.1] at h
    unfold Runtime.continuation at h
    repeat' split at h
    all_goals cases h
  · rename_i head rest h
    refine ⟨fun x hx => prior x ?_,?_⟩
    · rw [h]; exact List.mem_cons_of_mem _ hx
    · intro x hx
      cases hx
      exact prior _ (by rw [h]; exact List.mem_cons_self)
  · exact window _
  · exact window _
  · rename_i decoded _ _ _ _ _ _ _ _ events
    have valid := record _ _ rfl decoded
    rw [events] at valid
    refine ⟨fun x hx => valid _ (List.mem_cons_of_mem _ hx),?_⟩
    intro raw h
    cases h
    exact valid _ List.mem_cons_self
  · exact window _
  · exact window _
  · rename_i bad _ _ _
    exact (bad _ rfl).elim

/-- Raw input may have arrived earlier, but an admitted key or pointer
must be accounted for by the old tail or this very record. -/
theorem Admitted.tail {P : RawEvent → Prop} {op : Operation μ ρ} (a : Admitted s op staged e)
    (stored : Stored s last) (prior : Tail s P)
    (window : ∀ event, P (.window event)) (text : ∀ t, P (.text t))
    (record : ∀ bytes result, op = .step (.display bytes) →
      Event.decode lim s.decoder bytes = .ok result → ∀ raw ∈ result.events, P raw) :
    Tail staged P ∧ ∀ raw, e = .native raw → P raw := by
  cases a with
  | step accepted =>
    exact accepted.tail stored prior window
      (fun b result eq => record b result (congrArg Operation.step eq))
  | write t => exact ⟨prior,fun _ h => by cases h; exact text t⟩
  | resume | deliver | focus => exact ⟨prior,fun _ h => by cases h⟩

/-! ## The saved geometry (Plan.md §4.7 V-5) -/

/-- The context and the target of the front that is shown, while a new geometry waits for its view. -/
def kept (s : State σ μ ε ρ lim) : Option (Snapshot.Context lim × LeanGtk.Presentation.Target) := s.previous

/-- The first window has nothing saved. -/
theorem Pristine.kept (h : Pristine s) : kept s = none := h.1

/-- The rollback of a commit is the one that all native drivers share. -/
theorem Committed.restored (ok : Committed s rt out r) :
    (r.1.runtime,kept r.1) = Runtime.Native.restore (kept s) rt out := by
  unfold Runtime.Native.restore History.kept
  rw [← Runtime.Native.continuation_any (ρ := ρ)]
  replace ok := (commit_split ok).2
  simp only [settle, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp_all)

/-- What the records have said about the clock of the messages, and the last press of each button. -/
def heard (s : State σ μ ε ρ lim) : Runtime.Native.Memory := s.arrivals

/-- The first window has heard nothing. -/
theorem Pristine.unheard (h : Pristine s) : heard s = (none,[]) := h.2.2

/-- A commit keeps what was heard. -/
theorem Committed.heard (ok : Committed s rt out r) : heard r.1 = heard s := by
  replace ok := (commit_split ok).2
  simp only [settle,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- The stamp of the display that an operation brings. -/
def stamp : Operation μ ρ → Option UInt32
  | .step (.display b) => Event.stamp? b
  | _ => none

/-- What the display says in a budget. The stamp of the record stands beside the event. -/
def said (op : Operation μ ρ) (e : HostInput μ ρ) : List RawEvent :=
  SecureAction.dated (stamp op) (Runtime.Native.Feed.input e).raw

/-- The backend asked before this budget whether a press was made too early. `late` is the answer. It also asked
whether a release comes too long after its press. -/
structure Asked (late : Bool) (s : State σ μ ε ρ lim) (op : Operation μ ρ) (staged : State σ μ ε ρ lim)
    (e : HostInput μ ρ) : Prop where
  /-- The backend remembers what the display said. -/
  heard : heard staged = Runtime.Native.hear staged.runtime (stamp op) (Runtime.Native.Feed.input e).raw (heard s)
  /-- With the monitor that the budget gets no press is late. -/
  punctual : SecureAction.anyLate lim staged.runtime.host.route.gate staged.runtime.host.clock.now (said op e)
    (History.heard s).1 = false
  /-- The hold that such a release ends is marked. -/
  marks : ∀ raw, e = .native raw → Runtime.Native.outlasts staged.runtime (History.heard s).2 (stamp op) raw = true →
    ∀ h, staged.runtime.host.route.grab = some h → h.recipient.spent = true
  /-- Only a press with a stamp can start the monitor anew. -/
  press : late = true → ∃ q b, e = .native (.pointer q) ∧ q.action = .down b ∧ (stamp op).isSome = true

private theorem Asked.quiet {op : Operation μ ρ} (same : History.heard staged =
      Runtime.Native.hear staged.runtime (stamp op) (Runtime.Native.Feed.input e).raw (History.heard s))
    (bare : ∀ raw, e = .native raw → Runtime.Native.outlasts staged.runtime (History.heard s).2 (stamp op) raw = false)
    (plain : ∀ q, e = .native (.pointer q) → (stamp op).or q.gestureTimeMs = none) : Asked false s op staged e := by
  have none_ : ∀ x ∈ said op e, SecureAction.reading staged.runtime.host.clock.now x = none := by
    intro x mem
    unfold said at mem
    cases e with
    | native raw => exact Runtime.Native.unread_one (fun q eq => plain q (congrArg _ eq)) x mem
    | _ => unfold SecureAction.dated at mem; split at mem <;> cases mem
  have h := Runtime.Native.unread (lim := lim) none_ staged.runtime.host.route.gate (History.heard s).1
  exact ⟨same,h.2,(fun raw is yes => by rw [bare raw is] at yes; cases yes),fun no => by cases no⟩

/-- What an admitted step does to the geometry and the monitor. A new geometry is staged only when nothing is
left of the input before it. No input with a scale comes to the runtime. -/
private theorem Accepted.saves (a : Accepted s input staged e) (stored : Stored s last)
    (unstamped : ∀ q, e = .native (.pointer q) → q.gestureTimeMs = none) :
    (∀ value, e ≠ .scale value) ∧
    ((∃ late long, staged.runtime = Runtime.Native.spend long (Runtime.Native.restrain late s.runtime) ∧ kept staged = kept s ∧
        Asked late s (.step input) staged e) ∨
      (s.next = none ∧ kept staged = some (s.runtime.cfg.context,s.runtime.cfg.target) ∧
        Asked false s (.step input) staged e ∧
        let context := {s.runtime.cfg.context with scale := staged.decoder.scale}
        staged.runtime = {s.runtime with
          cfg.context := context
          beforeScale := if staged.decoder.scale == s.runtime.cfg.context.scale then none else some context})) := by
  have deferred : ∀ value, s.next ≠ some (.scale value) := by
    intro value eq
    rw [stored.2.1] at eq
    unfold Runtime.continuation at eq
    repeat' split at eq
    all_goals cases eq
  have fresh : ∀ q, s.next ≠ some (.native (.pointer q)) := by
    intro q eq
    rw [stored.2.1] at eq
    unfold Runtime.continuation at eq
    repeat' split at eq
    all_goals cases eq
  simp only [Accepted,accept,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at a
  repeat' split at a
  all_goals first
    | contradiction
    | (cases a
       refine ⟨fun v no => ?_,?_⟩
       · first
           | (cases no; done)
           | exact deferred v (by simp_all)
           | simp_all
       · first
           | exact .inl ⟨false,false,rfl,rfl,.quiet rfl (fun _ _ => Runtime.Native.outlasts_none ..)
               fun q eq => by cases eq <;> exact unstamped _ rfl⟩
           | exact .inl ⟨false,false,rfl,rfl,.quiet (Runtime.Native.hear_aside (fun q eq => by
               subst eq; exact fresh q ‹_›) ..).symm
               (fun _ _ => Runtime.Native.outlasts_none ..) (fun q eq => by subst eq; exact (fresh q ‹_›).elim)⟩
           | (rename_i no _ _ _
              exact .inl ⟨false,false,rfl,rfl,.quiet (Runtime.Native.hear_aside (fun q eq => no _ eq) ..).symm
                (fun raw eq => (no raw eq).elim) (fun q eq => (no _ eq).elim)⟩)
           | exact .inl ⟨false,false,rfl,rfl,.quiet (Runtime.Native.hear_aside (by rintro _ ⟨⟩) ..).symm
               (fun _ _ => Runtime.Native.outlasts_none ..) (by rintro _ ⟨⟩)⟩
           | exact .inl ⟨_,_,rfl,rfl,rfl,Runtime.Native.restrain_punctual _ _ _,(fun raw is yes => by
               cases is; exact Runtime.Native.spend_marks rfl yes),fun yes => by
               obtain ⟨q,b,rfl,act,has⟩ := Runtime.Native.late_press yes
               rw [unstamped q rfl,Option.or_none] at has
               exact ⟨q,b,rfl,act,has⟩⟩
           | (rename_i density
              refine .inr ⟨by simp_all,rfl,.quiet (Runtime.Native.hear_aside (by rintro _ ⟨⟩) ..).symm (by rintro _ ⟨⟩; rfl)
                (by rintro _ ⟨⟩),?_⟩
              dsimp only
              simp [density]))

/-- What the driver does before a budget, as a change of `Runtime.Native`. `late` says that it started the
monitor anew, for a press that was made too early. -/
theorem Admitted.changes {op : Operation μ ρ} (a : Admitted s op staged e) (stored : Stored s last)
    (settled : (kept s).isSome = true → Runtime.continuation (ρ := Unit) s.runtime last ≠ none)
    (unstamped : ∀ q, e = .native (.pointer q) → q.gestureTimeMs = none) :
    ∃ late, Runtime.Native.Between late s.runtime staged.runtime ∧
    Runtime.Native.Stages s.runtime staged.runtime ((kept s).map (·.1.scale)) ((kept staged).map (·.1.scale)) ∧
    (∀ value, e ≠ .scale value) ∧ Asked late s op staged e := by
  cases a with
  | write | resume =>
    exact ⟨false,.refl _,.same ⟨rfl,rfl⟩,(fun _ no => by cases no),.quiet (Runtime.Native.hear_aside (by rintro _ ⟨⟩) ..).symm (fun _ _ => Runtime.Native.outlasts_none ..)
        fun _ eq => by cases eq⟩
  | focus | deliver =>
    exact ⟨false,⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩,.same ⟨rfl,rfl⟩,(fun _ no => by cases no),
      .quiet (Runtime.Native.hear_aside (by rintro _ ⟨⟩) ..).symm (fun _ _ => Runtime.Native.outlasts_none ..)
        fun _ eq => by cases eq⟩
  | step accepted =>
    obtain ⟨plain,⟨late,long,same,saved,asked⟩ | ⟨idle,saved,asked,new⟩⟩ := accepted.saves stored unstamped
    · refine ⟨late,?_,?_,plain,asked⟩
      · rw [same]
        exact ⟨.refl _,(Runtime.Native.restrain_between late _).gate,rfl,⟨long,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩
      · rw [same,saved]; exact .same ⟨rfl,rfl⟩
    have none_ : kept s = none := by
      cases h : kept s with
      | none => rfl
      | some x =>
        refine absurd (Option.isNone_iff_eq_none.mp ?_) (settled (by rw [h]; rfl))
        rw [← Runtime.Native.continuation_any (ρ := ρ),← stored.2.1,idle]
        rfl
    refine ⟨false,?_⟩
    rw [none_,saved,new]
    refine ⟨⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩,.resize ?_,plain,asked⟩
    dsimp only
    rw [BEq.comm]

end History
end LeanGtk.Win.Backend

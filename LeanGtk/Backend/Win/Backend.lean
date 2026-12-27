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
  private next : Option (HostInput μ ρ) := none
  private pending : List RawEvent := []
  private previous : Option (Snapshot.Context lim × Presentation.Target) := none
  private finished : Bool := false

-- The shim has its own upper bound. Check it even when a caller gives limits above the defaults.
private def target (scale : Scale) (size : Size) (bg : Rgba) : Result Presentation.Target := do
  let w := (scale.edge size.w).toNat
  let h := (scale.edge size.h).toNat
  Limits.default.check .side (max w h)
  return { w, h, background := bg }

private def commit (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) : Result (State σ μ ε ρ lim × Output μ ε) := do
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
    runtime := rt, commands := out.retryCommands, next, pending, finished, previous, damage }
  let idle := !more && !finished
  let external := { out with
    present, retryCommands := [], retry := [], wakeAt := none, exit := none }
  return (state, {
    outputs := #[external], uploaded := present.size, more, exit := out.exit
    readLimit := if idle then 128 else 0
    wakeAt := if idle then out.wakeAt.map (s.epoch + ·) else none })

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
    advance := fun s e cmds => Runtime.stepWith mode p s e cmds } rt out

private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × HostInput μ ρ) := do
  if s.finished then throw (.invalidArgument "Win32 window has exited")
  if s.next.isSome || !s.pending.isEmpty then
    let .pump := input | throw (.invalidArgument "Win32 continuation must be pumped")
    if let some e := s.next then return (s, e)
    if let e :: rest := s.pending then return ({ s with pending := rest }, .native e)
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
    return ({ s with decoder, pending := rest }, .native e)
  | .native (.window .closed) | .native (.window .disconnected) => return (s, input)
  | .native _ | .scale _ | .retry _ =>
    throw (.invalidArgument "Win32 requires validated native records")
  | .clock time => return (s, .clock (time - s.epoch))
  | _ => return (s, input)

/-- One bounded turn. All native input except the end goes through the event decoder. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s, e) ← accept state input
  let (rt, out) := s.advance s.runtime e s.commands
  commit s rt out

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
  let (rt, out) := s.advance s.runtime (.native (.text text)) s.commands
  commit s rt out

/-- Give the program a message of an accessibility action, with the lifetime of its view.
`Uia.State.action` has checked it. -/
def State.resume (s : State σ μ ε ρ lim) (pending : Host.Pending μ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.finished then
    throw (.protocol "Win32" "unexpected accessibility action")
  let (rt, out) := s.advance s.runtime (.retry [pending]) s.commands
  commit s rt out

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
  simp only [commit, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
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

end LeanGtk.Win.Backend

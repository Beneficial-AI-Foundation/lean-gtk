import LeanGtk.App.Windows
import LeanGtk.App.Runtime
import LeanGtk.Graphics.Png.Encode

/-! # Display-free host (Plan.md §3.3, §4.7 V-5/V-9/V-10, §5.9)

The caller chooses the fonts, viewport and virtual clock samples. A round
contains one external input and every runtime continuation it caused, including
lifecycle messages. Tasks and effects stay as data until the caller supplies
a completion. A paste into a text field stays open in the same way until `answer`
gives it the text of the clipboard. The continuation limit also makes cyclic application callbacks
fail explicitly instead of hanging a test.

Each budget is checked as in a native host (`Runtime.permit`, §4.1 S-7, review/PLAN.md §7b). One that asks for
more than the limits allow ends the round with the limit error, and the caller keeps the machine of before.
-/

namespace LeanGtk.Headless

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The text of the clipboard after the host has carried out these receipts. Only a write that passed
the gate counts, whether a program or a key of a text field asked for it. -/
def clipboardAfter (old : Option String) (records : List (Commands.Receipt μ ε)) : Option String :=
  records.foldl (fun old r => match r.request with
    | .privileged _ (.clipboardWrite text) => some text
    | _ => old) old

/-- A step's host transcript and the entire front on publication, even if the
backend received no damaged rectangles. -/
structure Step (μ ε : Type) where
  /-- What the runtime asked the host to do. -/
  output : HostOutput μ ε
  /-- The time of the step, in nanoseconds of the test's clock. -/
  time : Instant
  /-- Title of the window. -/
  title : String
  /-- The node with the keyboard focus. -/
  focus : Option NodeId
  /-- The whole image, if this step made a new frame. -/
  surface : Option Surface

/-- State at a yield to the external host. Keep the unissued command suffix
with its producer until a subsequent completion or clock sample frees space. -/
structure Machine (σ μ ε : Type) (lim : Limits) where
  /-- The runtime's state, with the model. -/
  state : Runtime.State σ μ lim
  /-- Commands that found no room yet. They are tried again with the next input. -/
  pending : List (Cmd μ ε)
  /-- The steps caused by the last input, or by the start. -/
  steps : Array (Step μ ε)
  /-- The text of the clipboard, `none` before the first write. A test can set it to what another
  program wrote. -/
  clipboard : Option String := none
  /-- The program has given its exit code, or the window or its connection is gone. No round is refused for
  a limit then. -/
  ended : Bool := false

/-- Read the actual displayed front, including unchanged pixels. -/
def Machine.surface (m : Machine σ μ ε lim) : Result Surface := do
  let some b := m.state.front | throw (.notFound "headless window")
  return b.surface

/-- The shape that the host was told last for the mouse pointer. Each step that changed it also has it
in `output.pointer`. -/
def Machine.pointer (m : Machine σ μ ε lim) : PointerShape := m.state.pointed

/-- The input that answers the paste which a text field asked for in the last steps, with the text of the
clipboard. `none` if there was no such paste, or if the clipboard has no text. -/
def Machine.paste? (m : Machine σ μ ε lim) : Option (HostInput μ ρ) := do
  let ticket ← (m.steps.toList.flatMap fun s => s.output.records.filterMap (·.request.ticket?)).getLast?
  return .pasted ticket (← m.clipboard)

/-- Encode a complete displayed image for a byte-for-byte golden assertion. -/
def Machine.png (m : Machine σ μ ε lim) : Result ByteArray := do
  Png.encode (← m.surface)

/-- Collect the program-visible and backend-visible result of one budget. -/
def observe (s : Runtime.State σ μ lim) (out : HostOutput μ ε) : Step μ ε :=
  ⟨out,s.host.clock.now,s.title,s.host.route.focus,
    if out.published then s.front.map (·.surface) else none⟩

private def settle (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Runtime.State σ μ lim × HostOutput μ ε) (clipboard : Option String := none)
    (ended : Bool := false) : Result (Machine σ μ ε lim) := do
  Runtime.permit ended first.1 first.2
  let mut result := first
  let mut ended := ended || first.2.exit.isSome
  let mut steps := #[observe first.1 first.2]
  let mut clipboard := clipboardAfter clipboard first.2.records
  for _ in [:lim.eventQueue] do
    let some event := Runtime.continuation (ρ := ρ) result.1 result.2
      | return ⟨result.1,result.2.retryCommands,steps,clipboard,ended⟩
    result := Runtime.stepWith mode p result.1 event result.2.retryCommands
    Runtime.permit ended result.1 result.2
    ended := ended || result.2.exit.isSome
    steps := steps.push (observe result.1 result.2)
    clipboard := clipboardAfter clipboard result.2.records
  if (Runtime.continuation (ρ := ρ) result.1 result.2).isSome then
    throw (.limitExceeded .eventQueue (lim.eventQueue + 1) lim.eventQueue)
  return ⟨result.1,result.2.retryCommands,steps,clipboard,ended⟩

/-- Launch a program and process its initial lifecycle batch. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) :=
  settle mode p (Runtime.startWith mode p cfg)

/-- Send one external input and drain all work for that input in order. -/
def send (p : Program σ μ ε ρ) (m : Machine σ μ ε lim) (event : HostInput μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) :=
  settle mode p (Runtime.stepWith mode p m.state event m.pending) m.clipboard (m.ended || event.lost)

/-- Answer the paste of a text field, if the last steps asked for one. The steps of the answer come behind
them. A script that wants something to happen before the answer sends `Machine.paste?` itself. -/
def answer (p : Program σ μ ε ρ) (m : Machine σ μ ε lim) (mode : Runtime.Mode μ := .ordinary) :
    Result (Machine σ μ ε lim) := do
  let some input := m.paste? (ρ := ρ) | return m
  let next ← send p m input mode
  return {next with steps := m.steps ++ next.steps}

/-- Tell the `.fullScreen` subscriptions that the window has entered full screen or left it, as a
driver does when the system reports it. This does not change the window itself. -/
def fullScreen (p : Program σ μ ε ρ) (m : Machine σ μ ε lim) (on : Bool)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) :=
  send p m (m.state.fullScreenInput on) mode

namespace Multi

/-- Keep the actual surface underlying each publication for headless replay. -/
structure Sample (μ ε : Type) where
  output : Windows.Output μ ε
  surfaces : Array (WindowRoster.Owner × Surface)

/-- All budgets settled by one external input, including lifecycle callbacks. -/
structure Round (σ μ ε ρ : Type) (lim : Limits) where
  machine : Windows.Machine σ μ ε ρ lim
  steps : Array (Sample μ ε)
  /-- As `Headless.Machine.clipboard`. All windows share it. -/
  clipboard : Option String := none
  /-- The program has given its exit code, or the connection is gone. The loss of one window alone ends
  nothing. -/
  ended : Bool := false

/-- Inspect the complete front of a currently live key. -/
def Round.surface (r : Round σ μ ε ρ lim) (key : WindowKey) : Result Surface := do
  let some w := r.machine.state.lookup key | throw (.notFound "headless window key")
  let some front := w.front | throw (.notFound "headless window surface")
  return front.surface

/-- The shape that the host was told last for the mouse pointer in a currently live window. Each step
that changed it also has it in `output.pointers`. -/
def Round.pointer (r : Round σ μ ε ρ lim) (key : WindowKey) : Result PointerShape := do
  let some owner := r.machine.state.roster.owner? key | throw (.notFound "headless window key")
  return r.machine.told owner

/-- Encode a full current front for byte-level comparisons. -/
def Round.png (r : Round σ μ ε ρ lim) (key : WindowKey) : Result ByteArray := do
  Png.encode (← r.surface key)

private def sample (m : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε) :
    Sample μ ε :=
  ⟨out,out.frames.filterMap fun frame => do
    let w ← m.state.windows[frame.owner]?
    let front ← w.front
    return (frame.owner,front.surface)⟩

private def settle (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (initial : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) (clipboard : Option String := none)
    (ended : Bool := false) : Result (Round σ μ ε ρ lim) := do
  initial.1.permit ended initial.2
  let mut ended := ended || initial.2.exit.isSome
  let mut machine := initial.1
  let mut steps := #[sample machine initial.2]
  let mut clipboard := clipboardAfter clipboard (initial.2.records.toList.map (·.2))
  for _ in [:lim.eventQueue] do
    if !machine.busy then return ⟨machine,steps,clipboard,ended⟩
    let (next,out) := Windows.resume p machine mode
    next.permit ended out
    ended := ended || out.exit.isSome
    machine := next
    steps := steps.push (sample next out)
    clipboard := clipboardAfter clipboard (out.records.toList.map (·.2))
  if machine.busy then throw (.limitExceeded .eventQueue (lim.eventQueue+1) lim.eventQueue)
  return ⟨machine,steps,clipboard,ended⟩

/-- Start one application and settle initial lifecycles in declaration order. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) : Result (Round σ μ ε ρ lim) := do
  settle mode p (← Windows.start p cfg mode)

/-- Advance the same shared model while preserving owner-qualified retries. -/
def send (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim) (input : Windows.Input μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Round σ μ ε ρ lim) := do
  settle mode p (← Windows.step p r.machine input mode) r.clipboard (r.ended || input.lost)

/-- The inputs that answer the pastes which text fields asked for in the last steps, each for the window
that asked. Empty if the clipboard has no text. -/
def Round.pastes (r : Round σ μ ε ρ lim) : List (Windows.Input μ ρ) :=
  match r.clipboard with
  | none => []
  | some text => r.steps.toList.flatMap fun s => s.output.records.toList.filterMap fun x =>
      x.2.request.ticket?.map (.pasted x.1 · text)

/-- `Headless.answer` for all windows. -/
def answer (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim) (mode : Runtime.Mode μ := .ordinary) :
    Result (Round σ μ ε ρ lim) := do
  let mut r := r
  for input in r.pastes do
    let next ← send p r input mode
    r := {next with steps := r.steps ++ next.steps}
  return r

/-- `Headless.fullScreen` for one of several windows. Each message is an input of its own. -/
def fullScreen (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim) (key : WindowKey) (on : Bool)
    (mode : Runtime.Mode μ := .ordinary) : Result (Round σ μ ε ρ lim) := do
  let some owner := r.machine.state.roster.owner? key | throw (.notFound "headless window key")
  let some w := r.machine.state.windows[owner]? | throw (.notFound "headless window key")
  let mut r := {r with steps := #[]}
  for msg in Route.fullScreen w.subscriptions on do
    let next ← send p r (.service owner msg) mode
    r := {next with steps := r.steps ++ next.steps}
  return r

/-- Run a finite script and collect every transcript and published front. -/
def replay (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (inputs : List (Windows.Input μ ρ))
    (mode : Runtime.Mode μ := .ordinary) : Result (Round σ μ ε ρ lim) := do
  let mut r ← start p cfg mode
  let mut history := r.steps
  for input in inputs do
    r ← send p r input mode
    history := history ++ r.steps
  return {r with steps := history}

end Multi

/-! ## Exact equations for the continuation loops -/

/-- Work still remains after the allowed extra budgets. -/
def exhausted (lim : Limits) : Error :=
  .limitExceeded .eventQueue (lim.eventQueue+1) lim.eventQueue

/-- Structural form of the single-window loop, including its last
continuation check after exactly the allowed number of iterations. -/
def drain (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (fuel : Nat)
    (current : Runtime.State σ μ lim × HostOutput μ ε) (steps : Array (Step μ ε))
    (clipboard : Option String) (ended : Bool) : Result (Machine σ μ ε lim) :=
  match Runtime.permit ended current.1 current.2 with
  | .error e => .error e
  | .ok () => match Runtime.continuation (ρ := ρ) current.1 current.2 with
    | none => .ok ⟨current.1,current.2.retryCommands,steps,clipboard,ended || current.2.exit.isSome⟩
    | some event => match fuel with
      | 0 => .error (exhausted lim)
      | n+1 =>
        let next := Runtime.stepWith mode p current.1 event current.2.retryCommands
        drain mode p n next (steps.push (observe next.1 next.2))
          (clipboardAfter clipboard next.2.records) (ended || current.2.exit.isSome)

private theorem settle_eq (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Runtime.State σ μ lim × HostOutput μ ε) (clipboard : Option String) (ended : Bool) :
    settle mode p first clipboard ended = drain mode p lim.eventQueue first
      #[observe first.1 first.2] (clipboardAfter clipboard first.2.records) ended := by
  simp only [settle,Std.Legacy.Range.forIn_eq_forIn_range']
  have size : (List.range' 0 ([:lim.eventQueue]).size).length = lim.eventQueue := by simp
  conv => rhs; arg 3; rw [← size]
  generalize List.range' 0 ([:lim.eventQueue]).size = xs
  generalize #[observe first.1 first.2] = steps
  generalize clipboardAfter clipboard first.2.records = text
  induction xs generalizing first steps text ended with
  | nil =>
    unfold drain
    cases Runtime.permit ended first.1 first.2 <;>
      cases event : Runtime.continuation (ρ := ρ) first.1 first.2 <;>
      simp [List.forIn_nil,bind,Except.bind,pure,Except.pure,event,exhausted,
        throw,throwThe,MonadExceptOf.throw]
  | cons n xs ih =>
    rw [List.length_cons,drain]
    cases asked : Runtime.permit ended first.1 first.2 with
    | error => rfl
    | ok =>
      simp only [List.forIn_cons]
      cases event : Runtime.continuation (ρ := ρ) first.1 first.2 with
      | none => rfl
      | some e =>
        dsimp only
        rw [← ih]
        simp only [bind,Except.bind]
        cases Runtime.permit (ended || first.2.exit.isSome) (Runtime.stepWith mode p first.1 e first.2.retryCommands).1
          (Runtime.stepWith mode p first.1 e first.2.retryCommands).2 <;> rfl

/-- The first output is already part of the transcript before draining. -/
def roundFrom (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Runtime.State σ μ lim × HostOutput μ ε) (clipboard : Option String) (ended : Bool) :=
  drain mode p lim.eventQueue first #[observe first.1 first.2] (clipboardAfter clipboard first.2.records) ended

theorem start_eq (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) :
    start p cfg mode = roundFrom mode p (Runtime.startWith mode p cfg) none false :=
  settle_eq ..

theorem send_eq (p : Program σ μ ε ρ) (m : Machine σ μ ε lim)
    (event : HostInput μ ρ) (mode : Runtime.Mode μ) :
    send p m event mode =
      roundFrom mode p (Runtime.stepWith mode p m.state event m.pending) m.clipboard
        (m.ended || event.lost) :=
  settle_eq ..

namespace Multi

/-- One observed publication with exactly the surfaces selected by the loop. -/
def observe (m : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε) := sample m out

/-- Structural form of the window-loop continuation budget. The machine and the output of the last
budget are checked first. -/
def drain (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (fuel : Nat)
    (current : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) (steps : Array (Sample μ ε))
    (clipboard : Option String) (ended : Bool) : Result (Round σ μ ε ρ lim) :=
  match current.1.permit ended current.2 with
  | .error e => .error e
  | .ok () =>
    if !current.1.busy then .ok ⟨current.1,steps,clipboard,ended || current.2.exit.isSome⟩
    else match fuel with
      | 0 => .error (exhausted lim)
      | n+1 =>
        let next := Windows.resume p current.1 mode
        drain mode p n next (steps.push (observe next.1 next.2))
          (clipboardAfter clipboard (next.2.records.toList.map (·.2))) (ended || current.2.exit.isSome)

/-- The first budget is charged once, separately from the continuations. -/
def roundFrom (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) (clipboard : Option String) (ended : Bool) :=
  drain mode p lim.eventQueue first #[observe first.1 first.2]
    (clipboardAfter clipboard (first.2.records.toList.map (·.2))) ended

private theorem settle_eq (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) (clipboard : Option String) (ended : Bool) :
    settle mode p first clipboard ended = roundFrom mode p first clipboard ended := by
  simp only [settle,roundFrom,observe,Std.Legacy.Range.forIn_eq_forIn_range']
  have size : (List.range' 0 ([:lim.eventQueue]).size).length = lim.eventQueue := by simp
  conv => rhs; arg 3; rw [← size]
  generalize List.range' 0 ([:lim.eventQueue]).size = xs
  generalize #[sample first.1 first.2] = steps
  generalize clipboardAfter clipboard (first.2.records.toList.map (·.2)) = text
  induction xs generalizing first steps text ended with
  | nil =>
    unfold drain
    cases first.1.permit ended first.2 <;> cases busy : first.1.busy <;>
      simp [List.forIn_nil,bind,Except.bind,pure,Except.pure,busy,exhausted,
        throw,throwThe,MonadExceptOf.throw]
  | cons n xs ih =>
    rw [List.length_cons,drain]
    cases asked : first.1.permit ended first.2 with
    | error => rfl
    | ok =>
      simp only [List.forIn_cons]
      cases busy : first.1.busy with
      | false => rfl
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
        rw [← ih]
        simp only [bind,Except.bind,observe]
        cases (Windows.resume p first.1 mode).1.permit (ended || first.2.exit.isSome)
          (Windows.resume p first.1 mode).2 <;> rfl

theorem start_eq (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) :
    start p cfg mode = (Windows.start p cfg mode >>= fun first => roundFrom mode p first none false) := by
  simp only [start,settle_eq]

theorem send_eq (p : Program σ μ ε ρ) (r : Round σ μ ε ρ lim)
    (event : Windows.Input μ ρ) (mode : Runtime.Mode μ) :
    send p r event mode = (Windows.step p r.machine event mode >>= fun first =>
      roundFrom mode p first r.clipboard (r.ended || event.lost)) := by
  simp only [send,settle_eq]

end Multi
end LeanGtk.Headless

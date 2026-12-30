import LeanGtk.App.Windows

/-! # The window runtime (Plan.md §3.3, §4.6 H-1, §4.7 V-5/V-9/V-10, §4.8 A-5, §4.11 C-1)

The X11 driver runs every program through `LeanGtk/App/Windows.lean`, also a program with one
window. These statements are about the three functions that it calls: `Windows.start`,
`Windows.step` for a new input, and `Windows.resume` for the rest of an input. They hold for any
number of windows, for programs with and without local state, and with and without the clipboard
slot that X11 uses.

What the user of an X11 program is promised:

* **Order, exactly once.** The model is the result of the update function applied to the processed
  messages, one after the other. Each command of `init` and of `update` is executed once and in
  order, or it still waits (`window_runtime_order`, and for a whole run `window_runtime_run`). The
  only other commands are the clipboard writes that the keys of a text field ask for. A paste into a
  text field is no command. Its request reaches the host behind all commands, once none of them waits.
* **Budget.** One turn processes at most `Limits.msgsPerFrame` messages. The rest stays queued in
  order (`window_runtime_budget`), no window with messages is forgotten (`window_runtime_kept`),
  and an input does not go on for ever (`window_runtime_progress`).
* **Authority.** A protected command is carried out only with an activation that is live in the
  window it came from (`window_runtime_authority`).
* **Frames.** Nothing is drawn or executed in the middle of an input. A frame shows the declaration
  that belongs to the final model, and input is then tested against the tree that was drawn
  (`window_runtime_frame`, and for a whole run `window_runtime_source`).
* **Rest.** A frame is asked for only if there is something to draw (`window_runtime_schedule`).
* **Same as the other drivers.** For the window whose turn it is, the messages, the events, the new
  model and the new commands are those of `Runtime.stepWith` (`window_runtime_matches`).

**Hypotheses.** Most statements need none. `window_runtime_progress` needs positive limits, which
the X11 driver checks before it starts. "No window is forgotten" needs that it was so before, which
holds from the start and is kept by everything the host can do.

**Not promised**, because it is not so: the two runtimes do not treat a *clock* input alike. Here a
periodic subscription belongs to the application and a delayed command to its window, so all delayed
messages come before all periodic ones. `Runtime.stepWith` sorts both by their due time
(`suite app.windowRuntime` has the smallest example). The two also execute commands at different
moments: this one after the last message of an input, the other after each budget.

`step` is `accept` followed by one turn, and `start` ends with one turn (`window_runtime_turns`).
So a statement about `resume` with any machine is about these too.
-/

namespace LeanGtk.Spec

open LeanGtk.Windows WindowRoster

/-- SECONDARY SPEC
V-9. `step` refuses a new input while an old one is unfinished. Otherwise it admits the input and
does one turn. Admission changes no model, forgets no command and touches no window's host state,
so it creates no activation. Its errors are put before those of the turn. `start` is one turn of a
machine with the initial model and commands, without messages and without any live activation. -/
def window_runtime_turns : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ),
    (∀ (m next : Machine σ μ ε ρ lim) (input : Windows.Input μ ρ) (out : Windows.Output μ ε),
      Windows.step p m input mode = .ok (next,out) →
      m.busy = false ∧ ∃ t errors, Windows.accept m input = .ok (t,errors) ∧ Admitted m t ∧
        next = (Windows.resume p t mode).1 ∧
        out = {(Windows.resume p t mode).2 with
          errors := errors.toArray ++ (Windows.resume p t mode).2.errors}) ∧
    ∀ (cfg : Runtime.Config μ lim) (serialize : Bool) (next : Machine σ μ ε ρ lim)
      (out : Windows.Output μ ε), Windows.start p cfg mode serialize = .ok (next,out) →
      ∃ (t : Machine σ μ ε ρ lim) (first : Owner), (next,out) = Windows.resume p t mode ∧
        t.todo = [] ∧ t.state.model = p.init.1 ∧ t.waiting = p.init.2.map (first,·) ∧
        t.clipboard = none ∧
        ∀ (o : Owner) w, t.state.windows[o]? = some w → ∀ token,
          w.host.route.activation.accepts lim token = false

/-- What the order of messages and commands means for one turn from `m` to `next`. `folded` applies
the update function to the processed messages, oldest first. The receipts of this turn followed by
the commands that wait afterwards are exactly the commands that waited before, then what the
keys for copy and cut in a text field ask for in this turn (`Machine.fieldWrites`), then the new ones of
the program. The last two belong to the window whose turn it is. Behind these receipts, which have no
ticket, come those of the pastes that the host is told now (`asked`). They and the pastes that wait
afterwards are among those that were waiting or are new (`Machine.asking`), none twice. A paste is told
only if no command waits. The receipts are in the output, but an accepted clipboard request may be in its
slot. -/
def WindowOrder {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m next : Machine σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop :=
  let batch := folded mode p m.state.model out.processed
  next.state.model = batch.model ∧
  ∃ (o : Owner) (issued : List (Owner × Commands.Receipt μ ε)) (asked : List (Owner × Nat)),
    (∀ x ∈ out.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
    issued.map (fun x => (x.1,x.2.command)) ++ next.waiting =
      m.waiting ++ (m.fieldWrites p ++ batch.commands).map (o,·) ∧
    (∀ x ∈ issued, x.2.request.ticket? = none) ∧
    (asked ++ next.pastes).Sublist (m.asking p) ∧ (asked ≠ [] → next.waiting = []) ∧
    Delivered m.clipboard (issued ++ asked.map fun x => (x.1,.paste x.2)) out.records.toList next.clipboard

/-- PRIMARY SPEC
V-10, V-5. In every turn of the window runtime, for a new input and for the rest of an old one, the
new model is the update function applied to the processed messages in order. Every command is
executed exactly once, in the order in which it was issued, or it still waits with the window it
came from. Nothing is lost, repeated or moved. A step is described from the machine `t` that has
admitted the input, which has the model and the waiting commands of `m` (`Admitted`). -/
def window_runtime_order : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim),
    WindowOrder mode p m (Windows.resume p m mode).1 (Windows.resume p m mode).2 ∧
    ∀ input next out, Windows.step p m input mode = .ok (next,out) →
      ∃ t errors, Windows.accept m input = .ok (t,errors) ∧ Admitted m t ∧ WindowOrder mode p t next out

/-- PRIMARY SPEC
V-10, V-5. The same for a whole run: a start, any inputs and continuations, and between them
anything the host does that leaves the model, the declared windows and the waiting commands alone,
such as a clipboard answer. The model is the update function applied to all messages since the start. All
receipts, put in one list, without the pastes into a text field, and the commands that still wait are the
commands of `init` followed by those of all updates. Between these are only clipboard writes that the keys of a text field asked for (`Mixed`);
`window_runtime_order` says for each turn which they are, and which pastes there are. The host got each
of these receipts, also those of the pastes, once and in order, through the outputs or through the
clipboard slot.

**Covered:** the runtime without a profile. The budgets of a restricted application are other functions, and
`restricted_runtime_run` is about them. -/
def window_runtime_run : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (seen : List (Owner × μ))
    (records slots : List (Owner × Commands.Receipt μ ε)),
    Run p mode m seen records slots →
    let batch := folded mode p p.init.1 seen
    m.state.model = batch.model ∧
    ∃ (issued : List (Owner × Commands.Receipt μ ε)) (every : List (Bool × Cmd μ ε)),
      (issued.filter (·.2.request.ticket?.isNone)).map (·.2.command) ++ m.waiting.map Prod.snd =
        every.map Prod.snd ∧
      Mixed every (p.init.2 ++ batch.commands) ∧
      records.Sublist issued ∧ slots.Sublist issued ∧ issued.length = records.length + slots.length

/-- PRIMARY SPEC
V-5. In every run the declared windows, from which all frames are drawn, are those of one value of
the model: the value after all messages so far, or an earlier one if the last declaration was
refused, if the application is ending, or if the current input is not finished. So all windows that
one turn draws show the same value. A window that is not drawn, or whose drawing failed, keeps its
old picture.

**Covered:** the runtime without a profile. The budgets of a restricted application are other functions, and
`restricted_runtime_source` is about them. -/
def window_runtime_source : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (seen : List (Owner × μ))
    (records slots : List (Owner × Commands.Receipt μ ε)),
    Run p mode m seen records slots →
    ∃ past, past <+: seen ∧ p.windows (folded mode p p.init.1 past).model lim
      m.state.cfg.context.scale = .ok m.state.declared

/-- PRIMARY SPEC
V-9. Every turn processes at most `msgsPerFrame` messages, for a new input and for the rest of an
old one. They are the live messages of the oldest part of the window's queue, and that part and the
rest are the whole queue in order. If something is left, the turn draws nothing and executes no
command, the machine is busy, the rest of the queue is unchanged, and the messages that found the
queue full are the next thing this window gets. The turns of other windows stay behind it. -/
def window_runtime_budget : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim),
    let next := (Windows.resume p m mode).1
    let out := (Windows.resume p m mode).2
    out.processed.length ≤ lim.msgsPerFrame ∧
    (∀ input next out, Windows.step p m input mode = .ok (next,out) →
      out.processed.length ≤ lim.msgsPerFrame) ∧
    (¬m.settles p → out.records = #[] ∧ out.frames = #[]) ∧
    ∀ o e w, m.turn? = some (o,e,w) →
      let incoming := Runtime.receiveInput p (m.single w) e
      let part := Host.drain incoming.state
      out.processed = part.messages.map (o,·) ∧ out.events = incoming.events.map (o,·) ∧
      part.items.toList ++ part.state.queue.items.toList = incoming.state.queue.items.toList ∧
      (¬m.settles p → next.busy = true ∧
        next.todo = (if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: m.todo.tail
          else if !part.state.queue.items.isEmpty then (o,.pump) :: m.todo.tail
          else m.todo.tail) ∧
        ∃ v, next.state.windows[o]? = some v ∧ v.host.queue = part.state.queue)

/-- PRIMARY SPEC
V-9. No window with queued messages is forgotten: it always has a turn to come. This is so after
the start and stays so in every turn, every input, every clipboard answer and every file drop. So
when the machine is not busy, no window has an unprocessed message. -/
def window_runtime_kept : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ),
    (∀ (cfg : Runtime.Config μ lim) serialize (next : Machine σ μ ε ρ lim) out,
      Windows.start p cfg mode serialize = .ok (next,out) → next.Kept) ∧
    ∀ m : Machine σ μ ε ρ lim, m.Kept →
      (Windows.resume p m mode).1.Kept ∧
      (∀ input next out, Windows.step p m input mode = .ok (next,out) → next.Kept) ∧
      (∀ o msg next, m.completeClipboard o msg = .ok next → next.Kept) ∧
      (∀ o text next, m.completePaste o text = .ok next → next.Kept) ∧
      (∀ o d next, m.fileDrop o d = some next → next.Kept) ∧
      (m.busy = false → ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[])

/-- PRIMARY SPEC
V-9. With positive limits an unfinished input comes to its end. A turn that continues it, and does
not settle it, either finishes with this window, so that one window less has a turn to come, or
leaves the same window with fewer messages. -/
def window_runtime_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim),
    m.turn? = some (o,e,w) → continues e = true → 0 < lim.eventQueue → 0 < lim.msgsPerFrame →
    ¬m.settles p →
    let next := (Windows.resume p m mode).1
    next.todo = m.todo.tail ∨
    (∃ e' v, next.turn? = some (o,e',v) ∧ continues e' = true ∧ next.todo = (o,e') :: m.todo.tail) ∧
      next.load p < m.load p

/-- What the authority of receipts means. Every receipt is `Authentic`: its command was executed
against the ledger and the session of its own window, or its window is closed. A receipt that lets a
protected action through carries exactly the action and the token of its command, and the ledger of
that window accepts the token now. The only other receipt is that of a paste into a text field which
waits in this turn (`Machine.asking`). It carries nothing but its ticket. -/
def WindowAuthority {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (receipts : List (Owner × Commands.Receipt μ ε)) : Prop :=
  ∀ x ∈ receipts, (Authentic (m.judge p) x ∨
      ∃ ticket, (x.1,ticket) ∈ m.asking p ∧ x.2 = .paste ticket) ∧
    ∀ token op, x.2.request = .privileged token op →
      x.2.command = Cmd.guarded token op ∧
      ∃ route, m.judge p x.1 = some route ∧ route.activation.accepts lim token = true

/-- PRIMARY SPEC
C-1, C-0. In every turn, each receipt that reaches the host, through the output or through the
clipboard slot, comes from the execution of its own command or is a paste into a text field. A protected action is let through only
with a token that the ledger of the window that sent the command accepts at that moment. A token of
another window, an old one or one of a closed window lets nothing through. For a new input, `m` is
the machine after the input was admitted (`window_runtime_turns`). -/
def window_runtime_authority : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim),
    let next := (Windows.resume p m mode).1
    let out := (Windows.resume p m mode).2
    WindowAuthority p m out.records.toList ∧
    (m.clipboard = none → WindowAuthority p m next.clipboard.toList) ∧
    ∀ input next out, Windows.step p m input mode = .ok (next,out) →
      ∃ t errors, Windows.accept m input = .ok (t,errors) ∧ Admitted m t ∧
        WindowAuthority p t out.records.toList ∧
        (m.clipboard = none → WindowAuthority p t next.clipboard.toList)

/-- What the frames of one turn mean. All of them show one declaration of windows. If a message was
processed since the last publication, and the application is not ending, it is the declaration of
the final model. The state that a drawn window has afterwards is that of its publication: the tree
that input is tested against, the title and the pixels belong to one prepared frame of its own part
of the declaration (`Runtime.WindowFrame`). -/
def WindowFrames {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m next : Machine σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop :=
  (out.frames ≠ #[] → next.state.stopping = false →
    if m.changed || !(mode.application (out.processed.map Prod.snd)).isEmpty then
      p.windows next.state.model lim next.state.cfg.context.scale = .ok next.state.declared
    else next.state.declared = m.state.declared) ∧
  ∀ f ∈ out.frames, ∃ spec ∈ next.state.declared.windows, spec.key = f.owner.key ∧
    ∃ (w : WindowState μ lim) (subs : List (Sub μ)),
      let post := Runtime.publishWindow mode w spec subs
      next.state.windows[f.owner]? = some post.state ∧
      f = ⟨f.owner,post.state.title,spec.options,post.ops,post.state.host.route.focus⟩ ∧
      Nonempty (Runtime.WindowFrame mode w spec subs post)

/-- PRIMARY SPEC
V-5, H-1. The window runtime draws only after the last message of an input, and what it draws is
described by `WindowFrames`: one model value for all windows, and for each window the same prepared
frame on the screen and in the hit test. This says nothing about a window that is not drawn. -/
def window_runtime_frame : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim),
    ((Windows.resume p m mode).2.frames ≠ #[] → m.settles p) ∧
    WindowFrames mode p m (Windows.resume p m mode).1 (Windows.resume p m mode).2 ∧
    ∀ input next out, Windows.step p m input mode = .ok (next,out) → WindowFrames mode p m next out

/-- What the plan of a machine means. It asks for a frame exactly when an input is unfinished, or
the application runs and something moves: a global message or frame subscription, or a live window
with a change, a message or an animation. If it asks for no frame, and there is no timer and no
waiting gesture, it asks for no wake at all. -/
def WindowDemand {σ μ ε ρ : Type} {lim : Limits} (m : Machine σ μ ε ρ lim)
    (plan : Scheduler.Plan) : Prop :=
  plan.frame = (m.busy || !m.state.stopping &&
    (!m.state.global.queue.items.isEmpty || Host.animation m.state.subscriptions ||
      m.state.roster.owners.any fun o => (m.state.windows[o]?).any drawing)) ∧
  (plan.frame = false → m.state.global.commands.timers.deadline = none →
    Route.deadline m.state.global.route = none →
    (∀ o ∈ m.state.roster.owners, ∀ w, m.state.windows[o]? = some w →
      w.host.commands.timers.deadline = none ∧ Route.deadline w.host.route = none) →
    plan.wakeAt = none)

/-- PRIMARY SPEC
A-5, V-9. The plan that every turn returns asks for a frame only if there is something to draw or
to process, and an idle application gets no wake (`WindowDemand`). -/
def window_runtime_schedule : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim),
    WindowDemand (Windows.resume p m mode).1 (Windows.resume p m mode).2.plan ∧
    ∀ input next out, Windows.step p m input mode = .ok (next,out) → WindowDemand next out.plan

/-- What it means that a turn for window `o` agrees with a step `one` of the single-window runtime:
the same messages, the same events and the same model. What the keys for copy and cut in a text field ask
for (`writes`) and the new commands of the program are what the step executed or kept. Pastes into a text
field are no commands and are left out (`Commands.commanded`). -/
def WindowMatches {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m next : Machine σ μ ε ρ lim) (out : Windows.Output μ ε) (o : Owner)
    (writes : List (Cmd μ ε)) (one : Runtime.State σ μ lim × HostOutput μ ε) : Prop :=
  next.state.model = one.1.model ∧
  out.processed = one.2.processed.map (o,·) ∧ out.events = one.2.events.map (o,·) ∧
  writes ++ (folded mode p m.state.model out.processed).commands =
    (Commands.commanded one.2.records).map Commands.Receipt.command ++ one.2.retryCommands

/-- PRIMARY SPEC
V-5, V-9, V-10. A turn of the window runtime does what the runtime of the other drivers does for the
same window: `m.single w` is that window with the model of the application, and
`Runtime.stepWith` on it processes the same messages, reports the same events, and gives the same
model and the same new commands. `step` does this for every input that is addressed to one window.
It is not said of clock and appearance inputs, which go to all windows, and not of the drawing or of
the moment at which commands are executed. -/
def window_runtime_matches : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (o : Owner) (e : HostInput μ ρ) (w : WindowState μ lim),
    (m.turn? = some (o,e,w) →
      WindowMatches mode p m (Windows.resume p m mode).1 (Windows.resume p m mode).2 o
        (Runtime.receiveInput p (m.single w) e).writes (Runtime.stepWith mode p (m.single w) e)) ∧
    ∀ input next out, input.addressed? = some (o,e) → m.state.windows[o]? = some w →
      Windows.step p m input mode = .ok (next,out) →
      WindowMatches mode p m next out o (Runtime.receiveInput p (m.single w) e).writes
        (Runtime.stepWith mode p (m.single w) e)

end LeanGtk.Spec

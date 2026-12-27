import LeanGtk.App.Runtime

/-! # Single-window runtime (Plan.md §3.3, §4.1 S-7, §4.7 V-5/V-9/V-10, §4.8 A-5) -/

namespace LeanGtk.Spec

open LeanGtk.Runtime

/-- PRIMARY SPEC
Preserve the reference fold and project exactly its issued commands, including
unissued commands for retry, with tasks and effects in order (V-10). What the keys for copy and cut in
a text field ask for (`Host.Output.writes`) comes before the commands of the same update. A paste into a
text field is no command. The receipts of commands (`issued`) have no ticket, and after them comes at
most one receipt with a ticket: that of the open paste (`openPaste`). It comes only if no command has to
be retried, and otherwise it waits in the state. It is never an effect or a task. -/
def runtime_order : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let result := stepWith mode p s e cs
    let out := result.2
    let batch := (mode.application out.processed).foldl (Snapshot.update p) ⟨s.model,[]⟩
    result.1.model = batch.model ∧
    (∃ issued, (∀ r ∈ issued, r.request.ticket? = none) ∧
      (if out.retryCommands.isEmpty then
        out.records = issued ++ (openPaste s (receiveInput p s e)).toList.map .paste ∧ result.1.paste = none
       else out.records = issued ∧ result.1.paste = openPaste s (receiveInput p s e)) ∧
      issued.map Commands.Receipt.command ++ out.retryCommands =
        cs ++ ((receiveInput p s e).writes ++ batch.commands)) ∧
    out.effects.toList = out.records.filterMap (fun r => Commands.effect? r.request) ∧
    out.tasks.toList = out.records.filterMap (fun r => Commands.task? r.request) ∧
    out.effects.toList.map Prod.snd =
      (out.records.map Commands.Receipt.command).filterMap Commands.appEffect

/-- PRIMARY SPEC
Every step processes one bounded prefix in queue order. Stale owners are
filtered before update and local edits count against the budget (V-9). -/
def runtime_budget : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let out := (stepWith mode p s e cs).2
    out.processed = part.messages ∧ out.processed.length ≤ lim.msgsPerFrame ∧
    (mode.application out.processed).length ≤ lim.msgsPerFrame ∧
    part.items.toList ++ part.state.queue.items.toList = incoming.state.queue.items.toList

/-- PRIMARY SPEC
A continuation retains the precise FIFO and suffix without publishing a new
frame, changing the front, or installing staged handlers (V-5, V-9). -/
def runtime_defer : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let incoming := receiveInput p s e
    let part := Host.drain incoming.state
    let result := stepWith mode p s e cs
    (!(incoming.retry.isEmpty && part.state.queue.items.isEmpty)) →
      result.2.published = false ∧ result.2.present = #[] ∧
      result.1.host.queue = part.state.queue ∧ result.2.retry = incoming.retry ∧
      result.1.host.route = incoming.state.route ∧ result.1.front = s.front

/-- PRIMARY SPEC
Dirty state, pending messages or animation request a frame, and only these do.
A quiescent window without timer or gesture deadlines schedules no wake (A-5, V-9). -/
def runtime_schedule : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let (next,out) := stepWith mode p s e cs
    out.frame = (next.dirty || (!out.retry.isEmpty || !next.host.queue.items.isEmpty) ||
      Host.animation next.subscriptions ||
      Scheduler.running next.animation.clock (next.animation.allDeadlines next.transitions)) ∧
    (out.frame = false → next.host.commands.timers.deadline = none →
      Route.deadline next.host.route = none → out.wakeAt = none)

/-- PRIMARY SPEC
All runtime queues and pending jobs fit the configured capacity. Cached
surface storage respects the configured area bound (S-7). -/
def runtime_bounds : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let n := (stepWith mode p s e cs).1
    n.host.queue.items.size ≤ lim.eventQueue ∧
    n.host.commands.timers.entries.length ≤ lim.eventQueue ∧
    n.host.commands.jobs.length ≤ lim.eventQueue ∧
    n.host.commands.effects.length ≤ lim.eventQueue ∧
    ∀ b, n.front = some b → b.surface.bytes.size = 4 * b.surface.w * b.surface.h ∧
      b.surface.bytes.size ≤ 4 * lim.side * lim.side

/-- PRIMARY SPEC
Every publication uses one final model after draining this input. The
installed tree, title, sampled geometry, reference pixels and native uploads agree (V-5). -/
def runtime_snapshot : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let incoming := receiveInput p s e
    let w := update mode p s incoming cs e
    let (n,out) := stepWith mode p s e cs
    out.published →
      incoming.take.2.settled ∧
      ∃ (f : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
        Snapshot.buildWith mode.prepare w.state.cfg.context p w.state.tree
          ⟨n.model,[]⟩ = .ok f ∧
        w.state.prepare f = .ok a ∧
        n.animation = a.animation w.state ∧ n.transitions = a.layers ∧
        n.host.route.root = some (a.frame w.state).layout.root ∧
        n.host.route.scope = Focus.Scope.ofTree (a.frame w.state).layout.root
          (Host.routing w.state.cfg.host (p.subscriptions w.state.model)).focusable ∧
        n.host.route.session =
          (Lifecycle.step w.state.host.route.session (some (a.frame w.state).layout.root.source)).1 ∧
        n.title = (p.scene n.model).title ∧ n.tree = some f.tree ∧
        ∃ b, n.front = some b ∧ b.capture = a.capture w.state ∧
          b.surface = Presentation.fresh w.state.cfg.target (a.frame w.state).displayList ∧
          out.present = Presentation.upload w.state.cfg.target.format b.surface
            (Presentation.dirty w.state.cfg.target (w.state.front.map Cache.toFront)
              (a.frame w.state).displayList)

/-- PRIMARY SPEC
While a resumed input remains unsettled, every continuation with positive
limits strictly reduces its remaining message count (V-9). -/
def runtime_progress : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (xs : List (Host.Pending μ)) (cs : List (Cmd μ ε)),
    0 < lim.eventQueue → 0 < lim.msgsPerFrame →
    let o := Host.offer s.host xs
    let result := stepWith mode p s (.retry xs) cs
    (!(o.retry.isEmpty && (Host.drain o.state).state.queue.items.isEmpty)) →
      result.1.host.queue.items.size + result.2.retry.length <
        s.host.queue.items.size + xs.length

/-- PRIMARY SPEC
Every publication installs the prepared scroll motion and the live input
geometry of that frame. Viewports, thumbs and arbitrary captured drags stay
in bounds, and hit testing selects the last eligible occurrence (L-10, H-1). -/
def runtime_scroll : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let w := update mode p s (receiveInput p s e) cs e
    let (n,out) := stepWith mode p s e cs
    out.published →
      ∃ (f : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
        w.state.prepare f = .ok a ∧ n.animation.scroll = a.scroll.state ∧
        let root := (a.frame w.state).layout.root
        n.host.route.root = some root ∧
        (∀ t ∈ Focus.nodes root, t.source.kind = .scrollView →
          let v := t.box.scrollState
          let b := Scroll.bar v
          0 ≤ v.offset ∧ v.offset ≤ v.axis.maxOffset ∧
          0 ≤ b.position v.offset ∧ b.position v.offset + b.thumb ≤ b.length ∧
          ∀ point, 0 ≤ Scroll.barDrag t.box t.origin point ∧
            Scroll.barDrag t.box t.origin point ≤ v.axis.maxOffset) ∧
        ∀ point accept target, hitTest root point accept = some target ↔
          target.Eligible accept point ∧
          ∃ before after, HitTarget.paintOrder root = before ++ target :: after ∧
            ∀ later ∈ after, ¬later.Eligible accept point

end LeanGtk.Spec

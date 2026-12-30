import LeanGtk.Backend.Mac.Menu
import LeanGtk.Spec.Stability.WindowBounds

/-! # The lists that a program returns and the messages that wait (Plan.md §4.1 S-7, review/PLAN.md §7b)

One input can make a message for each node of a view and for each subscription. What finds no room in the queue
waits beside it, and the next turns bring it back. So the limit is `nodes`, the number of nodes of a window. The
subscriptions have the same limit. The hosts ask for both before they keep a turn: `turn_admission`,
`native_turn_admission`, `embed_step_admission` and `headless_admission` in `WindowBounds`. The number of
windows is checked with the declaration, and all lists with an entry for each window follow from it.

These statements count. The size of a message and of what a function has captured cannot be measured. A program builds
its lists in its own functions before any check, and nothing here limits what it allocates there. -/

namespace LeanGtk.Spec

/-- SECONDARY SPEC
S-7. The focus order of a tree on the screen has one entry for each node of it, and at most as many stops, also when
two nodes have the same identity. This is about the scope of one tree, not about the one that a window keeps. -/
def focus_scope_size : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (accept : Retained μ → Bool),
    (Focus.Scope.ofTree root accept).entries.length = (Focus.nodes root).length ∧
      (Focus.Scope.ofTree root accept).order.length ≤ (Focus.nodes root).length

/-- SECONDARY SPEC
S-7. What the limit for subscriptions counts. A subscription counts as at least one, so a list is no longer than its
total. The commands of a window count with every shortcut, every reported conflict and every message, so none of
their lists is longer than the total either. -/
def subscription_total : Prop :=
  ∀ (μ : Type) (subs : List (Sub μ)), subs.length ≤ Sub.total subs ∧
    ∀ set, .commands set ∈ subs →
      set.shortcuts.bindings.length + set.shortcuts.conflicts.length + set.activated.keys.length +
        set.activated.rows.length < Sub.total subs

/-- SECONDARY SPEC
S-7. The periodic subscriptions that find no room among the timers are reported by their places in the list. There are
no more of them than subscriptions, and at most `eventQueue` timers. -/
def blocked_slots_bounded : Prop :=
  ∀ (μ : Type) (lim : Limits) (timers : Scheduler.Timers lim μ) now (subs : List (Sub μ)),
    let next := Host.reconcile timers now subs
    next.2.length ≤ subs.length ∧ next.1.entries.length ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7. In every run of an X11 connection, until the last output, at most `nodes` messages of all windows
together wait outside the
queues of their windows. If `nodes` is zero there can still be one, that of a finished drop of files. And
no list of subscriptions, of the application or of a window, has a total over `nodes`. A program that goes
over this ends with the error of `turn_admission`. -/
def window_lists_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : X11.Multi.State σ μ ε ρ lim) reports,
    X11.Multi.Kept.Opened s → X11.Multi.Turns s reports t → t.running = true →
    ∀ m, t.runtime = some m →
      (m.todo.map fun x => x.2.unread.length).sum ≤ max 1 lim.nodes ∧
      Sub.total m.state.subscriptions ≤ lim.nodes ∧
      ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w → Sub.total w.subscriptions ≤ lim.nodes

/-- PRIMARY SPEC
S-7. In every state that the loop of Wayland, Win32 or AppKit reaches from its start until the last output, at
most `nodes` messages wait outside the queue, and the total of the subscriptions is at most `nodes`. -/
def native_lists_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p true rt waiting left →
    left.length ≤ lim.nodes ∧ Sub.total rt.subscriptions ≤ lim.nodes

/-- PRIMARY SPEC
S-7. The same in every run of an embedded session, whatever its host calls, until the exit code. As in
`embed_backlog_bounded` the run began with `startChecked`, or at least one step was accepted. -/
def embed_lists_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) model commands
    (s : Embed.Session σ μ ε ρ lim) log,
    Embed.Calls p cfg model commands s log → s.ended = false →
    ((∃ turn, Embed.startChecked p cfg model commands = .ok turn) ∨ ∃ input batch, (some input,.ok batch) ∈ log) →
    s.leftover.length ≤ lim.nodes ∧ Sub.total s.state.subscriptions ≤ lim.nodes

/-- PRIMARY SPEC
S-7. The same in every script without a display, for one window and for several, until the exit code. With one window no
message is left when a round returns. -/
def headless_lists_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ),
    (∀ cfg mode (m : Headless.Machine σ μ ε lim), Headless.Calls p cfg mode (.ok m) → m.ended = false →
      Sub.total m.state.subscriptions ≤ lim.nodes) ∧
    ∀ r : Headless.Multi.Round σ μ ε ρ lim, Headless.Multi.Calls p (.ok r) → r.ended = false →
      (r.machine.todo.map fun x => x.2.unread.length).sum ≤ max 1 lim.nodes ∧
      Sub.total r.machine.state.subscriptions ≤ lim.nodes ∧
      ∀ (o : WindowRoster.Owner) w, r.machine.state.windows[o]? = some w → Sub.total w.subscriptions ≤ lim.nodes

/-- PRIMARY SPEC
S-7. The windows, in every run of a program with several windows, ordinary or with a restricted profile, and so
in every connection to X11 that has no scope for the clipboard. This needs no check of its own, because a declaration
of more than `children` windows is refused. The roster and the lists of new windows and of pointer shapes have
at most `children` entries. The state of a closed window stays until the next view, so there can be twice as
many states. At most one turn for each of them waits, and one for the application. At most one
closed window waits to be opened again. In each window at most `eventQueue` messages are in the queue. -/
def window_roster_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) entries,
    ((∃ cfg serialize, Windows.History.Run profile p cfg mode serialize m entries) ∨
      ∃ negotiated, X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries) →
    m.state.declared.windows.length ≤ lim.children ∧ m.state.roster.order.length ≤ lim.children ∧
    m.state.windows.size ≤ 2*lim.children ∧ m.todo.length ≤ 2*lim.children + 1 ∧
    m.added.length ≤ lim.children ∧ m.reopen.length ≤ 1 ∧ m.pointed.length ≤ lim.children ∧
    ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w → w.host.queue.items.size ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7. The menu bar of macOS. The host keeps the current menu and at most four earlier ones. Each has at most `children`
headings, at most `nodes` rows, and texts and numbers of at most `displayReply` bytes together. There is one place
for a message in each row of the current menu and none for the earlier ones. A table over a limit is an error
of the turn that shows it, and the host keeps the menu of before. -/
def menu_rows_bounded : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : Mac.Menu.Snapshot μ lim),
    s.menus.length ≤ 5 ∧
    (∀ groups ∈ s.menus, groups.size ≤ lim.children ∧
      (groups.toList.map fun g => g.items.size).sum ≤ lim.nodes ∧
      (groups.toList.map Mac.Menu.Group.bytes).sum ≤ lim.displayReply) ∧
    s.messages = (s.groups.toList.map fun g => g.items.size).sum

end LeanGtk.Spec

import LeanGtk.App.MenuCommands

/-! # The token of a command chosen in the window (Plan.md §4.11 C-1, §4.6 H-7, docs/requests-plan.md §5.8)

`MenuCommands.Command.activated` gets the token of the key press or the button release that chose the
command: by its shortcut, or by its row in a menu inside the window. The statements are about
`Route.native` and `Route.batch`, through which every backend sends its input.

* `menu_keys_shortcut`, `menu_keys_row_key`, `menu_keys_row_button`: which message is sent, and that its
  token is the one recorded for this very event.
* `menu_keys_plain`: when nothing is different from before.
* `menu_keys_table`: which command a row stands for, that a disabled one does nothing, and how a table
  comes into force.

For a choice in the menu bar of macOS see `Security/MenuActivation`. An action of an accessibility
client does not pass through these functions: it sends the ordinary message of the row, without a
token (`A11y.perform`). -/

namespace LeanGtk.Spec
open MenuCommands

/-- What a command sends when the user chooses it and the choice has this token. -/
def sentBy {σ μ : Type} (cmd : Command σ μ) (token : UserActivation) : μ :=
  match cmd.activated with
  | some f => f token
  | none => cmd.message

/-- The token is the one that the ledger issued for this event at the time `now` of the loop: the next
number, recorded with this time, and accepted. The event changed the ledger in no other way, so the
deadline is that of any other token. -/
def TokenOf {μ α : Type} {lim : Limits} (s : Route.State μ lim α) (now : Instant) (e : Event)
    (out : Route.Output μ lim α) (token : UserActivation) : Prop :=
  let ledger := s.activation.tick lim now
  ledger.observe e = (out.state.activation,some token) ∧ token.serial = ledger.issued ∧
    out.state.activation.Recorded token ledger.now ∧ out.state.activation.accepts lim token = true

/-- PRIMARY SPEC
C-1, H-7. A shortcut of a command, pressed where no text field takes the key. The winner is the one that
`Shortcut.resolve` always chose, and it is enabled. It sends exactly one message, before the observers of
the key are told: `activated` with the token of this key press, or the ordinary message if the command
has no `activated`. -/
def menu_keys_shortcut : Prop :=
  ∀ (σ μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (k : KeyEvent) (model : σ) (cmds : List (Command σ μ)) (b : Shortcut.Binding μ),
    let table := MenuCommands.build model cmds
    let e : Event := ⟨.key k,false⟩
    let out := Route.native cfg s now (.key k)
    cfg.commands = table.commands →
    s.transfer = none → s.multiline = .empty → s.editor = none →
    k.down = true → k.repeat = false → k.composition = .plain →
    Shortcut.resolve table.shortcuts (Route.scopes (Route.focused s)) k = some b →
    ∃ cmd ∈ cmds, (cmd.row model).binding = some b ∧ cmd.enabled model = true ∧
      ∃ token, TokenOf s now e out token ∧
        out.messages = sentBy cmd token :: Route.subscribed cfg.subscriptions e (some token)

/-- PRIMARY SPEC
C-1, H-7. Enter or Space on the focused row of an enabled command, in a menu made from the table in
force, if no shortcut takes the key. The row sends exactly one message, before the observers of the key
are told: `activated` with the token of this key press, or the ordinary message if the command has no
`activated`. -/
def menu_keys_row_key : Prop :=
  ∀ (σ μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (k : KeyEvent) (model : σ) (cmds : List (Command σ μ)) (shown : Row μ → Bool)
    (item : Menu.Item μ) (t : HitTarget μ lim),
    let table := MenuCommands.build model cmds
    let e : Event := ⟨.key k,false⟩
    let out := Route.native cfg s now (.key k)
    cfg.commands = table.commands → cfg.keyReply = EventDispatch.widgetReply →
    s.transfer = none → s.multiline = .empty → s.editor = none →
    k.down = true → k.repeat = false → k.composition = .plain →
    (k.modifiers.shift = false ∧ k.modifiers.control = false ∧ k.modifiers.alt = false ∧
      k.modifiers.meta = false) → (k.logical = .enter ∨ k.logical = .space) →
    item ∈ table.items shown → item.enabled = true →
    t.node.source.props = item.node.props → t.node.source.handlers = item.node.handlers →
    Route.focused s = some t → cfg.secure t.id = false →
    Shortcut.resolve table.shortcuts (Route.scopes (some t)) k = none →
    ∃ cmd ∈ cmds, item = {(cmd.row model).item with origin := item.origin} ∧
      ∃ token, TokenOf s now e out token ∧
        out.messages = sentBy cmd token :: Route.subscribed cfg.subscriptions e (some token)

/-- PRIMARY SPEC
C-1, H-7. A click on the row of an enabled command, in a menu made from the table in force. When the
button is released, the grab machine says whether press and release were a click on the row. If so, and
no drag has claimed the press, the row sends `activated` with the token of this release, or the ordinary
message if the command has no `activated`.

`r.press = none` says that the row is not protected. A protected row sends the command that it had when it was pressed, also with
the token of the release (`secure_click_message`). -/
def menu_keys_row_button : Prop :=
  ∀ (σ μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (p q : PointerEvent) (r : Grab.Recipient μ lim) (b : UInt8) (model : σ)
    (cmds : List (Command σ μ)) (shown : Row μ → Bool) (item : Menu.Item μ),
    let table := MenuCommands.build model cmds
    let e : Event := ⟨.pointer q,false⟩
    let out := Route.native cfg s now (.pointer p)
    cfg.commands = table.commands → cfg.handler = EventDispatch.controls →
    s.root = some root → s.transfer = none → s.contest = none → s.dragClaim = none →
    p.action = .up b → b ∈ s.stream.held → RawEvent.clamp lim (.pointer p) = .pointer q →
    item ∈ table.items shown → item.enabled = true → EventDispatch.soundPath r.target = true →
    r.target.node.source.props = item.node.props → r.target.node.source.handlers = item.node.handlers → r.press = none →
    (Grab.step {root,session := s.session,accept := cfg.accept} s.grab (s.activation.tick lim now).now
      e).deliveries = [⟨r,.up b q true⟩] →
    ∃ cmd ∈ cmds, item = {(cmd.row model).item with origin := item.origin} ∧
      ∃ token, TokenOf s now e out token ∧ sentBy cmd token ∈ out.messages

/-- PRIMARY SPEC
C-1, V-10. `Command.activated` makes no difference to a batch of input, for its messages, its errors and
the state after it, in two cases. The first is a batch in which no event is an action of the user, such
as repeats of a held key, motion, or the releases that the validator makes up. The second is a table in
which no command has `activated`. `cfg.plain` is `cfg` with `activated` taken out of all commands. -/
def menu_keys_plain : Prop :=
  (∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (raw : List RawEvent),
    (∀ e ∈ (Route.batch cfg s now raw).events, Activation.genuine e = false) →
    Route.batch cfg s now raw = Route.batch cfg.plain s now raw) ∧
  ∀ (σ μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α) (now : Instant)
    (raw : List RawEvent) (model : σ) (cmds : List (Command σ μ)),
    cfg.commands = (MenuCommands.build model cmds).commands → (∀ cmd ∈ cmds, cmd.activated = none) →
    Route.batch cfg s now raw = Route.batch cfg.plain s now raw

/-- PRIMARY SPEC
H-7, C-1. Every menu row made from a table stands for one of its commands, and the router finds the
`activated` of that command and of no other. The row of a disabled command has no handler, with or
without a token, and its shortcut never wins. A table is in force through the subscription, which has
precedence, or through `Table.install`. -/
def menu_keys_table : Prop :=
  ∀ (σ μ α : Type) (lim : Limits) (model : σ) (cmds : List (Command σ μ)),
    let table := MenuCommands.build model cmds
    (∀ shown, ∀ item ∈ table.items shown, ∃ cmd ∈ cmds, shown (cmd.row model) = true ∧
      item = {(cmd.row model).item with origin := item.origin} ∧
      item.node.props.command.bind table.commands.activated.find = cmd.activated ∧
      (cmd.enabled model = false → ∀ (token : Option UserActivation) (n : LaidOut μ lim),
        n.source.handlers = item.node.handlers →
        (Route.tellRow token table.commands.activated n).source.handlers.onTap = none)) ∧
    (∀ scopes k b, Shortcut.resolve table.shortcuts scopes k = some b → b.enabled = true) ∧
    ∀ (cfg : Route.Config μ lim α) (subs : List (Sub μ)),
      ({cfg with subscriptions := table.subscription :: subs} : Route.Config μ lim α).commands =
        table.commands ∧
      ((∀ set, Sub.commands set ∉ cfg.subscriptions) → (table.install cfg).commands = table.commands)

end LeanGtk.Spec

import LeanGtk.App.EmbedHistory
import LeanGtk.App.Deliveries
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.App.Arrivals
import LeanGtk.App.ScopedPresented
import LeanGtk.Backend.X11.Scoped
import LeanGtk.Spec.Security.SecureActions

/-! # Input against the last published view (Plan.md §4.6 H-1, §4.7 V-5, V-10, review/PLAN.md §6)

`Presented.Screen` is what a window lifetime shows after a list of real entries. It is replayed from
the published views, the withdrawn ones and the ends, and never read from the router. So these statements compare
two independent things. A lifetime can have no view: before the first one, if the first one failed, after its view was
withdrawn (`presentation_withdrawn`), and after its end.

`Presented.Watch` is what the monitor of protected actions must have been told after the same entries:
one sample for each accepted event of the pointer, each published view and the end, and a reset where
samples were skipped or the scale changed. It never reads the gate that the router stores. Its times are
those of the input clock of the window, that is of the last `.clock` input. They are not real time: a
host that delivers pointer input without a fresh clock reading makes them late. `docs/embedding.md`
requires the reading. Nothing here says that a person could see the button. -/

namespace LeanGtk.Spec
open Presented

/-- PRIMARY SPEC
H-1, V-5, V-10. In every initialized run of a set of windows, started without a profile or with one whose clipboard is
allowed by class alone, each stored window routes input against the last view that was published in its lifetime: the
same tree with its layout, and the lifetimes registered with it. If there was none, or if it was withdrawn or the window has ended, then
the router has no tree. A failed view, a refused declaration, a rejected call, a retry and every change of the host
between two inputs are entries of such a run. The default restricted launch, with a grant for each transfer, is in
`scoped_last_publication`. -/
def route_last_publication : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o w, m.state.windows[o]? = some w →
      ∃ screen, Windows.History.Last profile mode p cfg serialize o entries screen ∧
        w.host.route.root = screen.last?.map (·.root) ∧ w.host.route.session = screen.session

/-- PRIMARY SPEC
H-1, V-5, V-10. The same for one window: in every run of its runtime, and so for an embedded session,
the headless hosts and both X11 hosts after any calls. In the X11 host of several windows the machine
is the installed one, also after shutdown. In the host of one window the settings of the run have the options that the
driver gave (`config.host`), with the protected targets among them. For the start of that host with a grant for each transfer see
`scoped_presented_x11`. -/
def route_last_publication_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    let single (mode : Runtime.Mode μ) (cfg : Runtime.Config μ lim) (model : σ)
        (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim) : Prop :=
      ∃ out entries screen, Runtime.History.Run p cfg mode model initial s out entries ∧
        Runtime.History.Last mode p entries screen ∧ screen.Holds s.host.route
    let several profile serialize cfg (m : Windows.Machine σ μ ε ρ lim) : Prop :=
      ∃ entries, Windows.History.Run profile p cfg mode serialize m entries ∧
        ∀ o w, m.state.windows[o]? = some w → ∃ screen,
          Windows.History.Last profile mode p cfg serialize o entries screen ∧
            screen.Holds w.host.route
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries →
      ∃ screen, Runtime.History.Last mode p entries screen ∧ screen.Holds s.host.route) ∧
    (∀ model initial s log, Embed.Calls p cfg model initial s log →
      single .ordinary cfg model initial s.state) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → single mode cfg p.init.1 p.init.2 m.state) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r → several none false cfg r.machine) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt →
      ∃ cfg, cfg.host = config.host ∧ single mode cfg p.init.1 p.init.2 rt) ∧
    (∀ profile negotiated m entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries →
      ∃ cfg, negotiated = some cfg ∧ several profile true cfg m)

/-- PRIMARY SPEC
V-5, V-10. The replayed screen is a function of the entries. A view on it was published by exactly
one place in the run, and no later entry published another one, withdrew it or ended the window. The view was
built from the declaration, model and geometry that the publisher got there. Its scale is that of the
state it was drawn from, and in full screen its constraints are the room below the bar. A scale that
is staged later, or a resize whose view failed, does not change them. -/
def last_publication_witness : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool) o
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) (screen : Screen μ lim),
    Windows.History.Last profile mode p cfg serialize o entries screen →
    (∀ other, Windows.History.Last profile mode p cfg serialize o entries other → other = screen) ∧
    ∀ v, screen.last? = some v → ∃ pre e post before machine,
      entries = pre ++ e :: post ∧
      Windows.History.Last profile mode p cfg serialize o pre before ∧
      v.session = (Lifecycle.step before.session (some v.root.source)).1 ∧
      (∀ d ∈ post, Windows.History.Did profile mode p cfg serialize o d .kept) ∧
      (e.source? p cfg serialize).bind (Windows.History.offered? profile mode p) = some machine ∧
      ∃ x, Windows.History.slot? p machine o = some x ∧
        let s := Windows.History.offeredWindow (Windows.History.remodelled p machine) x.2
        Runtime.DrawsWindow mode s x.1.window
          (Windows.History.heard p machine x.1.window.key) v.toPicture ∧
        v.scale = s.cfg.context.scale ∧
        v.constraints = if x.1.window.options.fullScreen then
          .tight ⟨s.chrome.body.width,s.chrome.body.height⟩ else s.cfg.context.constraints

/-- PRIMARY SPEC
H-1, V-5. What cannot change the presentation. An input keeps the tree and the registered lifetimes,
whether it scrolls, types, advances an animation, stages a scale, writes local state or is refused.
Only an event of the display can change the monitor of protected actions there. A publisher without a
new view keeps all three, with two exceptions: it ends the window, or it withdraws the view. Then no tree is left and
every lifetime has ended. `presentation_withdrawn` says when a view is withdrawn. That covers a view that failed, a waiting retry and an idle turn. The same holds for each address of a set of windows. -/
def presentation_steps : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ),
    (∀ (s : Runtime.State σ μ lim) (i : HostInput μ ρ) (cs : List (Cmd μ ε)),
      let w := Runtime.update mode p s (Runtime.receiveInput p s i) cs i
      Route.Shows w.state.host.route s.host.route ∧
        ((∀ raw, i ≠ .native raw) → w.state.host.route.gate = s.host.route.gate)) ∧
    (∀ (incoming : Host.Output μ lim) (w : Runtime.Work σ μ ε lim),
      let post := Runtime.publish mode p incoming w
      post.published = false →
        Runtime.Unpublished (incoming.retry.isEmpty && w.state.ending || post.withdrawn) w.state post.state) ∧
    (∀ (s : Runtime.State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)),
      let post := Runtime.publishWindow mode s w subs
      post.published = false → Runtime.Unpublished (s.ending || post.withdrawn) s post.state) ∧
    (∀ profile (m : Windows.Machine σ μ ε ρ lim) o,
      let n := (Windows.History.staged profile mode p m).1
      Windows.History.Steady n.state.windows[o]? m.state.windows[o]? ∧
        ((∀ raw w, m.turn? ≠ some (o,.native raw,w)) →
          (n.state.windows[o]?).map (·.host.route.gate) =
            (m.state.windows[o]?).map (·.host.route.gate)))

/-- PRIMARY SPEC
X-6, V-5, H-1. When a view is withdrawn, exactly: nothing waits and the window is not to end, a view had to be drawn and
was not, and the view on the screen has outlived a secret field. That means that a new declaration is due, that the tree
of the new view could be made, and that a secret field of the old tree has no secret field with its identity there. If
already the tree cannot be made, for example because a component fails, nobody knows which fields are left, and the old
view stays. Afterwards the window has no tree, no text of a field with its history, nothing held and no focus, and only the
picture stays on the screen. The window is open and waits for its next view. Without a view nothing is withdrawn, so a
view that fails again does it once. The statement is about the step of one window and about a window of a set. -/
def presentation_withdrawn : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (incoming : Host.Output μ lim)
      (w : Runtime.Work σ μ ε lim),
    let post := Runtime.publish mode p incoming w
    (post.withdrawn = true ↔ incoming.retry = [] ∧ w.state.host.queue.items = #[] ∧ w.state.closed = false ∧
      w.state.closing = false ∧ (w.state.dirty || w.state.cfg.target.force) = true ∧ post.published = false ∧
      w.state.outlived mode p = true) ∧
    (post.withdrawn = true → w.state.Withdrawn post.state)) ∧
  (∀ {μ : Type} {lim : Limits} (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (w : WindowSpec μ)
      (subs : List (Sub μ)),
    let post := Runtime.publishWindow mode s w subs
    (post.withdrawn = true ↔ s.host.queue.items = #[] ∧ s.closed = false ∧ s.closing = false ∧
      (s.dirty || s.cfg.target.force) = true ∧ post.published = false ∧
      s.outlived mode (Runtime.windowProgram w subs) = true) ∧
    (post.withdrawn = true → s.Withdrawn post.state)) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim),
    s.outlived mode p = true ↔ s.renewal ≠ .done ∧ ∃ old new, s.tree = some old ∧
      mode.prepare lim s.tree (p.scene s.model).content = .ok new ∧ ∃ i ∈ old.secrets, i ∉ new.secrets) ∧
  ∀ {μ : Type} (r : Retained μ) (i : NodeId),
    i ∈ r.secrets ↔ ((r.handlers.secretInput.isSome || r.props.accessibilityRole == some .secureField) = true ∧ r.id = i) ∨
      ∃ c ∈ r.children, i ∈ c.secrets

/-- PRIMARY SPEC
H-1, H-8. The faster ways to deliver input keep the same claim. From any state whose router presents a
known screen, a batch of native events that may be reduced, and a frame made from the newest of the
waiting samples, publish one view, withdraw it, end the window or keep the presentation, exactly as replayed. -/
def presentation_incremental : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (delivery : Coalesce.Mode) (s : Runtime.State σ μ lim) (cs : List (Cmd μ ε))
    (screen : Screen μ lim), screen.Holds s.host.route →
    (∀ raw,
      let incoming := Runtime.Input.dispatch delivery s raw
      let r := Runtime.Input.step delivery mode p s raw cs
      ∃ c, Runtime.Delivered mode p incoming.retry.isEmpty
          (Runtime.update mode p s incoming cs).state r.2.published r.2.withdrawn c ∧
        (c.next screen).Holds r.1.host.route) ∧
    (∀ queue r, Runtime.Latency.step delivery mode p s queue cs = some r →
      ∃ t c, (t = s ∨ t = Runtime.Latency.interrupt s) ∧
        Runtime.Delivered mode p (Runtime.receiveInput p t r.held.event).retry.isEmpty
          (Runtime.update mode p t (Runtime.receiveInput p t r.held.event) cs r.held.event).state
          r.output.published r.output.withdrawn c ∧ (c.next screen).Holds r.state.host.route)

/-- What a fresh hit means for one published view: `hit_geometry` and `hit_topmost` for its tree, and an
owner whose lifetime is registered with it. -/
def FreshHit {μ : Type} {lim : Limits} (v : Presented.View μ lim) (accept : Retained μ → Bool)
    (p : Point) (r : Grab.Recipient μ lim) : Prop :=
  let n := r.target
  HitTarget.Route v.root n.node n.ancestors ∧ accept n.node.source ∧
  n.node.frame.contains p ∧ n.node.visibleFrame.contains p ∧ ¬n.node.visibleFrame.IsEmpty ∧
  (∀ a ∈ n.node :: n.ancestors,
    a.style.hidden = false ∧ a.style.disabled = false ∧
    a.source.props.hidden = false ∧ a.source.props.disabled = false ∧
    a.source.props.opacity ≠ 0 ∧ (a.box.clip = true → a.frame.contains p) ∧
    ∀ c, a.clip = some c → c.contains p) ∧
  (n.Eligible accept p ∧ ∃ before after, HitTarget.paintOrder v.root = before ++ n :: after ∧
    ∀ later ∈ after, ¬later.Eligible accept p) ∧
  Lifecycle.owner? v.session n.id = some r.owner

/-- PRIMARY SPEC
H-1. In every initialized run, started without a profile or with one whose clipboard is allowed by class alone, a
fresh hit in a stored window finds the front view of the last published tree of this lifetime, with the geometry of
that view. So nobody can be hit who is only in a view that failed, or in a declaration that is not yet on the screen.
Without a published view, and after the end, there is no hit. The statement holds for the routing state that the next
input gets, with a staged drop as well, and for any policy which views take input. A drag that already holds the
pointer is not a fresh hit. The default restricted launch, with a grant for each transfer, is in
`scoped_last_publication`. -/
def fresh_hit_presented : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o w, m.state.windows[o]? = some w →
      ∃ screen, Windows.History.Last profile mode p cfg serialize o entries screen ∧
        ∀ (routing : Route.Config μ lim SecureAction.State) at',
          (∀ r, freshHit routing w.dispatchHost.route at' = some r →
            ∃ v, screen = .shown v ∧ FreshHit v routing.accept at' r) ∧
          (screen.last? = none → freshHit routing w.dispatchHost.route at' = none)

/-- PRIMARY SPEC
H-1. The same for one window, and so for embedding and the headless host by
`route_last_publication_hosts`. -/
def fresh_hit_presented_single : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) model initial (s : Runtime.State σ μ lim) out entries,
    Runtime.History.Run p cfg mode model initial s out entries →
      ∃ screen, Runtime.History.Last mode p entries screen ∧
        ∀ (routing : Route.Config μ lim SecureAction.State) at',
          (∀ r, freshHit routing s.dispatchHost.route at' = some r →
            ∃ v, screen = .shown v ∧ FreshHit v routing.accept at' r) ∧
          (screen.last? = none → freshHit routing s.dispatchHost.route at' = none)

/-- PRIMARY SPEC
H-1, H-8. Where a press begins while nothing holds the pointer, the target of the fresh hit gets it, in
its registered lifetime, unless the policy of protected actions refuses this target at this place. The
place is that of the press itself, whatever was known about the pointer before. -/
def fresh_press_presented : Prop :=
  ∀ {μ : Type} {lim : Limits} (screen : Screen μ lim)
    (s : Route.State μ lim SecureAction.State) (routing : Route.Config μ lim SecureAction.State)
    (now : Instant) (p q : PointerEvent) (b : UInt8) r,
    screen.Holds s → s.grab = none → s.transfer = none → p.action = .down b → b ∉ s.stream.held →
    RawEvent.clamp lim (.pointer p) = .pointer q → freshHit routing s q.position = some r →
    ∃ v, screen = .shown v ∧ FreshHit v routing.accept q.position r ∧
      (Grab.token (Route.native routing s now (.pointer p)).state.grab = some ⟨r.owner,b⟩ ∨
       Grab.token (Route.native routing s now (.pointer p)).state.grab = none)

/-- SECONDARY SPEC
V-5. The replay does show views. Every program has an initialized run of one budget. If this budget
reports a published view, then a view is on the replayed screen, the router has its tree, and every
target of that tree that is the last eligible one at a place is what a hit there finds.
`first_view_exists` and `area_view_exists` say when the first budget does report one. -/
def first_view_presented : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    let r := Runtime.startWith mode p cfg
    ∃ entries, Runtime.History.Run p cfg mode p.init.1 p.init.2 r.1 r.2 entries ∧
      (r.2.published = true → ∃ v, Runtime.History.Last mode p entries (.shown v) ∧
        r.1.host.route.root = some v.root ∧
        ∀ accept at' (n : HitTarget μ lim), n.Eligible accept at' →
          (∃ before after, HitTarget.paintOrder v.root = before ++ n :: after ∧
            ∀ later ∈ after, ¬later.Eligible accept at') → hitTest v.root at' accept = some n)

/-- PRIMARY SPEC
V-5, V-7. The first budget of a program publishes a view if its first scene can be laid out and painted.
Besides that, the device surface has to fit its limit, the program must not start with commands, the
nodes of the scene need distinct identities that its retained tree registers, and they must be able to
read their color scheme, contrast and motion setting. The router then has the tree of exactly this scene.
This is a statement about one window. -/
def first_view_exists : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (f : Snapshot.Frame σ μ ε lim),
    p.init.2 = [] → cfg.target.w ≤ lim.side → cfg.target.h ≤ lim.side →
    Snapshot.buildWith mode.prepare (Runtime.firstContext cfg) p none ⟨p.init.1,[]⟩ = .ok f →
    ((Transactions.presented f.layout.root).map LaidOut.id).Nodup →
    (∀ t ∈ Transactions.presented f.layout.root, t.id ∈ (Lifecycle.roster (some f.tree)).ids ∧
      t.env.Readable) →
    let r := Runtime.startWith mode p cfg
    r.2.published = true ∧ ∃ entries v,
      Runtime.History.Run p cfg mode p.init.1 p.init.2 r.1 r.2 entries ∧
      Runtime.History.Last mode p entries (.shown v) ∧ ∃ c, v.root = {f.layout.root with composition := some c}

/-- PRIMARY SPEC
V-5, H-1. Runs that publish a view exist, without any assumption about layout or paint. Take any program
that starts without commands and whose first scene is a plain area: a spacer of any size, color, opacity,
clip, offset, key and state, with any handlers. Its model, its messages, its update function, its
subscriptions and all later scenes are free, and so are the fonts, the constraints, the scale, the clip
and the policies of the host. The limits must allow a tree of four levels and five nodes, and the
settings of the host must be readable. Then the first budget publishes a view, the tree on the screen
declares exactly this area, and a hit at each place where the area is eligible finds it. -/
def area_view_exists : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    p.init.2 = [] → (p.scene p.init.1).content.one.Area →
    cfg.target.w ≤ lim.side → cfg.target.h ≤ lim.side →
    4 ≤ lim.treeDepth → 5 ≤ lim.nodes → 1 ≤ lim.children → cfg.context.env.Readable →
    let r := Runtime.startWith mode p cfg
    r.2.published = true ∧ ∃ entries v,
      Runtime.History.Run p cfg mode p.init.1 p.init.2 r.1 r.2 entries ∧
      Runtime.History.Last mode p entries (.shown v) ∧ r.1.host.route.root = some v.root ∧
      v.root.source.shape = (p.scene p.init.1).content.one ∧
      ∀ accept at', (⟨v.root,[]⟩ : HitTarget μ lim).Eligible accept at' →
        hitTest v.root at' accept = some ⟨v.root,[]⟩

/-- PRIMARY SPEC
H-1, H-8, H-9. In every initialized run of a set of windows, started without a profile or with one whose clipboard is
allowed by class alone, the gate of each stored window is exactly the monitor's replay of the expected samples and
resets of this lifetime. So it is a plain run over the samples after the last reset. The recorded pointer is the
replayed one, the expected list is a function of the entries, its screen is the last published view, and every sample
shows a view that was the last published one at that place in the run. Failed views, refused calls, retries, denied
edits, a new scale and samples that a host skipped are entries of such a run. The default restricted launch, with a
grant for each transfer, is in `scoped_gate_from_presentations`. -/
def gate_from_presentations : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o w, m.state.windows[o]? = some w → ∃ watch,
      Windows.History.Watched profile mode p cfg serialize o entries watch ∧
      (∀ other, Windows.History.Watched profile mode p cfg serialize o entries other → other = watch) ∧
      w.host.route.gate = SecureAction.replay watch.seen ∧
      w.host.route.gate = SecureAction.run (SecureAction.sinceReset watch.seen) ∧
      w.host.route.pointer = watch.pointer ∧
      Windows.History.Last profile mode p cfg serialize o entries watch.screen ∧
      ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
        Windows.History.Last profile mode p cfg serialize o before (.shown v) ∧
        x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-1, H-8, H-9. The same for one window: in every run of its runtime, and so for an embedded session, the
headless hosts and both X11 hosts after any calls. For the start on X11 with a grant for each transfer see
`scoped_presented_x11`. -/
def gate_from_presentations_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    let single (mode : Runtime.Mode μ) (cfg : Runtime.Config μ lim) (model : σ)
        (initial : List (Cmd μ ε)) (s : Runtime.State σ μ lim) : Prop :=
      ∃ out entries watch, Runtime.History.Run p cfg mode model initial s out entries ∧
        Runtime.History.Watched mode p cfg.host.routing.accept entries watch ∧
        watch.Holds cfg.host s
    let several profile serialize cfg (m : Windows.Machine σ μ ε ρ lim) : Prop :=
      ∃ entries, Windows.History.Run profile p cfg mode serialize m entries ∧
        ∀ o w, m.state.windows[o]? = some w → ∃ watch,
          Windows.History.Watched profile mode p cfg serialize o entries watch ∧
            watch.Holds cfg.host w
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries →
      ∃ watch, Runtime.History.Watched mode p cfg.host.routing.accept entries watch ∧
        (∀ other, Runtime.History.Watched mode p cfg.host.routing.accept entries other →
          other = watch) ∧
        s.host.route.gate = SecureAction.replay watch.seen ∧
        s.host.route.pointer = watch.pointer ∧ Runtime.History.Last mode p entries watch.screen ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
          Runtime.History.Last mode p before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept) ∧
    (∀ model initial s log, Embed.Calls p cfg model initial s log →
      single .ordinary cfg model initial s.state) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → single mode cfg p.init.1 p.init.2 m.state) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r → several none false cfg r.machine) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt →
      ∃ cfg, cfg.host = config.host ∧ single mode cfg p.init.1 p.init.2 rt) ∧
    (∀ profile negotiated m entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries →
      ∃ cfg, negotiated = some cfg ∧ several profile true cfg m)

/-- PRIMARY SPEC
H-8, H-9. The faster ways to deliver input tell the monitor everything or start it again. From any state
that the expected samples describe:

* A batch that may be reduced has the gate of all its samples, or the empty gate after them. The second
  is possible only if no target of the presented tree is protected.
* A frame from the newest of the waiting samples is the ordinary turn, or it starts with a reset, and
  then no target of the tree was protected.
* `allowed`, which the hosts ask before they skip a sample, says no if the tree has a protected target,
  and `interrupt`, which they call after a skip, is exactly one reset. -/
def gate_fast_paths : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (delivery : Coalesce.Mode) (host : Host.Config μ lim) (s : Runtime.State σ μ lim)
    (watch : Watch μ lim), watch.Holds host s →
    let next := Watch.next host.routing.accept
    let unprotected := ∀ root, s.host.route.root = some root → ∀ t ∈ HitTarget.frontToBack root,
      (Host.routing s.cfg.host s.subscriptions).secure t.id = false
    (∀ raw, let out := (Runtime.Input.dispatch delivery s raw).state
      let all := batchNotices s raw
      out.route.gate = SecureAction.replay (next all watch).seen ∨
        (unprotected ∧ out.route.gate = SecureAction.replay (next (all ++ [.restart]) watch).seen)) ∧
    (∀ queue cs r, Runtime.Latency.step delivery mode p s queue cs = some r → ∃ ns,
      (next ns watch).Holds host r.state ∧
      (Runtime.History.Noted mode p ⟨s,r.held.event,cs,r.state,r.output⟩ ns ∨
        (unprotected ∧ ∃ rest, ns = .restart :: rest ∧ Runtime.History.Noted mode p
          ⟨Runtime.Latency.interrupt s,r.held.event,cs,r.state,r.output⟩ rest))) ∧
    (Runtime.Latency.allowed delivery s = true → unprotected) ∧
    (next [.restart] watch).Holds host (Runtime.Latency.interrupt s)

/-- The pointer has rested on one appearance of a target. The expected samples, with the press as the
last one, end with an uninterrupted stretch: no reset is in it, it began at least the secure delay
before the press, and at each of its samples this owner was enabled, visible in the tree and the topmost
layer under the pointer. -/
def Rested {μ : Type} {lim : Limits} (accept : Retained μ → Bool) (watch : Watch μ lim)
    (now : Instant) (at' : Point) (o : Lifecycle.Owner) : Prop :=
  ∃ view, watch.screen = .shown view ∧ ∃ before first rest,
    watch.seen ++ [.sample ⟨view.context accept,now,some at'⟩] =
      before ++ (first :: rest).map SecureAction.Observation.sample ∧
    first.time + lim.secureDelay ≤ now ∧
    ∀ x ∈ first :: rest, SecureAt x o ∧ first.time ≤ x.time ∧ x.time ≤ now

/-- PRIMARY SPEC
H-1, H-8, H-9. In every initialized run of a set of windows, started without a profile or with one whose clipboard is
allowed by class alone: if the next budget routes a press while nothing holds the pointer, and afterwards a protected
target holds it, then the pointer has rested on this very appearance of the target for the secure delay. Protected is
what the settings of the launch or the view itself says. The stretch ends with the press, at its own place, and each
of its samples shows a view that was the last published one of this lifetime. The budget is that of the machine, or of
the machine after it admitted an input. The time is the input clock of the window. The
default restricted launch, with a grant for each transfer, is in `scoped_secure_press_reachable`. -/
def secure_press_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ (t : Windows.Machine σ μ ε ρ lim), (t = m ∨ ∃ i errors, Windows.accept m i = .ok (t,errors)) →
    ∀ o w v q b token, t.turn? = some (o,.native (.pointer q),w) → q.action = .down b →
      w.host.route.grab = none →
      (Windows.History.staged profile mode p t).1.state.windows[o]? = some v →
      Grab.token v.host.route.grab = some token →
      (token.owner.id.secureDefault || cfg.host.routing.secure token.owner.id) = true →
      ∃ watch place, Windows.History.Watched profile mode p cfg serialize o entries watch ∧
        RawEvent.clamp lim (.pointer q) = .pointer place ∧
        Rested cfg.host.routing.accept watch w.host.clock.now place.position token.owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
          Windows.History.Last profile mode p cfg serialize o before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-1, H-8, H-9. The same for one window, and so for embedding and the headless host by
`gate_from_presentations_hosts`. -/
def secure_press_reachable_single : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) model initial (s : Runtime.State σ μ lim) out entries,
    Runtime.History.Run p cfg mode model initial s out entries →
    ∀ q b token, q.action = .down b → s.host.route.grab = none →
      Grab.token (Runtime.receiveInput p s (.native (.pointer q))).state.route.grab = some token →
      (token.owner.id.secureDefault || cfg.host.routing.secure token.owner.id) = true →
      ∃ watch place, Runtime.History.Watched mode p cfg.host.routing.accept entries watch ∧
        RawEvent.clamp lim (.pointer q) = .pointer place ∧
        Rested cfg.host.routing.accept watch s.host.clock.now place.position token.owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
          Runtime.History.Last mode p before (.shown v) ∧ x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-4, H-8, H-9. In every initialized run of a set of windows, started without a profile or with one whose clipboard is
allowed by class alone: whatever ends the hold of a protected target, a release with or without a tap or a
cancellation, was preceded in the same window lifetime by a press of the same button on the same lifetime of the
target. Between them only this target was given anything. The press came from an input that one entry of the run
really routed, and at that moment the pointer had rested on this very appearance of the target for the secure delay.
So a message that a protected button sends on release comes from a press that had its rest. The rest was before the
press. How long ago the press was, and that nothing covered the target since then, is in `secure_hold_reachable`. The
default restricted launch, with a grant for each transfer, is in `scoped_secure_release_reachable`. -/
def secure_release_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o all, Windows.History.Trace profile mode p cfg serialize o entries all →
    ∀ left d right b, all = left ++ d :: right →
      (d.signal = .cancel b ∨ ∃ q tap, d.signal = .up b q tap) →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ before r place mid, left = before ++ ⟨r,.down b place⟩ :: mid ∧ r.owner = owner ∧
        (∀ x ∈ mid, Grab.observation x.signal ∧ x.recipient.owner = owner) ∧
      ∃ pre e post watch t press w, entries = pre ++ e :: post ∧
        (∃ first rest, Windows.History.Trace profile mode p cfg serialize o pre first ∧
          before = first ++ rest) ∧
        e.source? p cfg serialize = some t ∧ t.turn? = some (o,.native (.pointer press),w) ∧
        press.action = .down b ∧ RawEvent.clamp lim (.pointer press) = .pointer place ∧
        Windows.History.Watched profile mode p cfg serialize o pre watch ∧
        Rested cfg.host.routing.accept watch w.host.clock.now place.position owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: pre ∧
          Windows.History.Last profile mode p cfg serialize o before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-4, H-8, H-9. The same for one window, and so for embedding and the headless host by
`gate_from_presentations_hosts`. -/
def secure_release_reachable_single : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) model initial (s : Runtime.State σ μ lim) out entries,
    Runtime.History.Run p cfg mode model initial s out entries →
    ∀ all, Runtime.History.Trace mode p entries all →
    ∀ left d right b, all = left ++ d :: right →
      (d.signal = .cancel b ∨ ∃ q tap, d.signal = .up b q tap) →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ before r place mid, left = before ++ ⟨r,.down b place⟩ :: mid ∧ r.owner = owner ∧
        (∀ x ∈ mid, Grab.observation x.signal ∧ x.recipient.owner = owner) ∧
      ∃ pre e post watch press, entries = pre ++ e :: post ∧
        (∃ first rest, Runtime.History.Trace mode p pre first ∧ before = first ++ rest) ∧
        e.input = .native (.pointer press) ∧
        press.action = .down b ∧ RawEvent.clamp lim (.pointer press) = .pointer place ∧
        Runtime.History.Watched mode p cfg.host.routing.accept pre watch ∧
        Rested cfg.host.routing.accept watch e.prior.host.clock.now place.position owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: pre ∧
          Runtime.History.Last mode p before (.shown v) ∧ x.ctx = v.context cfg.host.routing.accept

/-- A press of this button on the target `r` could still count at `now`. The target is not covered on the
screen. The press is one of the presses that the entries made, it is less than `Limits.secureHold` old, and
from it on every sample shows a view in which nothing lies over any part of the target. Each published view
is one of these samples. The target still has what it kept at the press (`Grab.Press`): the message of the tap
handler in the view that was on the screen at the press, and the texts that the target showed there. Every
view since then, also the one on the screen, shows the same texts in the target. `stamp` is that of the release. `p.stamp` is the
stamp that the device put on this very press (`Watch.presses`). If there was one, then it is
less than `Limits.secureHold` older by the clock of the display as well. If that clock went back between the two, the stamps say nothing, and only the
time of our own clock counts (`Grab.tooLong`). `Limits.secureHold` zero is no limit. The validator accepts no second press of a
button that is down. So this press is the one of the hold, or an earlier one, and then more is said. -/
def HeldShort {μ : Type} {lim : Limits} (watch : Watch μ lim) (now : Instant) (b : UInt8)
    (r : Grab.Recipient μ lim) (stamp : Option UInt32) : Prop :=
  ∃ p, r.press = some p ∧ Grab.tooLong lim p.stamp stamp = false ∧
  (∃ v, watch.screen = .shown v ∧ SecureAction.Uncovered v.root r.owner.id ∧
    SecureAction.Says v.root r.owner.id p.words) ∧
  ∃ before press rest, watch.seen = before ++ .sample press :: rest ∧
    (b,before.length,p.stamp) ∈ watch.presses ∧ (0 < lim.secureHold → now < press.time + lim.secureHold) ∧
    SecureAction.Uncovered press.ctx.root r.owner.id ∧
    (∃ t ∈ HitTarget.frontToBack press.ctx.root, t.id = r.owner.id ∧ p.tap = Grab.tapOf t ∧
      p.words = t.node.words) ∧
    ∀ x, SecureAction.Observation.sample x ∈ rest →
      SecureAction.Uncovered x.ctx.root r.owner.id ∧ SecureAction.Says x.ctx.root r.owner.id p.words

/-- What a window shows after a publication. The router has a tree with the composition `v` in it, and the screen has the
pixels of the drawing `d`. In `d` nothing lies over a view that the tree leaves uncovered, nor over a protected view that
still holds the pointer, and such a view is not just coming (`Composition.Bare`): its whole frame is
inside the window and inside each view around it that clips, and at every pixel of the frame, what
is painted after the view changes no colour, so the colour is what the view itself paints there over some ground. -/
def Unpainted {σ μ : Type} {lim : Limits} (cfg : Runtime.Config μ lim) (s : Runtime.State σ μ lim) : Prop :=
  ∃ root v b d, s.host.route.root = some root ∧ root.composition = some v ∧ s.front = some b ∧
    b.surface = Presentation.fresh cfg.target d ∧ (∀ id, SecureAction.Uncovered root id → v.Bare d id) ∧
    ∀ k p, Grab.token s.host.route.grab = some k → s.host.route.pressed = some p →
      (k.owner.id.secureDefault || cfg.host.routing.secure k.owner.id) = true → v.Bare d k.owner.id

/-- PRIMARY SPEC
H-4, H-8, R-1. **Nothing is painted over a protected target that is pressed.** Every published view of a window, from
any state and in full screen too, puts a tree into the router together with the drawing on the screen. If a press is
permitted on this tree, or a hold goes on in it, then the whole frame of the target can be seen: it is
inside the part of the window where views are painted, and no view around it cuts off a part. At every pixel of the frame the
screen has what the target itself paints there over some ground. Everything that is painted after the target
(`Composition.after`) leaves each of these pixels as it was, also where the target paints nothing: every later view, a text
that leaves its own frame, a view that is just leaving and the bars of a full screen. The target and all views around it are
fully opaque in the tree, and the target is not among the views that are just coming (`Composition.moving`). The last part says
that these are really all views whose entrance still runs. It is about `Transitions.State.compose`, which makes the
composition of every published view (`Runtime.State.prepare_composes`). A change of the program that would do so ends the hold with the view that shows it. The views of
`secure_hold_reachable` and of `secure_press` are such published views (`presentation_steps`), and no tree of a run is without its picture (`screen_composed`). This speaks of the
moment of each publication. In between nothing is drawn, so the pixels stay: every new picture of a window is made by
`Runtime.installFrame`, which gives the tree to the router in the same step. That was found by reading the code; there is no theorem
that no other function writes the picture. What the display system then shows is in `docs/publications.md` §8. A custom drawing or a
shadow that the target itself paints belongs to it. -/
def secure_unpainted : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Runtime.Work σ μ ε lim),
    (Runtime.publish mode p incoming w).published = true →
      Unpainted w.state.cfg (Runtime.publish mode p incoming w).state) ∧
  (∀ {μ : Type} {lim : Limits} (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)), (Runtime.publishWindow mode s w subs).published = true →
      Unpainted s.cfg (Runtime.publishWindow mode s w subs).state) ∧
  ∀ {μ : Type} {lim : Limits} (s : Transitions.State) (src : Transitions.Source μ lim) time viewport (v : Composition),
    s.compose src time viewport = .ok v → ∀ id, s.Entering src.snapshot time id →
      v.moving id = true ∧ ∀ d, ¬ v.Bare d id

/-- PRIMARY SPEC
H-4, H-8. In every initialized run of a set of windows, started without a profile or with one whose clipboard is
allowed by class alone: if a protected target got the release of a press, with or without a tap, then the hold was
short and nothing covered the target in it. The release came from an input that one entry of the run really routed. At
that moment the press was less than `Limits.secureHold` old on the input clock of the window, and no view that was
published since the press had another layer over any part of the target, also none that takes no input (`HeldShort`).
Every other hold of a protected target ends with a cancellation, which sends nothing (`grab_trace`, `grab_speakers`).
The message is that of the press, and no view since then showed another text in the target. That the release sends this
message and no other is in `secure_click_message`. The default restricted launch, with a grant
for each transfer, is in `scoped_secure_hold_reachable`. -/
def secure_hold_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ o all, Windows.History.Trace profile mode p cfg serialize o entries all →
    ∀ left d right b q tap, all = left ++ d :: right → d.signal = .up b q tap →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ pre e post watch t release w, entries = pre ++ e :: post ∧
        (∃ first rest, Windows.History.Trace profile mode p cfg serialize o pre first ∧
          left = first ++ rest) ∧
        e.source? p cfg serialize = some t ∧ t.turn? = some (o,.native (.pointer release),w) ∧
        release.action = .up b ∧ RawEvent.clamp lim (.pointer release) = .pointer q ∧
        Windows.History.Watched profile mode p cfg serialize o pre watch ∧
        HeldShort watch w.host.clock.now b d.recipient q.gestureTimeMs

/-- PRIMARY SPEC
H-4, H-8. The same for one window, and so for embedding and the headless host by
`gate_from_presentations_hosts`. -/
def secure_hold_reachable_single : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) model initial (s : Runtime.State σ μ lim) out entries,
    Runtime.History.Run p cfg mode model initial s out entries →
    ∀ all, Runtime.History.Trace mode p entries all →
    ∀ left d right b q tap, all = left ++ d :: right → d.signal = .up b q tap →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ pre e post watch release, entries = pre ++ e :: post ∧
        (∃ first rest, Runtime.History.Trace mode p pre first ∧ left = first ++ rest) ∧
        e.input = .native (.pointer release) ∧ release.action = .up b ∧
        RawEvent.clamp lim (.pointer release) = .pointer q ∧
        Runtime.History.Watched mode p cfg.host.routing.accept pre watch ∧
        HeldShort watch e.prior.host.clock.now b d.recipient q.gestureTimeMs

/-- What the holder of the pointer keeps of its press: something if it is protected, nothing otherwise. No driver
has marked the press as too long (`Grab.Press.spent`). -/
def PressKept {μ : Type} {lim : Limits} (host : Host.Config μ lim) (r : Route.State μ lim SecureAction.State) : Prop :=
  ∀ h, r.grab = some h →
    let id := h.recipient.owner.id
    h.recipient.press.isSome = (id.secureDefault || host.routing.secure id) ∧
      ((id.secureDefault || host.routing.secure id) = false → r.approved = none) ∧
      ∀ p, h.recipient.press = some p → p.spent = false

/-- PRIMARY SPEC
H-8. **A held protected view has what its press kept, and no other holder keeps anything**, in every window of every run. What is
kept is part of the hold, so it is gone when nobody holds the pointer: after the release, after a cancellation, and when the view
or the window is withdrawn or ends. A held view that is not protected has no approved press either.
In these runs, those of X11 and Wayland among them, no press is ever marked as too long, so no click is lost by a mark (`secure_click_counts`). -/
def secure_press_kept : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.History.Run profile p cfg mode serialize m entries →
    ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w → PressKept cfg.host w.host.route

/-- SECONDARY SPEC
H-8. The rule does let presses through. From any state that the expected samples describe, with nothing
held and no staged drag, a press on a protected target without a protected ancestor begins a grab exactly
if the replay of the expected samples and of the press itself permits it. -/
def secure_press_exact : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (host : Host.Config μ lim)
    (s : Runtime.State σ μ lim) (watch : Watch μ lim), watch.Holds host s →
    let routing := Host.routing s.cfg.host s.subscriptions
    ∀ q place b r, s.dispatchHost.route.grab = none → s.dispatchHost.route.transfer = none →
      q.action = .down b → b ∉ s.host.route.stream.held →
      RawEvent.clamp lim (.pointer q) = .pointer place →
      freshHit routing s.dispatchHost.route place.position = some r →
      routing.secure r.target.id = true → (∀ a ∈ r.target.ancestors, routing.secure a.id = false) →
      ∃ view, watch.screen = .shown view ∧
        let ctx := view.context host.routing.accept
        let gate := SecureAction.replay
          (watch.seen ++ [.sample ⟨ctx,s.host.clock.now,some place.position⟩])
        (Grab.token (Runtime.receiveInput p s (.native (.pointer q))).state.route.grab =
            some ⟨r.owner,b⟩ ↔
          SecureAction.permit gate ctx s.host.clock.now r.target place.position = true)

/-! ## The default launch of a restricted application

A connection that starts with a clipboard scope runs other budgets than those of `Windows.History.Run`.
Its history is `Trail`, and the definitions of the replay in `Trail` read only the calls and the machines
before them, as above. -/

section Scoped
open Windows.Restricted

/-- SECONDARY SPEC
H-1, H-8, C-1. Why the statements above carry over. Whatever the host reserves or refuses for the
clipboard, the input of a scoped budget leaves every window with the tree, lifetimes, gate, ledger, grab,
pointer, clock and settings that the class-only budget leaves for the same input. Only the ticket of a
field that waits for a paste can differ. -/
def scoped_input_routes : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) (o : WindowRoster.Owner),
    ((Scoped.stageMachine profile p m mode).1.state.windows[o]?).map Scoped.routed =
      ((Windows.Restricted.stage (Scoped.commands profile) mode p m).1.state.windows[o]?).map Scoped.routed

/-- PRIMARY SPEC
H-1, V-5, V-10, C-1. `route_last_publication` and `fresh_hit_presented` for a scoped application, the
default of a restricted launch. In every machine of its history each stored window routes against the last
view that was published in its lifetime. A fresh hit finds the front view of that tree, with its geometry
and its registered lifetime. Without a published view, and after the end, there is no hit. A grant that
is refused, a paste that is cancelled and a restart of the monitor are part of such a history. -/
def scoped_last_publication : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (config : Scoped.Config μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ o w, m.state.windows[o]? = some w →
      ∃ screen, Scoped.Trail.Last profile mode p cfg o entries screen ∧
        screen.Holds w.host.route ∧
        ∀ (routing : Route.Config μ lim SecureAction.State) at',
          (∀ r, freshHit routing w.dispatchHost.route at' = some r →
            ∃ v, screen = .shown v ∧ FreshHit v routing.accept at' r) ∧
          (screen.last? = none → freshHit routing w.dispatchHost.route at' = none)

/-- PRIMARY SPEC
V-5, V-10. `last_publication_witness` for a scoped application. The replayed screen is a function of the
entries. A view on it was published by exactly one place of the history, from the declaration, model and
geometry that the publisher got there, and no later entry published another one, withdrew it or ended the window. -/
def scoped_publication_witness : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) o
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) (screen : Screen μ lim),
    Scoped.Trail.Last profile mode p cfg o entries screen →
    (∀ other, Scoped.Trail.Last profile mode p cfg o entries other → other = screen) ∧
    ∀ v, screen.last? = some v → ∃ pre e post before machine,
      entries = pre ++ e :: post ∧ Scoped.Trail.Last profile mode p cfg o pre before ∧
      v.session = (Lifecycle.step before.session (some v.root.source)).1 ∧
      (∀ d ∈ post, Scoped.Trail.Did profile mode p cfg o d .kept) ∧
      (e.source? p cfg true).bind (Scoped.Trail.offered? profile mode p) = some machine ∧
      ∃ x, Windows.History.slot? p machine o = some x ∧
        let s := Windows.History.offeredWindow (Windows.History.remodelled p machine) x.2
        Runtime.DrawsWindow mode s x.1.window
          (Windows.History.heard p machine x.1.window.key) v.toPicture ∧
        v.scale = s.cfg.context.scale ∧
        v.constraints = if x.1.window.options.fullScreen then
          .tight ⟨s.chrome.body.width,s.chrome.body.height⟩ else s.cfg.context.constraints

/-- PRIMARY SPEC
H-1, H-8, H-9, C-1. `gate_from_presentations` for a scoped application. The gate and the pointer of each
stored window are the replay of the samples and resets that the entries of its history give, and every
sample shows a view that was the last published one at that place. -/
def scoped_gate_from_presentations : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (config : Scoped.Config μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ o w, m.state.windows[o]? = some w → ∃ watch,
      Scoped.Trail.Watched profile mode p cfg o entries watch ∧
      (∀ other, Scoped.Trail.Watched profile mode p cfg o entries other → other = watch) ∧
      w.host.route.gate = SecureAction.replay watch.seen ∧
      w.host.route.gate = SecureAction.run (SecureAction.sinceReset watch.seen) ∧
      w.host.route.pointer = watch.pointer ∧
      Scoped.Trail.Last profile mode p cfg o entries watch.screen ∧
      ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
        Scoped.Trail.Last profile mode p cfg o before (.shown v) ∧
        x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-1, H-8, H-9, C-1. `secure_press_reachable` for a scoped application. If the next budget routes a press
while nothing holds the pointer, and afterwards a protected target holds it, then the pointer has rested
on this very appearance of the target for the secure delay. The budget is that of the machine, or of the
machine after it admitted an input. The time is the input clock of the window. -/
def scoped_secure_press_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (config : Scoped.Config μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ (t : Windows.Machine σ μ ε ρ lim), (t = m ∨ ∃ i errors, Windows.accept m i = .ok (t,errors)) →
    ∀ o w v q b token, t.turn? = some (o,.native (.pointer q),w) → q.action = .down b →
      w.host.route.grab = none →
      (Scoped.stageMachine profile p t mode).1.state.windows[o]? = some v →
      Grab.token v.host.route.grab = some token →
      (token.owner.id.secureDefault || cfg.host.routing.secure token.owner.id) = true →
      ∃ watch place, Scoped.Trail.Watched profile mode p cfg o entries watch ∧
        RawEvent.clamp lim (.pointer q) = .pointer place ∧
        Rested cfg.host.routing.accept watch w.host.clock.now place.position token.owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
          Scoped.Trail.Last profile mode p cfg o before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-4, H-8, H-9, C-1. `secure_release_reachable` for a scoped application. Whatever ends the hold of a
protected target was preceded in the same window lifetime by a press of the same button on the same
lifetime of the target, and between them only this target was given anything. The press came from an input
that one entry of the history really routed, and at that moment the pointer had rested on this very
appearance of the target for the secure delay. -/
def scoped_secure_release_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Profile) (config : Scoped.Config μ)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    Scoped.Trail profile p cfg config mode m entries →
    ∀ o all, Scoped.Trail.Trace profile mode p cfg o entries all →
    ∀ left d right b, all = left ++ d :: right →
      (d.signal = .cancel b ∨ ∃ q tap, d.signal = .up b q tap) →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ before r place mid, left = before ++ ⟨r,.down b place⟩ :: mid ∧ r.owner = owner ∧
        (∀ x ∈ mid, Grab.observation x.signal ∧ x.recipient.owner = owner) ∧
      ∃ pre e post watch t press w, entries = pre ++ e :: post ∧
        (∃ first rest, Scoped.Trail.Trace profile mode p cfg o pre first ∧ before = first ++ rest) ∧
        e.source? p cfg true = some t ∧ t.turn? = some (o,.native (.pointer press),w) ∧
        press.action = .down b ∧ RawEvent.clamp lim (.pointer press) = .pointer place ∧
        Scoped.Trail.Watched profile mode p cfg o pre watch ∧
        Rested cfg.host.routing.accept watch w.host.clock.now place.position owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: pre ∧
          Scoped.Trail.Last profile mode p cfg o before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-4, H-8, C-1. `secure_hold_reachable` for a scoped application, the default of a restricted launch. -/
def scoped_secure_hold_reachable : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Windows.Restricted.Profile)
    (config : Windows.Restricted.Scoped.Config μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.Restricted.Scoped.Trail profile p cfg config mode m entries →
    ∀ o all, Windows.Restricted.Scoped.Trail.Trace profile mode p cfg o entries all →
    ∀ left d right b q tap, all = left ++ d :: right → d.signal = .up b q tap →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ pre e post watch t release w, entries = pre ++ e :: post ∧
        (∃ first rest, Windows.Restricted.Scoped.Trail.Trace profile mode p cfg o pre first ∧
          left = first ++ rest) ∧
        e.source? p cfg true = some t ∧ t.turn? = some (o,.native (.pointer release),w) ∧
        release.action = .up b ∧ RawEvent.clamp lim (.pointer release) = .pointer q ∧
        Windows.Restricted.Scoped.Trail.Watched profile mode p cfg o pre watch ∧
        HeldShort watch w.host.clock.now b d.recipient q.gestureTimeMs

/-- PRIMARY SPEC
H-8. `secure_press_kept` for the default restricted launch. -/
def scoped_secure_press_kept : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Windows.Restricted.Profile) config (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (m : Windows.Machine σ μ ε ρ lim) entries,
    Windows.Restricted.Scoped.Trail profile p cfg config mode m entries →
    ∀ (o : WindowRoster.Owner) w, m.state.windows[o]? = some w → PressKept cfg.host w.host.route

/-- PRIMARY SPEC
H-1, H-4, H-8, H-9, C-1. The X11 connection of the default restricted launch has such a history. This is
so after any turns, and also at each point within the next one, even if that turn fails later. The history
begins with the real launch, its budgets reported exactly the events that the host got, and each stored
window is where the replay says: the last published view, the gate, the pointer and the grab. The options of
the host in its settings are those that the driver gave, so the protected targets are the same. So the statements above and `scoped_grab_trace` hold for the connection. The host may share memory, pace frames
and release late frames or not. -/
def scoped_presented_x11 : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (k : X11.Multi.ScopedSlot.Launch σ μ ε ρ)
    (cfg : X11.Backend.Config μ lim) name data now first out (shared paced latched : Bool) reports
    (s : X11.Multi.State σ μ ε ρ lim),
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (first,out) →
    X11.Multi.Turns (((first.share shared).pace paced).latch latched) reports s →
    let known (m : Windows.Machine σ μ ε ρ lim) (events : List (WindowRoster.Owner × Event)) : Prop :=
      ∃ settings entries, settings.host = cfg.host ∧
        Scoped.Trail k.profile k.program settings k.config k.mode m entries ∧
        Scoped.budgetEvents entries = events ∧
        ∀ o w, m.state.windows[o]? = some w → ∃ watch all,
          Scoped.Trail.Watched k.profile k.mode k.program settings o entries watch ∧
          watch.Holds settings.host w ∧
          Scoped.Trail.Last k.profile k.mode k.program settings o entries watch.screen ∧
          Scoped.Trail.Trace k.profile k.mode k.program settings o entries all ∧ Holding all w
    (∀ m, s.runtime = some m → known m (reports.flatMap (·.events))) ∧
    ∀ i b, X11.Multi.Before s i b → ∀ m, b.1.runtime = some m →
      known m (reports.flatMap (·.events) ++ b.2.2.1.toList.flatMap (·.events))

end Scoped

/-! ### A press that waited (docs/publications.md §4)

The statements above count the rest from the time at which events were read. An event can wait: the program was
busy and reads a press long after the button went down. The display puts its own time on its events, so the
driver can tell. `Punctual` says that a history has no press that the driver knew to be too early, and
`MadeAfter` says what that means in the time of the display. -/

/-- `Rested`, and the press was made after the rest too. `seen` is what the display had said before the press,
and `stamp` is the time that the display put on the press. Without a stamp this says no more than `Rested`. -/
def RestedThrough {μ : Type} {lim : Limits} (accept : Retained μ → Bool) (watch : Watch μ lim)
    (now : Instant) (at' : Point) (o : Lifecycle.Owner) (seen : List SecureAction.Reading)
    (stamp : Option UInt32) : Prop :=
  ∃ view, watch.screen = .shown view ∧ ∃ before first rest,
    watch.seen ++ [.sample ⟨view.context accept,now,some at'⟩] =
      before ++ (first :: rest).map SecureAction.Observation.sample ∧
    first.time + lim.secureDelay ≤ now ∧
    (∀ x ∈ first :: rest, SecureAt x o ∧ first.time ≤ x.time ∧ x.time ≤ now) ∧
    ∀ t, stamp = some t → SecureAction.MadeAfter lim seen ⟨now,t⟩ first.time

/-- Every press that a protected target of the window `o` got came from the input of one entry, and it was made
after its rest: `RestedThrough`, with everything that the display had said before that entry. `Trace` and
`Watched` are the replays of the history that `entries` belongs to. -/
def PressesMade {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (serialize : Bool) (o : WindowRoster.Owner)
    (Trace : List (Windows.History.Entry σ μ ε ρ lim) → List (Grab.Delivery μ lim) → Prop)
    (Watched : List (Windows.History.Entry σ μ ε ρ lim) → Watch μ lim → Prop)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) : Prop :=
  ∀ all, Trace entries all → ∀ left r b place right, all = left ++ ⟨r,.down b place⟩ :: right →
    (r.owner.id.secureDefault || cfg.host.routing.secure r.owner.id) = true →
    ∃ pre e post watch t press w, entries = pre ++ e :: post ∧
      (∃ first rest, Trace pre first ∧ left = first ++ rest) ∧
      e.source? p cfg serialize = some t ∧ t.turn? = some (o,.native (.pointer press),w) ∧
      press.action = .down b ∧ RawEvent.clamp lim (.pointer press) = .pointer place ∧ Watched pre watch ∧
      RestedThrough cfg.host.routing.accept watch w.host.clock.now place.position r.owner
        (SecureAction.heard (Windows.History.arrivals pre)) press.gestureTimeMs

/-- PRIMARY SPEC
H-8. A press on a protected target counts only if it was made after the rest, and not only read after it. This is
about every initialized run of a set of windows, started without a profile or with one whose clipboard is allowed by
class alone, in which the driver asked before each press (`Punctual`; `press_made_reachable` says that the X11 driver
does). Take any press that a protected target got. The pointer had rested on this very appearance of the target for
the secure delay, in the time at which the events were read, as in `secure_press_reachable`. And if the press has a
stamp of the display, then the same is true in the time of the display, for whatever real times fit the stamps
(`Arrival.Stamped`):

* If the rest began with an event of the display, the display counted the whole delay from this event to the press.
* If it began with a publication or a new start of the monitor, then every event of the last seconds bounds the
  time of the press: it was read, and then the display counted at least the rest of the delay up to the press.

So a press that was already waiting when the button appeared does not count, once the display has said anything
in the last seconds that did not wait as long. If every event of the last seconds waited as long as the press,
nobody can tell, and only the first part holds. The same for the default restricted launch, with a grant for each
transfer, is in `press_made_reachable`. -/
def press_made : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (profile : Option Windows.Restricted.Profile)
    (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (m : Windows.Machine σ μ ε ρ lim) entries, 0 < lim.secureDelay →
    Windows.History.Run profile p cfg mode serialize m entries →
    SecureAction.Punctual lim (Windows.History.arrivals entries) →
    ∀ o, PressesMade p cfg serialize o (Windows.History.Trace profile mode p cfg serialize o)
      (Windows.History.Watched profile mode p cfg serialize o) entries

/-- PRIMARY SPEC
H-8. The X11 driver asks before each press, in every run. After any turns from a real start, ordinary, with an
input method or restricted, and at each point within the next turn, the machine of the driver has a history whose
reports are those that the host got, and in this history no press was read that the stamps show to be made before
its rest was over. The settings of this history have the options that the driver gave (`cfg.host`), and so the same
protected targets. So `press_made` holds for all presses of it. For the default restricted launch, whose
clipboard is scoped, the same is said directly. -/
def press_made_reachable : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (cfg : X11.Backend.Config μ lim) name data now profile ime first out
      (requested available paced latched : Bool) reports s,
    X11.Multi.Opened p cfg name data mode now profile ime first out →
    X11.Multi.Turns (((first.share (if profile.isSome then false else requested && available)).pace
      paced).latch latched) reports s →
    let known m reports := ∃ settings entries, ∃ edges : List (X11.Multi.Edge σ μ ε ρ lim),
      settings.host = cfg.host ∧ Windows.History.Run profile p settings mode true m entries ∧
      X11.Multi.Iteration.Aligned profile edges (entries.filterMap Windows.History.Entry.report?) reports ∧
      SecureAction.Punctual lim (Windows.History.arrivals entries)
    (∀ m, s.runtime = some m → known m reports) ∧
    ∀ i b, X11.Multi.Before s i b → ∀ m, b.1.runtime = some m → known m (reports ++ b.2.2.1.toList)) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (k : X11.Multi.ScopedSlot.Launch σ μ ε ρ)
    (cfg : X11.Backend.Config μ lim) name data now first out (shared paced latched : Bool) reports
    (s : X11.Multi.State σ μ ε ρ lim), 0 < lim.secureDelay →
    X11.Multi.startProfile k.profile (.scoped k.config) k.program cfg name data k.mode now =
      .ok (first,out) →
    X11.Multi.Turns (((first.share shared).pace paced).latch latched) reports s →
    let known m events := ∃ settings entries, settings.host = cfg.host ∧
      Windows.Restricted.Scoped.Trail k.profile k.program settings k.config k.mode m entries ∧
      Windows.Restricted.Scoped.budgetEvents entries = events ∧
      SecureAction.Punctual lim (Windows.History.arrivals entries) ∧
      ∀ o, PressesMade k.program settings true o
        (Windows.Restricted.Scoped.Trail.Trace k.profile k.mode k.program settings o)
        (Windows.Restricted.Scoped.Trail.Watched k.profile k.mode k.program settings o) entries
    (∀ m, s.runtime = some m → known m (reports.flatMap (·.events))) ∧
    ∀ i b, X11.Multi.Before s i b → ∀ m, b.1.runtime = some m →
      known m (reports.flatMap (·.events) ++ b.2.2.1.toList.flatMap (·.events))

/-- SECONDARY SPEC
H-8. The new condition lets ordinary presses through. If the display put no stamp on a press, the driver changes
nothing before it, so that `secure_press_exact` decides as before. With a stamp the same holds if the rest was a
full millisecond longer than the delay (stamps are whole milliseconds, so less cannot be told), in each of these
cases:

* The press is the first event with a stamp.
* The clock of the display stands still: 64 events in a row had this stamp.
* The press waited no longer than each event before it, for some real times that fit the stamps. -/
def press_prompt : Prop :=
  ∀ {lim : Limits} (gate : SecureAction.State) (now : Nat) (q : PointerEvent)
    (seen : List SecureAction.Reading),
    let past := SecureAction.Arrival.replay lim seen
    let early := SecureAction.anyLate lim gate now [.pointer q] past
    (q.gestureTimeMs = none → early = false) ∧
    ((∀ o start, gate.dwell = some (o,start) → start + lim.secureDelay ≤ now →
        start + lim.secureDelay + 1000000 ≤ now) →
      ∀ t, q.gestureTimeMs = some t →
        (seen = [] ∨
          (∃ a, past = some a ∧ t = a.last ∧ SecureAction.Arrival.frozen ≤ a.same + 1) ∨
          ∃ (xs : List (SecureAction.Reading × Nat)) (made : Nat), xs.map Prod.fst = seen ∧
            SecureAction.Arrival.Stamped (xs ++ [(⟨now,t⟩,made)]) ∧
            ∀ x ∈ xs, ((now / 1000000 : Nat) : Int) - made ≤ x.1.ms - x.2) →
        early = false)

end LeanGtk.Spec

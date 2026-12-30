import LeanGtk.App.Fast.Latency
import LeanGtk.App.HistoryFresh
import LeanGtk.App.SingleHistory

/-! # The last tree that a window presented (Plan.md §4.6 H-1, §4.7 V-5, V-10, review/PLAN.md §6)

A click is judged against the tree on the screen. This file says which tree that is, without reading
the router: a replay of the published views and the ends of one window lifetime. Each published view
is evidence about the state handed to the publisher, that is about its declaration, layout, scale and
constraints. The stored geometry is no substitute. It is another one while a change of the scale is
staged, after a resize whose view could not be made, and in full screen.

* `Screen` is what a lifetime shows, and `Outcome` what one turn did to it.
* `Replay` folds the changes of a list of entries. It knows nothing about windows, so that other
  observations of the same entries, such as the samples of the monitor of protected actions, can use
  the same induction.
* `Runtime.History` applies it to the single window, `Windows.History` to a set of windows.

The logical frame number of a view is `Lifecycle.Session.frame`. There is no second one here.
-/

namespace LeanGtk.Presented

variable {μ α : Type} {lim : Limits}

/-- One published view: the tree for input with its layout, the scale it was drawn at and the
constraints of its layout. -/
structure Picture (μ : Type) (lim : Limits) where
  /-- The tree that input is tested against. -/
  root : LaidOut μ lim
  /-- The scale of this view, not the one that may be staged for the next. -/
  scale : Scale
  /-- The room of the content, in full screen without the bar. -/
  constraints : Constraints

/-- The last published view with the lifetimes that it registered. -/
structure View (μ : Type) (lim : Limits) extends Picture μ lim where
  /-- The lifetimes after this view, with its logical frame number. -/
  session : Lifecycle.Session μ

/-- What one window lifetime shows. -/
inductive Screen (μ : Type) (lim : Limits) where
  /-- No view was published in this lifetime. -/
  | blank
  /-- The last published view is on the screen. -/
  | shown (view : View μ lim)
  /-- The view was withdrawn, because it still had a secret field that the program had given up, and the new view could not
  be drawn. Its picture is still on the screen, but no tree is left. -/
  | withdrawn (session : Lifecycle.Session μ)
  /-- The window has ended. No tree is left. -/
  | ended (session : Lifecycle.Session μ)

/-- The last published view, unless there was none, it was withdrawn or the window has ended. -/
def Screen.last? : Screen μ lim → Option (View μ lim)
  | .shown v => some v
  | _ => none

/-- The lifetimes that are registered now. -/
def Screen.session : Screen μ lim → Lifecycle.Session μ
  | .blank => Lifecycle.empty
  | .shown v => v.session
  | .withdrawn s | .ended s => s

/-- What one turn did to a presentation. -/
inductive Outcome (μ : Type) (lim : Limits) where
  /-- Neither a published view nor an end. -/
  | kept
  /-- A new view was published. -/
  | drawn (picture : Picture μ lim)
  /-- The view was withdrawn. -/
  | withdrawn
  /-- The window ended. -/
  | ended

/-- What a turn without a published view did. -/
def Outcome.quiet (ended withdrawn : Bool) : Outcome μ lim :=
  if ended then .ended else if withdrawn then .withdrawn else .kept

/-- It shows no picture. -/
theorem Outcome.quiet_undrawn (ended withdrawn : Bool) (x : Picture μ lim) : Outcome.quiet ended withdrawn ≠ .drawn x := by
  cases ended <;> cases withdrawn <;> nofun

/-- A published view replaces the tree and advances the session by it. An end and a withdrawal close every lifetime.
Nothing else does anything. -/
def Outcome.next : Outcome μ lim → Screen μ lim → Screen μ lim
  | .kept,a => a
  | .drawn x,a => .shown {x with session := (Lifecycle.step a.session (some x.root.source)).1}
  | .withdrawn,a => .withdrawn (Lifecycle.step a.session none).1
  | .ended,a => .ended (Lifecycle.step a.session none).1

/-- The router presents exactly this: the same tree or none, with the same registered lifetimes. -/
def Screen.Holds (a : Screen μ lim) (r : Route.State μ lim α) : Prop :=
  r.root = a.last?.map (·.root) ∧ r.session = a.session

/-- A step of the router that keeps its presentation keeps the claim. -/
theorem Screen.Holds.keep {a : Screen μ lim} {r s : Route.State μ lim α} (h : a.Holds s)
    (same : Route.Shows r s) : a.Holds r := ⟨same.1.trans h.1,same.2.trans h.2⟩

/-- What a fresh hit at a place resolves to: the front view that takes input there, with its lifetime.
Without a presented tree there is none. -/
def freshHit (cfg : Route.Config μ lim α) (r : Route.State μ lim α) (p : Point) :
    Option (Grab.Recipient μ lim) := (Route.context cfg r).bind (Grab.pick · p)

/-- A fresh hit reads the last published view and nothing else: the hit test runs on its tree, and the
owner is registered in its session. -/
theorem Screen.Holds.fresh {a : Screen μ lim} {r : Route.State μ lim α} (h : a.Holds r)
    (cfg : Route.Config μ lim α) (p : Point) {t : Grab.Recipient μ lim}
    (hit : freshHit cfg r p = some t) :
    ∃ v, a = .shown v ∧ hitTest v.root p cfg.accept = some t.target ∧
      Lifecycle.owner? v.session t.target.id = some t.owner := by
  obtain ⟨root,session⟩ := h
  simp only [freshHit,Route.context,root,session] at hit
  cases a with
  | blank | withdrawn _ | ended _ => simp [Screen.last?] at hit
  | shown v =>
    simp only [Screen.last?,Option.map_some,Option.bind_some,Grab.pick,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hit
    obtain ⟨n,found,_,_,o,owner,eq⟩ := hit
    cases eq
    refine ⟨v,rfl,found,owner.trans (congrArg some ?_)⟩
    have same : o.id = n.id := by
      unfold Lifecycle.owner? at owner
      split at owner
      · cases owner; rfl
      · contradiction
    cases o
    cases same
    rfl

/-- Fold what was observed at each entry, from the oldest on. `Did` relates an entry to its
observation and `next` applies it. -/
inductive Replay {ε κ β : Type} (Did : ε → κ → Prop) (next : κ → β → β) (start : β) :
    List ε → β → Prop where
  | nil : Replay Did next start [] start
  | snoc {entries e a c} : Replay Did next start entries a → Did e c →
      Replay Did next start (entries ++ [e]) (next c a)

/-- If each entry has one observation at most, the replay has one result at most. -/
theorem Replay.unique {ε κ β : Type} {Did : ε → κ → Prop} {next : κ → β → β} {start a b : β}
    {entries : List ε} (one : ∀ e c d, Did e c → Did e d → c = d)
    (x : Replay Did next start entries a) (y : Replay Did next start entries b) : a = b := by
  induction x generalizing b with
  | nil =>
    generalize h : ([] : List ε) = es at y
    cases y with
    | nil => rfl
    | snoc => simp at h
  | @snoc es e _ c _ did ih =>
    generalize h : es ++ [e] = all at y
    cases y with
    | nil => simp at h
    | snoc before did' =>
      obtain ⟨rfl,last⟩ := List.append_inj' h rfl
      cases last
      rw [ih before,one _ _ _ did did']

section
variable {ε : Type} {Did : ε → Outcome μ lim → Prop} {entries : List ε} {a : Screen μ lim}

/-- The view on the screen comes from one entry, and no later entry published a view, withdrew it or ended the
window. So `last` in this file means the last one. -/
theorem Replay.last {v : View μ lim} (h : Replay Did Outcome.next .blank entries a)
    (shown : a.last? = some v) :
    ∃ pre e post before, entries = pre ++ e :: post ∧ Replay Did Outcome.next .blank pre before ∧
      Did e (.drawn v.toPicture) ∧
      v.session = (Lifecycle.step before.session (some v.root.source)).1 ∧
      ∀ d ∈ post, Did d .kept := by
  induction h with
  | nil => contradiction
  | @snoc es e a c prior did ih =>
    cases c with
    | kept =>
      obtain ⟨pre,x,post,before,rfl,first,drawn,session,later⟩ := ih shown
      refine ⟨pre,x,post ++ [e],before,by simp,first,drawn,session,?_⟩
      intro d mem
      rcases List.mem_append.mp mem with old | new
      · exact later d old
      · cases List.mem_singleton.mp new
        exact did
    | drawn x =>
      cases shown
      exact ⟨es,e,[],a,rfl,prior,did,rfl,by simp⟩
    | withdrawn | ended => contradiction
end

end LeanGtk.Presented

namespace LeanGtk.Runtime
open Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A picture made from this state: its tree was built from the program's scene for the current model
and laid out for the current geometry. Nothing here reads the state after the publication. -/
def Draws (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (x : Picture μ lim) : Prop :=
  ∃ (f : Snapshot.Frame σ μ ε lim) (a : Prepared σ μ ε lim),
    Snapshot.buildWith mode.prepare s.cfg.context p s.tree ⟨s.model,[]⟩ = .ok f ∧
    s.prepare f = .ok a ∧
    x = ⟨(a.frame s).layout.root,s.cfg.context.scale,s.cfg.context.constraints⟩

/-- Full screen changes the geometry of a state only. -/
theorem State.framed_tree (s : State Unit μ lim) (w : WindowSpec μ) :
    (s.framed w).tree = s.tree ∧ (s.framed w).model = s.model := by
  unfold State.framed
  split <;> exact ⟨rfl,rfl⟩

/-- A picture of one declared window. In full screen the content was laid out below the bar and takes
no input there. -/
def DrawsWindow (mode : Mode μ) (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ))
    (x : Picture μ lim) : Prop :=
  ∃ content, Draws mode (windowProgram w subs) (s.framed w) content ∧
    x = {content with root := s.bounded w content.root}

/-- One state makes one picture. -/
theorem Draws.unique {mode : Mode μ} {p : Program σ μ ε ρ} {s : State σ μ lim} {x y : Picture μ lim}
    (h : Draws mode p s x) (k : Draws mode p s y) : x = y := by
  obtain ⟨f,a,built,made,rfl⟩ := h
  obtain ⟨g,b,built',made',rfl⟩ := k
  cases built.symm.trans built'
  cases made.symm.trans made'
  rfl

/-- One declared window and state make one picture. -/
theorem DrawsWindow.unique {mode : Mode μ} {s : State Unit μ lim} {w : WindowSpec μ}
    {subs : List (Sub μ)} {x y : Picture μ lim} (h : DrawsWindow mode s w subs x)
    (k : DrawsWindow mode s w subs y) : x = y := by
  obtain ⟨c,made,rfl⟩ := h
  obtain ⟨d,made',rfl⟩ := k
  rw [made.unique made']

/-- The scale of a picture is that of the state it was drawn from, in full screen too. -/
theorem DrawsWindow.scale {mode : Mode μ} {s : State Unit μ lim} {w : WindowSpec μ}
    {subs : List (Sub μ)} {x : Picture μ lim} (h : DrawsWindow mode s w subs x) :
    x.scale = s.cfg.context.scale := by
  obtain ⟨_,⟨_,_,_,_,rfl⟩,rfl⟩ := h
  unfold State.framed
  split <;> rfl

/-- The constraints of a picture are the stored ones, or in full screen the room below the bar. -/
theorem DrawsWindow.constraints {mode : Mode μ} {s : State Unit μ lim} {w : WindowSpec μ}
    {subs : List (Sub μ)} {x : Picture μ lim} (h : DrawsWindow mode s w subs x) :
    x.constraints = if w.options.fullScreen then
      .tight ⟨s.chrome.body.width,s.chrome.body.height⟩ else s.cfg.context.constraints := by
  obtain ⟨_,⟨_,_,_,_,rfl⟩,rfl⟩ := h
  unfold State.framed
  split <;> rfl

/-- The step of the presentation at the publisher, for a published view, an end and everything else. -/
theorem Unpublished.holds {s post : State σ μ lim} {ended withdrawn : Bool} {a : Screen μ lim}
    (h : Unpublished (ended || withdrawn) s post) (prior : a.Holds s.host.route) :
    (Outcome.next (.quiet ended withdrawn) a).Holds post.host.route := by
  unfold Unpublished at h
  cases ended <;> cases withdrawn
  · exact prior.keep h.1
  all_goals exact ⟨h.1,by rw [h.2,prior.2]; rfl⟩

/-- The step of the presentation at an installed view. -/
theorem installed {a : Screen μ lim} {s post : State σ μ lim} {x : Picture μ lim}
    (prior : a.Holds s.host.route) (root : post.host.route.root = some x.root)
    (session : post.host.route.session =
      (Lifecycle.step s.host.route.session (some x.root.source)).1) :
    (Outcome.next (.drawn x) a).Holds post.host.route :=
  ⟨root,by rw [session,prior.2]; rfl⟩

/-- What one budget of a single window did, from the state that its publisher got and the report
whether a view was published or withdrawn. `idle` says that no native input waits for a view. The picture comes
from the state before the publication. -/
inductive Delivered (mode : Mode μ) (p : Program σ μ ε ρ) (idle : Bool) (s : State σ μ lim)
    (published withdrawn : Bool) : Outcome μ lim → Prop where
  | drawn {x} : published = true → Draws mode p s x → Delivered mode p idle s published withdrawn (.drawn x)
  | ended : published = false → (idle && s.ending) = true → Delivered mode p idle s published withdrawn .ended
  | withdrawn : published = false → (idle && s.ending) = false → withdrawn = true →
      Delivered mode p idle s published withdrawn .withdrawn
  | kept : published = false → (idle && s.ending) = false → withdrawn = false →
      Delivered mode p idle s published withdrawn .kept

/-- With a published view it drew one, and without one it did what the reports say. -/
theorem Delivered.cases {mode : Mode μ} {p : Program σ μ ε ρ} {idle published withdrawn : Bool} {s : State σ μ lim}
    {c : Outcome μ lim} (did : Delivered mode p idle s published withdrawn c) :
    (published = true → ∃ x, c = .drawn x) ∧ (published = false → c = .quiet (idle && s.ending) withdrawn) := by
  cases did with
  | drawn yes => exact ⟨fun _ => ⟨_,rfl⟩,fun no => absurd (yes.symm.trans no) Bool.noConfusion⟩
  | ended no over => exact ⟨fun yes => absurd (yes.symm.trans no) Bool.noConfusion,fun _ => by rw [over]; rfl⟩
  | withdrawn no stays gone =>
    exact ⟨fun yes => absurd (yes.symm.trans no) Bool.noConfusion,fun _ => by rw [stays,gone]; rfl⟩
  | kept no stays here =>
    exact ⟨fun yes => absurd (yes.symm.trans no) Bool.noConfusion,fun _ => by rw [stays,here]; rfl⟩

/-- It did one thing. -/
theorem Delivered.unique {mode : Mode μ} {p : Program σ μ ε ρ} {idle published withdrawn : Bool}
    {s : State σ μ lim} {c d : Outcome μ lim} (h : Delivered mode p idle s published withdrawn c)
    (k : Delivered mode p idle s published withdrawn d) : c = d := by
  cases pub : published with
  | false => exact (h.cases.2 pub).trans (k.cases.2 pub).symm
  | true =>
    obtain ⟨x,rfl⟩ := h.cases.1 pub
    obtain ⟨y,rfl⟩ := k.cases.1 pub
    cases h with | drawn _ a => cases k with | drawn _ b => exact congrArg _ (a.unique b)

/-- One budget from any state with a known presentation, for any routed input that kept it. This is
the induction step for every way to deliver input: the ordinary one, a reduced batch, and a late
sample. It holds for a retry, a clock, a stale answer and a view that failed as well. -/
theorem turn_presented (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (cs : List (Cmd μ ε)) (e : HostInput μ ρ) {a : Screen μ lim}
    (prior : a.Holds s.host.route) (shows : Route.Shows incoming.state.route s.host.route) :
    let w := update mode p s incoming cs e
    let r := finish incoming w (publish mode p incoming w)
    ∃ c, Delivered mode p incoming.retry.isEmpty w.state r.2.published r.2.withdrawn c ∧
      (c.next a).Holds r.1.host.route := by
  intro w r
  let post := Runtime.publish mode p incoming w
  have staged : a.Holds w.state.host.route := prior.keep shows
  cases pub : post.published with
  | true =>
    obtain ⟨_,f,x,built,made,_,_,root,_,session,_⟩ := publish_snapshot mode p incoming w pub
    rw [publish_model] at built
    exact ⟨_,.drawn pub ⟨f,x,built,made,rfl⟩,installed staged root session⟩
  | false =>
    have kept := (publish_kept mode p incoming w pub).holds staged
    refine ⟨_,?_,kept⟩
    change Delivered mode p _ _ post.published post.withdrawn _
    cases over : incoming.retry.isEmpty && w.state.ending <;> cases gone : post.withdrawn
    · exact .kept pub over rfl
    · exact .withdrawn pub over rfl
    all_goals exact .ended pub over

/-- Pointer samples that one frame may skip never change what is presented, reduced or not. -/
theorem Input.dispatch_shows (delivery : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    Route.Shows (Input.dispatch delivery s raw).state.route s.host.route := by
  have full : Route.Shows (Input.reference s raw).state.route s.host.route :=
    Route.batch_shows _ _ _ _
  unfold Input.dispatch
  change Route.Shows ((?f : _ → Host.Output μ lim) (@ite ?D ?c ?i ?x ?y)).state.route _
  split
  · dsimp only
    split
    · split
      · exact ⟨rfl,(Route.batch_shows _ _ _ _).2⟩
      · exact full
    · exact full
  · exact full

/-- A batch is routed at the clock of its window, reduced or not. -/
theorem Input.dispatch_now (delivery : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    (Input.dispatch delivery s raw).state.route.activation.now =
      (s.host.route.activation.tick lim s.host.clock.now).now := by
  have batch (xs : List RawEvent) : (Route.batch (Host.routing s.cfg.host s.subscriptions)
      s.dispatchHost.route s.host.clock.now xs).state.activation.now =
        (s.host.route.activation.tick lim s.host.clock.now).now := Route.batch_now _ _ _ _
  unfold Input.dispatch
  change ((?f : _ → Host.Output μ lim) (@ite ?D ?c ?i ?x ?y)).state.route.activation.now = _
  split
  · dsimp only
    split
    · split
      · exact batch _
      · exact batch _
    · exact batch _
  · exact batch _

/-- A reduced batch empties the gate and leaves the pointer where the whole batch does. Only a tree
without a protected or path-sensitive target allows it. So nothing that it leaves held is protected. -/
theorem Input.dispatch_reduced (delivery : Coalesce.Mode) (s : State σ μ lim) (raw : List RawEvent) :
    Input.dispatch delivery s raw = Input.reference s raw ∨
      (Input.eligible delivery s = true ∧
        (Input.dispatch delivery s raw).state.route.gate = {} ∧
        (Input.dispatch delivery s raw).state.route.pointer =
          (Validator.run lim s.host.route.stream raw).events.foldl Coalesce.track
            s.host.route.pointer ∧
        ∀ k, Grab.token (Input.dispatch delivery s raw).state.route.grab = some k →
          (k.owner.id.secureDefault || s.cfg.host.routing.secure k.owner.id) = false ∧
            (Input.dispatch delivery s raw).state.route.approved = none ∧
            (Input.dispatch delivery s raw).state.route.pressed = none) := by
  generalize eq : Input.dispatch delivery s raw = out
  unfold Input.dispatch at eq
  change (?f : _ → Host.Output μ lim) (@ite ?D ?c ?i ?x ?y) = _ at eq
  split at eq
  · rename_i allowed
    dsimp only at eq
    split at eq
    · split at eq
      · rename_i h
        subst eq
        refine .inr ⟨allowed,rfl,h.2.2.trans ((Coalesce.trace .hover _ _).position _),?_⟩
        simp only [Input.eligible,Bool.and_eq_true] at allowed
        obtain ⟨⟨⟨⟨⟨⟨⟨_,grab⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := allowed.1
        have none : s.dispatchHost.route.grab = Option.none := Option.isNone_iff_eq_none.mp grab
        refine Route.after_free (Host.routing s.cfg.host s.subscriptions)
          {s.dispatchHost.route with activation := s.dispatchHost.route.activation.tick lim s.host.clock.now} _
          (fun ctx shown t mem => ?_) (fun k token => ?_)
        · obtain ⟨root,installed,rfl⟩ := Option.map_eq_some_iff.mp shown
          have tree := allowed.2
          rw [show s.host.route.root = some root from installed] at tree
          simp only [Option.any_some,Bool.not_eq_true',List.any_eq_false] at tree
          have calm := tree t mem
          simp only [Input.sensitive,Bool.or_eq_true,not_or,Bool.not_eq_true] at calm
          exact calm.1.1.1
        · change Grab.token s.dispatchHost.route.grab = some k at token
          rw [none] at token
          cases token
      · exact .inl eq.symm
    · exact .inl eq.symm
  · exact .inl eq.symm

/-- One budget with a batch of native events, where a caller may allow that samples are skipped. -/
theorem Input.step_presented (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) (raw : List RawEvent) (cs : List (Cmd μ ε)) {a : Screen μ lim}
    (prior : a.Holds s.host.route) :
    let incoming := Input.dispatch delivery s raw
    let r := Input.step delivery mode p s raw cs
    ∃ c, Delivered mode p incoming.retry.isEmpty (update mode p s incoming cs).state
        r.2.published r.2.withdrawn c ∧ (c.next a).Holds r.1.host.route :=
  turn_presented mode p s _ cs _ prior (Input.dispatch_shows delivery s raw)

/-- One budget from the newest of the waiting samples. If samples were skipped, the monitor of
protected actions starts again, and the presentation is still the same one. -/
theorem Latency.step_presented (delivery : Coalesce.Mode) (mode : Mode μ) (p : Program σ μ ε ρ)
    (s : State σ μ lim) (queue : List (HostInput μ ρ)) (cs : List (Cmd μ ε))
    {r : Latency.Result σ μ ε ρ lim} (ok : Latency.step delivery mode p s queue cs = some r)
    {a : Screen μ lim} (prior : a.Holds s.host.route) :
    ∃ t c, (t = s ∨ t = Latency.interrupt s) ∧
      Delivered mode p (receiveInput p t r.held.event).retry.isEmpty
        (update mode p t (receiveInput p t r.held.event) cs r.held.event).state r.output.published r.output.withdrawn c ∧
      (c.next a).Holds r.state.host.route := by
  have plain (b : HostInput μ ρ) (rest : List (HostInput μ ρ))
      (eq : Latency.ordinary mode p s b rest cs = r) :
      ∃ t c, (t = s ∨ t = Latency.interrupt s) ∧
        Delivered mode p (receiveInput p t r.held.event).retry.isEmpty
          (update mode p t (receiveInput p t r.held.event) cs r.held.event).state
          r.output.published r.output.withdrawn c ∧ (c.next a).Holds r.state.host.route := by
    subst eq
    obtain ⟨c,did,holds⟩ := turn_presented mode p s (receiveInput p s b) cs b prior
      (receiveInput_shows p s b).1
    exact ⟨s,c,.inl rfl,did,holds⟩
  unfold Latency.step at ok
  split at ok
  · contradiction
  · exact plain _ _ (Option.some.inj ok)
  · split at ok
    · dsimp only at ok
      split at ok
      · exact plain _ _ (Option.some.inj ok)
      · cases Option.some.inj ok
        obtain ⟨c,did,holds⟩ := turn_presented mode p (Latency.interrupt s) (receiveInput p _ _) cs _
          (a := a) prior (receiveInput_shows p (Latency.interrupt s) _).1
        exact ⟨_,c,.inr rfl,did,holds⟩
    · exact plain _ _ (Option.some.inj ok)

namespace History

/-- The state that one input hands to the publisher, after its messages and commands. -/
def published (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) : State σ μ lim :=
  (update mode p e.prior (receiveInput p e.prior e.input) e.commands e.input).state

/-- What one entry of a single window did. It is computed from the call and the state before it, and
from the report whether a view was published. -/
def Did (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim) : Outcome μ lim → Prop :=
  Delivered mode p (receiveInput p e.prior e.input).retry.isEmpty (published mode p e)
    e.output.published e.output.withdrawn

/-- The presentation after these entries. It starts blank. -/
abbrev Last (mode : Mode μ) (p : Program σ μ ε ρ) :
    List (Entry σ μ ε ρ lim) → Screen μ lim → Prop :=
  Replay (Did mode p) Outcome.next .blank

/-- The replay has one result. -/
theorem Last.unique {mode : Mode μ} {p : Program σ μ ε ρ} {entries : List (Entry σ μ ε ρ lim)}
    {a b : Screen μ lim} (x : Last mode p entries a) (y : Last mode p entries b) : a = b :=
  Replay.unique (Did := Did mode p) (fun _ _ _ => Delivered.unique) x y

/-- One real budget from any state with a known presentation. -/
theorem step_presented (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (i : HostInput μ ρ) (cs : List (Cmd μ ε)) {a : Screen μ lim} (prior : a.Holds s.host.route) :
    let r := stepWith mode p s i cs
    ∃ c, Did mode p ⟨s,i,cs,r.1,r.2⟩ c ∧ (c.next a).Holds r.1.host.route :=
  turn_presented mode p s _ cs i prior (receiveInput_shows p s i).1

variable {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
  {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
  {entries : List (Entry σ μ ε ρ lim)}

/-- In every reachable state the router presents exactly the replayed screen. -/
theorem Run.presented (run : Run p cfg mode model initial s out entries) :
    ∃ last, Last mode p entries last ∧ last.Holds s.host.route := by
  induction run with
  | start ok =>
    obtain ⟨c,did,holds⟩ := step_presented (ρ := ρ) mode p (seed cfg model) .pump initial
      (a := .blank) ⟨rfl,rfl⟩
    rw [show stepWith mode p (seed cfg model) .pump initial = _ from ok] at did holds
    exact ⟨_,.snoc .nil did,holds⟩
  | step _ _ ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨c,did,holds⟩ := step_presented mode p _ _ _ prior
    rw [ok] at did holds
    exact ⟨_,.snoc last did,holds⟩

end History
end LeanGtk.Runtime

namespace LeanGtk.Windows.History
open WindowRoster Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-! ## A set of windows

A budget has three parts: the input of one window, the commands, and the publication. Only the last
one can change what a window presents. -/

/-- The same address is stored on both sides with the same presentation, or on neither. -/
def Steady (a b : Option (WindowState μ lim)) : Prop :=
  match a,b with
  | some v,some w => Route.Shows v.host.route w.host.route
  | none,none => True
  | _,_ => False

/-- Doing nothing is steady. -/
theorem Steady.refl (a : Option (WindowState μ lim)) : Steady a a := by
  cases a
  · trivial
  · exact Route.Shows.refl _

/-- Steady parts compose. -/
theorem Steady.trans {a b c : Option (WindowState μ lim)} (x : Steady a b) (y : Steady b c) :
    Steady a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | contradiction | exact Route.Shows.trans x y

/-- An unchanged routing state is steady. -/
theorem Steady.of_route {a b : Option (WindowState μ lim)}
    (same : a.map (·.host.route) = b.map (·.host.route)) : Steady a b := by
  cases a <;> cases b <;> simp only [Option.map_none,Option.map_some] at same <;>
    first
      | trivial
      | contradiction
      | exact ⟨congrArg Route.State.root (Option.some.inj same),
          congrArg Route.State.session (Option.some.inj same)⟩

private theorem cut_shows (cfg : Restricted.Profile) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    Route.Shows (Restricted.cutInput cfg p s i).state.route s.host.route ∧
      ((∀ raw, i ≠ .native raw) →
        (Restricted.cutInput cfg p s i).state.route.gate = s.host.route.gate) := by
  simp only [Restricted.cutInput,Restricted.deniedCut?]
  split
  · exact Runtime.receiveInput_shows p s i
  rename_i r eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i k
  split at eq <;> try contradiction
  cases eq
  exact ⟨⟨rfl,rfl⟩,fun other => (other _ rfl).elim⟩

/-- The input part of a budget keeps every presentation, in both profiles. It covers the wheel, a
drag, typing, a retry, a clock with its animation, a task and a staged scale. Only a window that gets
an event of the display can have another monitor of protected actions afterwards. -/
theorem stage_steady (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) :
    let n := (staged profile mode p m).1
    Steady n.state.windows[o]? m.state.windows[o]? ∧
      ((∀ raw w, m.turn? ≠ some (o,.native raw,w)) →
        (n.state.windows[o]?).map (·.host.route.gate) =
          (m.state.windows[o]?).map (·.host.route.gate)) := by
  have turned (q : Owner) (i : HostInput μ ρ) (w : WindowState μ lim)
      (windows : Std.HashMap Owner (WindowState μ lim)) (stored : m.state.windows[q]? = some w)
      (turn : m.turn? = some (q,i,w))
      (served : ∃ v, windows = m.state.windows.insert q v ∧ Route.Shows v.host.route w.host.route ∧
        ((∀ raw, i ≠ .native raw) → v.host.route.gate = w.host.route.gate)) :
      Steady windows[o]? m.state.windows[o]? ∧
        ((∀ raw w, m.turn? ≠ some (o,.native raw,w)) →
          (windows[o]?).map (·.host.route.gate) = (m.state.windows[o]?).map (·.host.route.gate)) := by
    obtain ⟨v,eq,shows⟩ := served
    rw [eq,Std.HashMap.getElem?_insert]
    split
    · rename_i same
      cases eq_of_beq same
      rw [stored]
      refine ⟨shows.1,fun other => congrArg some (shows.2 fun raw native => ?_)⟩
      subst native
      exact other raw w turn
    · exact ⟨.refl _,fun _ => rfl⟩
  intro n
  cases head : m.todo with
  | nil =>
    have same : n.state = m.state := by
      cases profile <;> simp only [n,staged,serve,Restricted.stage,head]
    rw [same]
    exact ⟨.refl _,fun _ => rfl⟩
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    cases found : m.state.windows[q]? with
    | none =>
      have same : n.state = m.state := by
        cases profile <;> simp only [n,staged,serve,Restricted.stage,head,found]
      rw [same]
      exact ⟨.refl _,fun _ => rfl⟩
    | some w =>
      have turn : m.turn? = some (q,i,w) := by simp [Machine.turn?,head,found]
      cases profile with
      | none =>
        refine turned q i w n.state.windows found turn ?_
        simp only [n,staged,serve,head,found]
        exact ⟨_,rfl,Runtime.receiveInput_shows _ _ i⟩
      | some cfg =>
        refine turned q i w n.state.windows found turn ?_
        simp only [n,staged,Restricted.stage,head,found]
        exact ⟨_,rfl,cut_shows cfg p (m.single w) i⟩

/-- The slot of an address that the publisher selects. -/
def slot? (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (o : Owner) :
    Option (Slot μ × WindowState μ lim) := paintedSlot? (selection p t).2.2.1 o

/-- Whether the new declaration or a new window was refused, so that the old views stay. -/
def refused (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) : Bool := (selection p t).2.2.2.isSome

/-- Whether every window gets a new view of a changed model. -/
def remodelled (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) : Bool :=
  t.changed && (selection p t).2.2.2.isNone

/-- The subscriptions that the publisher installs for one key. -/
def heard (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (key : WindowKey) : List (Sub μ) :=
  windowSubs key (publicationSubs p t (selection p t).2.1 (selection p t).2.2.2)

/-- What the publisher does with one selected slot. -/
def post (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim)
    (x : Slot μ × WindowState μ lim) : Runtime.Publication Unit μ lim :=
  paint mode (refused p t) (remodelled p t) (heard p t) x

/-- What the publisher does with one address, from the machine that it is given. -/
inductive Turned (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim)
    (o : Owner) : Outcome μ lim → Prop where
  /-- Its declaration was drawn and published. -/
  | drawn {x picture} : slot? p t o = some x → (post mode p t x).published = true →
      Runtime.DrawsWindow mode (offeredWindow (remodelled p t) x.2) x.1.window
        (heard p t x.1.window.key) picture →
      Turned mode p t o (.drawn picture)
  /-- Its slot was not published. The window ends only if it was asked to and nothing waits, and its view is withdrawn only if
  the publisher reports it. -/
  | undrawn {x} : slot? p t o = some x → (post mode p t x).published = false →
      Turned mode p t o (.quiet (endsWindow (refused p t) (remodelled p t) x.2) (post mode p t x).withdrawn)
  /-- It has a window but no slot any more: it was closed, or the program stopped declaring it. -/
  | removed : slot? p t o = none → (t.state.windows[o]?).isSome = true →
      Turned mode p t o .ended
  /-- It has neither. -/
  | absent : slot? p t o = none → t.state.windows[o]? = none →
      Turned mode p t o .kept

/-- One publication does one thing to an address. -/
theorem Turned.unique {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim}
    {o : Owner} {c d : Outcome μ lim} (h : Turned mode p t o c) (k : Turned mode p t o d) : c = d := by
  cases h with
  | drawn slot pub x =>
    cases k with
    | drawn slot' _ y =>
      cases Option.some.inj (slot.symm.trans slot')
      exact congrArg _ (x.unique y)
    | undrawn slot' no =>
      cases Option.some.inj (slot.symm.trans slot')
      rw [pub] at no
      contradiction
    | removed none _ | absent none _ => rw [slot] at none; contradiction
  | undrawn slot no =>
    cases k with
    | drawn slot' pub _ =>
      cases Option.some.inj (slot.symm.trans slot')
      rw [no] at pub
      contradiction
    | undrawn slot' _ =>
      cases Option.some.inj (slot.symm.trans slot')
      rfl
    | removed none _ | absent none _ => rw [slot] at none; contradiction
  | removed none there =>
    cases k with
    | drawn slot | undrawn slot => rw [none] at slot; contradiction
    | removed => rfl
    | absent _ no => rw [no] at there; contradiction
  | absent none no =>
    cases k with
    | drawn slot | undrawn slot => rw [none] at slot; contradiction
    | removed _ there => rw [no] at there; contradiction
    | absent => rfl

/-- A drawn outcome comes from a published slot only. -/
theorem Turned.picture {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim}
    {o : Owner} {picture : Picture μ lim} (h : Turned mode p t o (.drawn picture)) :
    ∃ x, slot? p t o = some x ∧ (post mode p t x).published = true ∧
      Runtime.DrawsWindow mode (offeredWindow (remodelled p t) x.2) x.1.window
        (heard p t x.1.window.key) picture := by
  generalize same : Outcome.drawn picture = c at h
  cases h with
  | drawn slot pub made => cases same; exact ⟨_,slot,pub,made⟩
  | undrawn _ _ => exact (Outcome.quiet_undrawn _ _ _ same.symm).elim
  | removed _ _ | absent _ _ => contradiction

/-- The claim about one address. A stored window presents its replayed screen. An address without a
window was never drawn, or it is retired and cannot come back. -/
def Holds (m : Machine σ μ ε ρ lim) (o : Owner) (a : Screen μ lim) : Prop :=
  match m.state.windows[o]? with
  | some w => a.Holds w.host.route
  | none => a = .blank ∨ (m.state.roster.live o = false ∧ o.birth ≤ m.state.roster.generation)

/-- A step that keeps every presentation and the roster keeps the claim. -/
theorem Holds.keep {m n : Machine σ μ ε ρ lim} {o : Owner} {a : Screen μ lim} (h : Holds m o a)
    (roster : n.state.roster = m.state.roster)
    (same : Steady n.state.windows[o]? m.state.windows[o]?) : Holds n o a := by
  unfold Holds at *
  rw [roster]
  cases old : m.state.windows[o]? <;> cases new : n.state.windows[o]? <;> rw [old] at h same <;>
    rw [new] at same <;> first | contradiction | exact h | exact h.keep same

/-- The publisher does one thing to each address, and the claim follows it. This covers a new window,
a view that failed, a declaration that failed, a closed window and the last one. -/
theorem publication_presented (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε) (born : Born t.state)
    (o : Owner) {a : Screen μ lim} (prior : Holds t o a) (busy : publicationIdle t = false) :
    ∃ c, Turned mode p t o c ∧ Holds (publication profile mode p t out).1 o (c.next a) := by
  let n := (publication profile mode p t out).1
  have result := (publication_map profile mode p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨roster,b,windows⟩ := result
  have lookup := congrArg (fun ws : Std.HashMap Owner (WindowState μ lim) => ws[o]?) windows
  rw [posted_lookup] at lookup
  change _ = match slot? p t o with | some x => some (post mode p t x).state | none => _ at lookup
  cases found : slot? p t o with
  | some x =>
    rw [found] at lookup
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    have before : a.Holds x.2.host.route := by
      have live : n.state.roster.live x.1.owner = true := by
        rw [show n.state.roster = _ from roster]
        exact (decide_owners p t).live x mem
      unfold Holds at prior
      rcases selection_blank p t x mem with stored | ⟨none,blank,_⟩
      · rw [stored] at prior
        exact prior
      · rw [none] at prior
        rcases prior with rfl | ⟨dead,old⟩
        · exact ⟨blank.1,blank.2.1⟩
        · have := (publication_retired profile mode p t out x.1.owner dead old).2.1
          rw [show (publication profile mode p t out).1.state.roster.live _ = _ from live] at this
          contradiction
    unfold Holds
    rw [lookup]
    dsimp only
    cases pub : (post mode p t x).published with
    | true =>
      have eq : post mode p t x = _ := paint_published _ _ _ _ x pub
      rw [eq] at pub
      obtain ⟨_,f,y,built,made,root,session,_⟩ := Runtime.publishWindow_installed _ _ _ _ pub
      have same := Runtime.State.framed_tree (offeredWindow (remodelled p t) x.2) x.1.window
      rw [← same.1,← same.2] at built
      refine ⟨_,.drawn found (by rw [eq]; exact pub) ⟨_,⟨f,y,built,made,rfl⟩,rfl⟩,?_⟩
      rw [eq]
      exact Runtime.installed before root session
    | false =>
      exact ⟨_,.undrawn found pub,(paint_kept _ _ _ _ x pub).holds before⟩
  | none =>
    rw [found] at lookup
    replace lookup : n.state.windows[o]? =
      if o ∈ (selection p t).2.1.removed then departure? t.state.windows o else none := lookup
    unfold Holds at prior ⊢
    rw [lookup]
    cases stored : t.state.windows[o]? with
    | none =>
      rw [stored] at prior
      refine ⟨_,.absent found stored,?_⟩
      have gone : departure? t.state.windows o = none := by simp [departure?,stored]
      simp only [gone,ite_self]
      rcases prior with rfl | ⟨dead,old⟩
      · exact .inl rfl
      · exact .inr (publication_retired profile mode p t out o dead old).2
    | some w =>
      rw [stored] at prior
      refine ⟨_,.removed found (by rw [stored]; rfl),?_⟩
      have missing : n.state.windows[o]? = none →
          n.state.roster.live o = false ∧ o.birth ≤ n.state.roster.generation := by
        intro gone
        refine ⟨?_,?_⟩
        · cases live : n.state.roster.live o with
          | false => rfl
          | true =>
            have kept := publication_retained profile mode p t out o (by simp [ledger?,stored]) live
            rw [show ledger? (publication profile mode p t out).1 o = none by
              unfold ledger?
              rw [show (publication profile mode p t out).1.state.windows[o]? = _ from gone]
              rfl] at kept
            contradiction
        · rw [show n.state.roster = _ from roster,(decide_owners p t).generation]
          exact Nat.le_succ_of_le (born o w stored)
      split
      · rename_i v hit
        have hit : departure? t.state.windows o = some v := by
          split at hit
          · exact hit
          · contradiction
        obtain ⟨u,stored',gone⟩ := departure_shows _ _ _ hit
        cases Option.some.inj (stored.symm.trans stored')
        exact gone.holds (ended := true) (withdrawn := false) prior
      · rename_i none
        exact .inr (missing (lookup.trans none))

/-- The machine that goes to the publisher after any input part of a budget. If input is left over there is none, and
neither if nothing has to be opened, closed or drawn. -/
def offering (profile : Option Restricted.Profile) (part : Machine σ μ ε ρ lim × Output μ ε) :
    Option (Machine σ μ ε ρ lim) :=
  if part.1.busy then none else
    let t := (flushCommands profile part.1 part.2).1
    if publicationIdle t then none else some t

/-- The machine that a budget hands to the publisher. A budget with input left over has none, and
neither has one after which nothing has to be opened, closed or drawn. -/
def offered? (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) : Option (Machine σ μ ε ρ lim) :=
  let part := staged profile mode p m
  if part.1.busy then none else
    let t := (flushCommands profile part.1 part.2).1
    if publicationIdle t then none else some t

/-- The machine whose budget an entry ran: after a launch the opened one, after an input the one that
admitted it. A rejected call and a host-only change ran none. -/
def Entry.source? (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (e : Entry σ μ ε ρ lim) : Option (Machine σ μ ε ρ lim) :=
  match e.prior,e.stage with
  | none,.start _ => (seed p cfg serialize).toOption
  | some m,.step i _ => (accept m i).toOption.map (·.1)
  | some m,.resume _ => some m
  | _,_ => none

/-- What a machine handed to the publisher, if any, did to one address. -/
inductive Offered (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (o : Owner) :
    Option (Machine σ μ ε ρ lim) → Outcome μ lim → Prop where
  | idle : Offered mode p o none .kept
  | turned {t c} : Turned mode p t o c → Offered mode p o (some t) c

/-- It did one thing. -/
theorem Offered.unique {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {o : Owner}
    {t : Option (Machine σ μ ε ρ lim)} {c d : Outcome μ lim} (h : Offered mode p o t c)
    (k : Offered mode p o t d) : c = d := by
  cases h with
  | idle => cases k; rfl
  | turned x => cases k with | turned y => exact x.unique y

/-- What one entry of a history did to one address. It is computed from the call and the state before
it. The state after it is not read. -/
def Did (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) (e : Entry σ μ ε ρ lim) :
    Outcome μ lim → Prop :=
  Offered mode p o ((e.source? p cfg serialize).bind (offered? profile mode p))

/-- What one window lifetime presents after these entries. It starts blank. -/
abbrev Last (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) :
    List (Entry σ μ ε ρ lim) → Screen μ lim → Prop :=
  Replay (Did profile mode p cfg serialize o) Outcome.next .blank

/-- The replay has one result. -/
theorem Last.unique {profile : Option Restricted.Profile} {mode : Runtime.Mode μ}
    {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {o : Owner}
    {entries : List (Entry σ μ ε ρ lim)} {a b : Screen μ lim}
    (x : Last profile mode p cfg serialize o entries a)
    (y : Last profile mode p cfg serialize o entries b) : a = b :=
  Replay.unique (Did := Did profile mode p cfg serialize o) (fun _ _ _ => Offered.unique) x y

/-- One real budget from any machine with a known presentation. This is the induction step for every
input, continuation and failure. -/
theorem proceed_presented (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) (o : Owner)
    {a : Screen μ lim} (prior : Holds m o a) :
    ∃ c, Offered mode p o (offered? profile mode p m) c ∧
      Holds (proceed profile p m mode).1 o (c.next a) := by
  let part := staged profile mode p m
  let b := flushCommands profile part.1 part.2
  have roster : part.1.state.roster = m.state.roster := (stage_actions profile mode p m).1
  have ran := issue_history profile part.1 part.2
  have input : Holds part.1 o a := prior.keep roster (stage_steady profile mode p m o).1
  have command : Holds b.1 o a := input.keep ran.roster (.of_route (ran.routes o))
  have state := (proceed_state profile p m mode).state
  change (proceed profile p m mode).1.state = (beforeOutput profile mode p part).1.state at state
  simp only [beforeOutput] at state
  have transfer {n : Machine σ μ ε ρ lim} {c : Screen μ lim}
      (eq : (proceed profile p m mode).1.state = n.state) (h : Holds n o c) :
      Holds (proceed profile p m mode).1 o c := by
    unfold Holds at *
    rw [eq]
    exact h
  unfold offered?
  dsimp only
  change ∃ c, Offered mode p o (if part.1.busy then none else
    if publicationIdle b.1 then none else some b.1) c ∧ _
  split
  · rename_i busy
    rw [ite_eq_left busy] at state
    exact ⟨_,.idle,transfer state input⟩
  rename_i done
  rw [ite_eq_right done] at state
  split
  · rename_i quiet
    have same := (publication_map profile mode p b.1 b.2).2
    rw [ite_eq_left quiet] at same
    exact ⟨_,.idle,transfer (state.trans (by rw [same])) command⟩
  · rename_i work
    have still : Born b.1.state := born.transfer (ran.roster.trans roster) fun q miss => by
      rw [show ledger? b.1 q = _ from ran.ledgers q,
        show ledger? part.1 q = _ from (stage_ledgers profile mode p m).2 q,miss]
      rfl
    obtain ⟨c,did,holds⟩ := publication_presented profile mode p b.1 b.2 still o command
      (by simpa using work)
    exact ⟨c,.turned did,transfer state holds⟩

/-- A change outside a budget keeps every presentation: a completed clipboard transfer, a drop, the
frame source, a freed slot, and the restart of the monitor of protected actions. -/
theorem Between.steady {m n : Machine σ μ ε ρ lim} {change : Change μ lim} (h : Between m change n)
    (o : Owner) : n.state.roster = m.state.roster ∧ Steady n.state.windows[o]? m.state.windows[o]? := by
  have unchanged (eq : n.state = m.state) :
      n.state.roster = m.state.roster ∧ Steady n.state.windows[o]? m.state.windows[o]? := by
    rw [eq]
    exact ⟨rfl,.refl _⟩
  cases h with
  | clipboard ok => exact unchanged (completeClipboard_ok ok).2.1
  | paste ok => exact unchanged (completePaste_ok ok).2.1
  | drop ok => exact unchanged (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact unchanged rfl
  | interrupt q =>
    refine ⟨rfl,?_⟩
    dsimp only
    rw [Std.HashMap.getElem?_modify]
    split
    · rename_i same
      cases eq_of_beq same
      cases m.state.windows[o]? with
      | none => trivial
      | some w => exact ⟨rfl,rfl⟩
    · exact .refl _

/-- Admission keeps every presentation, also when a new environment or a focus change is staged. -/
theorem accept_steady {m t : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error}
    (ok : accept m i = .ok (t,errors)) (o : Owner) :
    t.state.roster = m.state.roster ∧ Steady t.state.windows[o]? m.state.windows[o]? := by
  have same := accept_admitted ok
  refine ⟨same.roster,.of_route ?_⟩
  have h := congrArg (Option.map fun (s : Host.State μ lim) => s.route) (same.host o)
  simpa only [Option.map_map,Function.comp_def] using h

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- In every reachable machine each stored window presents exactly its replayed screen. -/
theorem Run.presented (run : Run profile p cfg mode serialize m entries) (o : Owner) :
    ∃ last, Last profile mode p cfg serialize o entries last ∧ Holds m o last := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (n,out) := Except.ok.inj ok
      have fresh : Holds first o .blank := by
        unfold Holds
        split
        · rename_i w stored
          have blank := ((seed_blank found).2 o w stored).1
          exact ⟨blank.1,blank.2.1⟩
        · exact .inl rfl
      obtain ⟨c,did,holds⟩ := proceed_presented profile mode p first (seed_opened found).born o fresh
      rw [turn] at holds
      refine ⟨_,.snoc (entries := []) .nil ?_,holds⟩
      simp only [Did,Entry.source?,found]
      exact did
  | @step _ _ i next out before ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨_,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    obtain ⟨roster,same⟩ := accept_steady accepted o
    have mid : Born t.state := before.fresh.born.transfer roster fun q miss =>
      ((admit_history accepted).2.2.1 q).trans miss
    obtain ⟨c,did,holds⟩ := proceed_presented profile mode p t mid o (prior.keep roster same)
    rw [turn] at holds
    refine ⟨_,last.snoc ?_,holds⟩
    simp only [Did,Entry.source?,accepted]
    exact did
  | @resume _ _ next out before ok ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨c,did,holds⟩ := proceed_presented profile mode p _ before.fresh.born o prior
    rw [ok] at holds
    exact ⟨_,last.snoc did,holds⟩
  | host before between ih =>
    obtain ⟨a,last,prior⟩ := ih
    obtain ⟨roster,same⟩ := between.steady o
    refine ⟨Outcome.next .kept a,last.snoc (c := .kept) ?_,prior.keep roster same⟩
    exact Offered.idle
  | rejected _ _ ih =>
    obtain ⟨a,last,prior⟩ := ih
    refine ⟨Outcome.next .kept a,last.snoc (c := .kept) ?_,prior⟩
    exact Offered.idle

/-- The same for one stored window. -/
theorem Run.window_presented (run : Run profile p cfg mode serialize m entries) {o : Owner}
    {w : WindowState μ lim} (stored : m.state.windows[o]? = some w) :
    ∃ last, Last profile mode p cfg serialize o entries last ∧ last.Holds w.host.route := by
  obtain ⟨last,replay,holds⟩ := run.presented o
  unfold Holds at holds
  rw [stored] at holds
  exact ⟨last,replay,holds⟩

end LeanGtk.Windows.History

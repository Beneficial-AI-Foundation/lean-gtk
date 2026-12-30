import LeanGtk.App.Windows

/-! # The view under the mouse pointer chooses its shape (Plan.md §4.6 H-1/H-4/H-5, §4.7 V-5, §5.4)

A view names a shape with `.pointer` or `.pointerAt`. The host is told the shape of a window when it
changes: `HostOutput.pointer` for the only window of a driver (macOS, Wayland, Windows, headless),
`Windows.Output.pointers` for the windows of a set (X11).

* **Whose shape.** That of an available view under the pointer, or on the path of the view that holds
  the grab (`pointer_shape_source`), and always the innermost answer (`pointer_shape_innermost`,
  `pointer_shape_grab`). Otherwise it is the arrow (`pointer_shape_arrow`).
* **Which tree.** Always the one on the screen (`pointer_shape_fresh`). So a function that the program
  has replaced is never asked again.
* **When.** After every step, drawn or not, and once for each change (`pointer_shape_once`).
* **Existing programs.** A tree that names no shape reports none (`pointer_shape_plain`), and to name
  one is not to take input (`pointer_shape_passive`).

During a grab, if its owner has no answer, the views around the owner are asked, and then it is the
arrow. So the shape does not change when a button inside a view with a shape is pressed.

What the system then shows is up to the backends (rows 23.18, 23.20, 23.23 and 23.24 of the ledger).
-/

namespace LeanGtk.Spec

open LeanGtk.Runtime

/-- PRIMARY SPEC
H-1, H-4, H-5. A shape other than the arrow is the answer of one view of the presented tree, asked
with the place relative to its frame. That view is neither hidden nor disabled, by itself or by a view
around it. Without a grab the pointer is inside the window, inside the frame of that view and inside
all clips around it, so a hit test for the views that name a shape accepts it. During a grab it is the
owner of the grab or a view around it. -/
def pointer_shape_source : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (s : State σ μ lim), s.host.route.Anchored →
    s.pointer = .arrow ∨ s.closed = false ∧ ∃ root, s.host.route.root = some root ∧
      ∃ (n : HitTarget μ lim) (p : Point), HitTarget.Route root n.node n.ancestors ∧
        n.node.source.props.pointer.bind (· (p - n.node.origin)) = some s.pointer ∧
        n.node.style.hidden = false ∧ n.node.style.disabled = false ∧
        n.node.source.props.hidden = false ∧ n.node.source.props.disabled = false ∧
        n.node.source.props.opacity ≠ 0 ∧
        match s.host.route.grab with
        | none => s.host.route.pointer = some p ∧ s.host.route.stream.inside = true ∧
            n.Eligible (·.props.pointer.isSome) p
        | some h => p = s.host.route.pointer.getD s.host.route.stream.last ∧
            n.node ∈ h.recipient.target.node :: h.recipient.target.ancestors

/-- PRIMARY SPEC
H-1. Without a grab the innermost answer wins. The hit test finds the front view under the pointer
among those that take input and those that name a shape. If the views on its path that are further
inside have no answer or are not under the pointer, then the answer of the next view under the pointer
is the shape. So a view in front that takes input covers the shapes behind it. -/
def pointer_shape_innermost : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (s : State σ μ lim) (root : LaidOut μ lim) (p : Point)
    (front : HitTarget μ lim) (inner outer : List (LaidOut μ lim)) (view : LaidOut μ lim)
    (x : PointerShape),
    s.closed = false → s.host.route.grab = none → s.host.route.root = some root →
    s.host.route.pointer = some p → s.host.route.stream.inside = true →
    hitTest root p (fun r => s.cfg.host.routing.accept r || r.props.pointer.isSome) = some front →
    front.node :: front.ancestors = inner ++ view :: outer →
    (∀ i ∈ inner, i.frame.contains p → Pointing.ask i p = none) →
    view.frame.contains p → Pointing.ask view p = some x → s.pointer = x

/-- PRIMARY SPEC
H-4. While a button is held, the same rule holds on the path of the view that holds the grab, at the
last place of the pointer. The place can be outside the frame of that view and outside the window. -/
def pointer_shape_grab : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (s : State σ μ lim) (h : Grab.Held μ lim)
    (inner outer : List (LaidOut μ lim)) (view : LaidOut μ lim) (x : PointerShape),
    let p := s.host.route.pointer.getD s.host.route.stream.last
    s.closed = false → s.host.route.grab = some h →
    h.recipient.target.node :: h.recipient.target.ancestors = inner ++ view :: outer →
    (∀ i ∈ inner, Pointing.able i = true → Pointing.ask i p = none) →
    Pointing.able view = true → Pointing.ask view p = some x → s.pointer = x

/-- PRIMARY SPEC
H-1, H-5. The shape is the arrow in a closed window and before the first view. Without a grab it is
the arrow outside the window, where the hit test finds nothing, where no view on the path has an
answer, and in the bar that covers the top of a full-screen window. -/
def pointer_shape_arrow : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (s : State σ μ lim),
    (s.closed = true → s.pointer = .arrow) ∧
    (s.host.route.grab = none →
      (s.host.route.root = none ∨ s.host.route.pointer = none ∨ s.host.route.stream.inside = false →
        s.pointer = .arrow) ∧
      ∀ root p, s.host.route.root = some root → s.host.route.pointer = some p →
        let front := hitTest root p fun r => s.cfg.host.routing.accept r || r.props.pointer.isSome
        ((∀ n, front = some n → ∀ t ∈ n.node :: n.ancestors, t.frame.contains p → Pointing.ask t p = none) →
          s.pointer = .arrow) ∧
        ∀ (chrome : WindowChrome) (content : LaidOut μ lim) bars, root = guardRoot chrome content bars →
          chrome.strip.contains p → s.pointer = .arrow)

/-- PRIMARY SPEC
V-5, H-4. The owner of a grab is always a view of the tree on the screen, so no view of an older tree
is ever asked. A new window starts like this. Input, messages and commands keep it, and so does a
publication of a window of its own or of a set. After a published view it holds whatever was there
before. -/
def pointer_shape_fresh : Prop :=
  ∀ (μ : Type) (lim : Limits) (mode : Mode μ),
    (∀ (σ ε ρ : Type) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
      (commands : List (Cmd μ ε)) (drive : Scheduler.Drive),
      (s.host.route.Anchored →
        (update mode p s (receiveInput p s e) commands e drive).state.host.route.Anchored) ∧
      let r := stepWith mode p s e commands
      (r.2.published ∨ s.host.route.Anchored → r.1.host.route.Anchored)) ∧
    (∀ (σ ε ρ : Type) (p : Program σ μ ε ρ) (cfg : Config μ lim),
      (startWith mode p cfg).1.host.route.Anchored) ∧
    ∀ (s : State Unit μ lim) (w : WindowSpec μ) (subs : List (Sub μ)),
      let post := publishWindow mode s w subs
      (post.published ∨ s.host.route.Anchored → post.state.host.route.Anchored)

/-- PRIMARY SPEC
V-5, V-10. One report for each change, for the view and the place that a step leaves behind, whether or
not it drew anything. For the only window of a driver: the output has a shape exactly if it differs
from the one told last, and a closed window reports nothing. For a set: when the input is settled, the
output names exactly the open windows whose shape differs from the one told last, each at most as
often as it is listed among the open windows. A window that is gone counts as the arrow. While
messages still wait, nothing is told and nothing is forgotten. -/
def pointer_shape_once : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (commands : List (Cmd μ ε)),
    let r := stepWith mode p s e commands
    r.1.pointed = r.1.pointer ∧
    r.2.pointer = if r.1.closed || r.1.pointer == s.pointed then none else some r.1.pointer) ∧
  (∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim),
    let r := startWith mode p cfg
    r.1.pointed = r.1.pointer ∧
    r.2.pointer = if r.1.closed || r.1.pointer == .arrow then none else some r.1.pointer) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Mode μ) (p : Program σ μ ε ρ)
    (m : Windows.Machine σ μ ε ρ lim),
    let next := (Windows.resume p m mode).1
    let out := (Windows.resume p m mode).2
    (m.settles p →
      (out.pointers.map Prod.fst).Sublist next.state.roster.owners ∧
      (∀ o x, (o,x) ∈ out.pointers ↔
        o ∈ next.state.roster.owners ∧ x = next.pointer o ∧ x ≠ m.told o) ∧
      ∀ o, next.told o = if o ∈ next.state.roster.owners then next.pointer o else .arrow) ∧
    (¬m.settles p → out.pointers = [] ∧ next.pointed = m.pointed)

/-- PRIMARY SPEC
V-10. As long as no view of the presented tree names a shape, the shape is the arrow, also during a
grab, and a window with the arrow reports nothing. -/
def pointer_shape_plain : Prop :=
  ∀ (σ μ : Type) (lim : Limits),
    let silent (s : State σ μ lim) : Prop := s.host.route.Anchored ∧
      ∀ root, s.host.route.root = some root → ∀ (n : HitTarget μ lim),
        n ∈ HitTarget.paintOrder root → n.node.source.props.pointer = none
    (∀ s, silent s → s.pointer = .arrow) ∧
    ∀ (ε ρ : Type) (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
      (commands : List (Cmd μ ε)),
      let r := stepWith mode p s e commands
      silent r.1 → s.pointed = .arrow → r.2.pointer = none

/-- SECONDARY SPEC
H-1. To name a shape is not to take input. The default rule for who takes pointer input does not look
at it, so clicks, hover, scrolling and grabs go where they went before. -/
def pointer_shape_passive : Prop :=
  ∀ (μ : Type) (r : Retained μ) (rule : Option (Point → Option PointerShape)),
    HitTarget.defaultAccept {r with props.pointer := rule} = HitTarget.defaultAccept r ∧
    Focus.defaultFocusable {r with props.pointer := rule} = Focus.defaultFocusable r

/-- SECONDARY SPEC
H-1. The running code skips the hit test in a tree where no view names a shape. The result is the
same. -/
def pointer_shape_fast : Prop :=
  ∀ (μ α : Type) (lim : Limits) (accept : Retained μ → Bool) (s : Route.State μ lim α),
    Route.shapeFast accept s = Route.shape accept s

end LeanGtk.Spec

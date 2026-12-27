import LeanGtk.App.Runtime
import LeanGtk.A11y.Fast.Diff

/-!
# Publishing accessible host state (Plan.md §4.9 X-1, §8.4 P-1, P-3)

Index the retained bridge table by its runtime state. Use the installed
dispatch geometry, even on failure or a deferred frame. A focus-only change
reuses descriptions under evidence for both layout and callback policy.
-/

namespace LeanGtk.Runtime.Accessibility
open A11y

variable {σ μ : Type} {lim : Limits}

/-- Current bridge table, including the absence of a published window. -/
structure Cache (s : State σ μ lim) where
  tree : Option A11y.Tree
  correct : tree = s.accessibility

/-- Install the first table directly from the runtime. -/
def initial (s : State σ μ lim) : Cache s := ⟨s.accessibility,rfl⟩

/-- Bridge operations cover opening, replacement of a range, and shutdown. -/
inductive Change where
  | unchanged
  | replace (tree : Option A11y.Tree)
  | splice (patch : Diff.Patch)

/-- Consume one bridge operation against the preceding accessible table. -/
def Change.apply (op : Change) (prev : Option A11y.Tree) : Option A11y.Tree :=
  match op with
  | .unchanged => prev
  | .replace next => next
  | .splice patch => prev.map patch.apply

/-- Retain the new table while exposing just the change to the bridge. -/
structure Output (prev : Option A11y.Tree) (s : State σ μ lim) where
  cache : Cache s
  change : Change
  exactChange : change.apply prev = cache.tree

/-- The same output for a state with the same accessible table. -/
def Output.carry {prev : Option A11y.Tree} {s t : State σ μ lim} (out : Output prev s)
    (same : t.accessibility = s.accessibility) : Output prev t :=
  ⟨⟨out.cache.tree,out.cache.correct.trans same.symm⟩,out.change,out.exactChange⟩

private def emit {s : State σ μ lim} (prev : Option A11y.Tree) (next : Cache s) :
    Output prev s :=
  match prev with
  | none => ⟨next,.replace next.tree,rfl⟩
  | some old =>
    match h : next.tree with
    | none => ⟨next,.replace none,h.symm⟩
    | some t => ⟨next,.splice (Diff.between old t),by
        rw [h]
        exact congrArg some (Diff.apply_between old t)⟩

/-- Refresh after a general publication, including any change of policy. -/
def publish (prev : Option A11y.Tree) (s : State σ μ lim) : Output prev s :=
  emit prev (initial s)

private def reuse (root : Option (LaidOut μ lim)) (policy : Policy μ)
    (old focus : Option NodeId) (prev : Option A11y.Tree)
    (ok : prev = root.map fun r => derive r old policy) :
    { next : Option A11y.Tree // next = root.map fun r => derive r focus policy } :=
  match root, prev with
  | none, _ => ⟨none,rfl⟩
  | some _, none => by contradiction
  | some r, some t =>
    let snap : Diff.Snapshot r policy := ⟨old,t,Option.some.inj ok⟩
    ⟨some (Diff.refocus snap focus).tree, congrArg some (Diff.refocus_eq snap focus)⟩

/-- Reuse descriptions only when the installed layout and callbacks are unchanged.
Only the old focus and cached table need to survive the model update. -/
def refocus {s : State σ μ lim} (cache : Cache s) (next : State σ μ lim)
    (layout : next.host.route.root = s.host.route.root)
    (policy : next.accessibilityPolicy = s.accessibilityPolicy)
    (old : { f // f = s.host.route.focus } := ⟨s.host.route.focus,rfl⟩) : Output cache.tree next :=
  have prior : cache.tree = next.host.route.root.map
      (fun r => derive r old.val next.accessibilityPolicy) := by
    rw [cache.correct,State.accessibility,layout,policy,old.property]
  if same : next.host.route.focus = old.val then
    ⟨⟨cache.tree,by rw [State.accessibility,same]; exact prior⟩,.unchanged,rfl⟩
  else
    let t := reuse next.host.route.root next.accessibilityPolicy old.val
      next.host.route.focus cache.tree prior
    emit cache.tree ⟨t.val,t.property⟩

/-- Every operation reconstructs the accessible tree of the current runtime state. -/
theorem Output.correct {prev : Option A11y.Tree} {s : State σ μ lim} (out : Output prev s) :
    out.change.apply prev = s.accessibility :=
  out.exactChange.trans out.cache.correct

private def focusState (s : State σ μ lim) : State σ μ lim × List Error :=
  match s.focus with
  | none => (s,[])
  | some id =>
    let r := Route.requestFocus (Host.routing s.cfg.host s.subscriptions) s.host.route id
    ({s with host.route := r.state, focus := none},r.errors)

/-- Reuse the incoming cache across deferred and focus-only publication.
The caller supplies the runtime's computed publication to avoid rendering twice. -/
def publication {ε ρ : Type} {s : State σ μ lim} (cache : Cache s)
    (mode : Mode μ) (p : Program σ μ ε ρ) (incoming : Host.Output μ lim)
    (w : Work σ μ ε lim) (layout : w.state.host.route.root = s.host.route.root)
    (policy : w.state.accessibilityPolicy = s.accessibilityPolicy)
    (post : Publication σ μ lim) (eq : post = Runtime.publish mode p incoming w)
    (old : { f // f = s.host.route.focus } := ⟨s.host.route.focus,rfl⟩) :
    Output cache.tree post.state :=
  if blocked : !(incoming.retry.isEmpty && w.state.host.queue.items.isEmpty) then
    have same : post.state = w.state := by simp only [eq,Runtime.publish,blocked,ite_true]
    refocus cache post.state (by rw [same,layout]) (by rw [same,policy]) old
  else if refresh : w.state.closed || w.state.closing || w.state.dirty || w.state.cfg.target.force then
    publish cache.tree post.state
  else
    have clean : post.state.host.route.root = s.host.route.root ∧
        post.state.accessibilityPolicy = s.accessibilityPolicy := by
      rw [eq]
      unfold Runtime.publish
      dsimp only
      split
      · contradiction
      split
      · grind
      split
      · grind
      change (focusState w.state).1.host.route.root = _ ∧
        (focusState w.state).1.accessibilityPolicy = _
      unfold focusState
      split
      · exact ⟨layout,policy⟩
      · exact ⟨(Route.requestFocus_root _ _ _).trans layout,policy⟩
    refocus cache post.state clean.1 clean.2 old

end LeanGtk.Runtime.Accessibility

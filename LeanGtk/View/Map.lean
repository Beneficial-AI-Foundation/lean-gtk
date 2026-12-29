import LeanGtk.View.Basic

/-!
# Reinterpreting a view's messages (Plan.md §4.7 V-8, §5.2)

Changing a message type postcomposes every event handler. The laws compare the
complete emitted node arrays, including handlers, with no equality assumption on
messages and no inspection of functions.
-/

namespace LeanGtk

variable {μ ν ρ : Type}

/-- Map both callbacks without changing the recognition threshold. -/
def DragGesture.map (f : μ → ν) (d : DragGesture μ) : DragGesture ν :=
  ⟨f ∘ d.changed, d.ended.map (fun k => f ∘ k), d.minimumDistance⟩

@[simp] private theorem drag_id (d : DragGesture μ) : d.map id = d := by
  simp [DragGesture.map,Function.comp_def]

private theorem drag_comp (f : μ → ν) (g : ν → ρ) (d : DragGesture μ) :
    d.map (g ∘ f) = (d.map f).map g := by
  simp [DragGesture.map,Option.map_map,Function.comp_def]

namespace Handlers

/-- Map immediate messages and the results of deferred handlers alike. -/
def mapMessages (f : μ → ν) (h : Handlers μ) : Handlers ν where
  onTap := h.onTap.map f
  drag := h.drag.map (DragGesture.map f)
  onDrop := h.onDrop.map (fun k => f ∘ k)
  onFileDrop := h.onFileDrop.map (fun k => f ∘ k)
  onHover := h.onHover.map (fun k => f ∘ k)
  onMagnify := h.onMagnify.map (fun k => f ∘ k)
  secretInput := h.secretInput
  onAdjust := h.onAdjust.map (fun k a => (k a).map f)
  onChange := h.onChange.map (fun k => f ∘ k)
  onAppear := h.onAppear.map f
  onDisappear := h.onDisappear.map f
  onResolve := h.onResolve.map (fun k owner value => f (k owner value))

/-- Identity leaves every handler unchanged. -/
@[simp] theorem mapMessages_id (h : Handlers μ) : h.mapMessages id = h := by
  simp [mapMessages,Function.comp_def,show DragGesture.map (@id μ) = id from funext drag_id]

/-- Postcomposition commutes with message mapping. -/
theorem mapMessages_comp (f : μ → ν) (g : ν → ρ) (h : Handlers μ) :
    h.mapMessages (g ∘ f) = (h.mapMessages f).mapMessages g := by
  simp [mapMessages, Option.map_map, Function.comp_def]
  exact congrArg (fun k => h.drag.map k) (funext (drag_comp f g))

end Handlers

namespace Node

/-- Map a node and every descendant in declaration order, preserving shape, identifiers,
properties, keys, state tags and initial state. -/
def mapMessages (f : μ → ν) (n : Node μ) : Node ν :=
  { n with handlers := n.handlers.mapMessages f,
           children := n.children.attach.map fun child => mapMessages f child.val }
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

/-- State the recursion without membership proofs. -/
theorem mapMessages_eq (f : μ → ν) (n : Node μ) :
    n.mapMessages f = { n with handlers := n.handlers.mapMessages f,
                               children := n.children.map (mapMessages f) } := by
  rw [mapMessages]
  simp

/-- `mapMessages` with its unfinished nodes on the heap. An application maps a view before anything has checked
its levels, so the levels must not use stack. -/
def mapWalk (f : μ → ν) (n : Node μ) : Node ν :=
  Walk.run walkShape (fun n children => { n with handlers := n.handlers.mapMessages f, children }) n

/-- Compiled code maps a view of any depth in constant stack. -/
@[csimp] theorem mapMessages_eq_mapWalk : @mapMessages = @mapWalk := by
  funext μ ν f n
  rw [mapWalk,Walk.run_eq]
  induction n using Walk.Shape.induct walkShape with
  | step n ih =>
    rw [mapMessages_eq,Walk.fold_eq,← Array.map_congr_left ih]
    rfl

/-- Mapping keeps the levels and the nodes. -/
theorem mapMessages_shape (f : μ → ν) (n : Node μ) :
    Nested.depth (n.mapMessages f) = Nested.depth n ∧ Nested.nodes (n.mapMessages f) = Nested.nodes n := by
  have kids (n : Node μ) : Nested.kids (n.mapMessages f) = (Nested.kids n).map (mapMessages f) := by
    rw [mapMessages_eq]
    exact Array.toList_map ..
  induction n using Nested.induct with | step n ih =>
  exact ⟨Nested.depth_congr (by rw [kids,List.map_map]; exact List.map_congr_left fun c mem => (ih c mem).1),
    Nested.nodes_congr (by rw [kids,List.map_map]; exact List.map_congr_left fun c mem => (ih c mem).2)⟩

/-- So the check of the limits says the same before and after. -/
theorem mapMessages_validate (f : μ → ν) (lim : Limits) (n : Node μ) :
    (n.mapMessages f).validate lim = n.validate lim :=
  validate_map (mapMessages f) (fun n => by rw [mapMessages_eq]; exact ⟨rfl,rfl⟩) lim n

/-- Identity leaves the full node tree unchanged. -/
@[simp] theorem mapMessages_id (n : Node μ) : n.mapMessages id = n := by
  have hc : n.children.map (mapMessages id) = n.children.map id := by
    apply Array.map_congr_left
    intro c hc
    exact mapMessages_id c
  rw [mapMessages_eq, hc, Handlers.mapMessages_id, Array.map_id]
  cases n; rfl
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem hc
  cases n
  simp at h ⊢
  omega

/-- Mapping twice agrees with mapping a composite throughout a tree. -/
theorem mapMessages_comp (f : μ → ν) (g : ν → ρ) (n : Node μ) :
    n.mapMessages (g ∘ f) = (n.mapMessages f).mapMessages g := by
  have hc : n.children.map (mapMessages (g ∘ f)) =
      n.children.map (mapMessages g ∘ mapMessages f) := by
    apply Array.map_congr_left
    intro c hc
    exact mapMessages_comp f g c
  rw [mapMessages_eq, mapMessages_eq g, mapMessages_eq f]
  simp only [Array.map_map, hc, Handlers.mapMessages_comp]
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem hc
  cases n
  simp at h ⊢
  omega

end Node

namespace View

/-- Embed a view in a larger message type. Previously emitted siblings are untouched. -/
def map (f : μ → ν) (v : View μ) : View ν :=
  ⟨fun acc => (⟨⟩, acc ++ v.nodes.map (Node.mapMessages f))⟩

/-- Only the roots of the supplied block are transformed. -/
theorem map_nodes (f : μ → ν) (v : View μ) :
    (map f v).nodes = v.nodes.map (Node.mapMessages f) := by
  simp [map, ViewM.nodes]

/-- V-8 identity on emitted trees, including their full typed handlers. -/
theorem map_id (v : View μ) : (map id v).nodes = v.nodes := by
  rw [map_nodes, show Node.mapMessages (μ := μ) id = id from funext Node.mapMessages_id,
    Array.map_id]

/-- V-8 composition on emitted trees. -/
theorem map_comp (f : μ → ν) (g : ν → ρ) (v : View μ) :
    (map (g ∘ f) v).nodes = (map g (map f v)).nodes := by
  rw [map_nodes, map_nodes, map_nodes, Array.map_map]
  exact Array.map_congr_left fun n _ => Node.mapMessages_comp f g n

end View
end LeanGtk

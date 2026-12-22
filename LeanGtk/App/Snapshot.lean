import LeanGtk.App.Program
import LeanGtk.Tree.Keyed
import LeanGtk.Tree.Paint
import LeanGtk.View.Stateful

/-!
# One application snapshot per message batch (Plan.md §4.7 V-5, §5.3, §5.7)

Update has no access to intermediate views. Only the final model supplies a
scene, and one checked reconciliation result feeds placement and paint. Keep
the ordered commands as values for the runtime. Rasterisation, presentation
and command execution are separate runtime stages.
-/

namespace LeanGtk.Snapshot

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Window inputs shared by all stages of one frame. -/
structure Context (lim : Limits) where
  fonts : LayoutFonts lim
  constraints : Constraints
  env : Env := {}
  scale : Scale := .one
  origin : Point := ⟨0,0⟩
  clip : Option Rect := none
  controls : ControlInput := {}

/-- Pending effects in application order, before executing any command. -/
structure Batch (σ μ ε : Type) where
  model : σ
  commands : List (Cmd μ ε) := []

/-- One model and all presentation artifacts derived from its scene. -/
structure Frame (σ μ ε : Type) (lim : Limits) extends Batch σ μ ε where
  title : String
  tree : Retained μ
  warnings : Array Keyed.Duplicate
  layout : LayoutResult μ lim
  painted : PaintedTree
  displayList : DisplayList
  /-- Damage tracking and the prepared renderer share the same display list. -/
  displayList_eq : displayList = painted.displayList

/-- Reference update in message order with each command block appended in order. -/
def update (p : Program σ μ ε ρ) (b : Batch σ μ ε) (m : μ) : Batch σ μ ε :=
  let (next,cmds) := p.update m b.model
  ⟨next,b.commands ++ cmds⟩

private def push (p : Program σ μ ε ρ) (b : Batch σ μ ε) (m : μ) : Batch σ μ ε :=
  let (next,cmds) := p.update m b.model
  ⟨next,cmds.reverseAux b.commands⟩

private def ordered (b : Batch σ μ ε) : Batch σ μ ε := ⟨b.model,b.commands.reverse⟩

/-- Fold the batch in linear command-list work, reversing the accumulator once. -/
def fold (p : Program σ μ ε ρ) (model : σ) (messages : List μ) : Batch σ μ ε :=
  ordered (messages.foldl (push p) ⟨model,[]⟩)

/-- The executable fold preserves message order and intra-update command order. -/
theorem fold_eq (p : Program σ μ ε ρ) (model : σ) (messages : List μ) :
    fold p model messages = messages.foldl (update p) ⟨model,[]⟩ := by
  have h (b : Batch σ μ ε) :
      ordered (messages.foldl (push p) b) = messages.foldl (update p) (ordered b) := by
    induction messages generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      simp [ordered,push,update]
  exact h ⟨model,[]⟩

/-- Reconciliation policy for a window, after selecting the final scene. -/
abbrev Prepare (μ : Type) := Limits → Option (Retained μ) → View μ → Result (Retained μ)

/-- Check the new declaration before resolving sibling keys. -/
def keyed : Prepare μ := fun limits old view => do
  let n ← view.checked limits
  return Reconcile.withResolver Keyed.resolve old n

/-- Expand typed local state using the same duplicate-key fallback as ordinary views. -/
def stateful : Prepare (LocalMsg μ) := fun limits old view =>
  LocalState.render limits old view Keyed.resolve

/-- Build the final scene once. No intermediate retained or painted frame is published. -/
def buildWith (prepare : Prepare μ) (cfg : Context lim) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (b : Batch σ μ ε) : Result (Frame σ μ ε lim) := do
  let scene := p.scene b.model
  let tree ← prepare lim old scene.content
  let measured ← tree.toLayout cfg.fonts cfg.env
  let layout ← measured.place cfg.constraints cfg.origin cfg.clip
  let painted ← layout.root.paint cfg.scale cfg.controls
  return ⟨b,scene.title,tree,Keyed.diagnostics tree,layout,painted,painted.displayList,rfl⟩

/-- Fold application messages before invoking the scene function. -/
def run (cfg : Context lim) (p : Program σ μ ε ρ) (old : Option (Retained μ))
    (model : σ) (messages : List μ) : Result (Frame σ μ ε lim) :=
  buildWith keyed cfg p old (fold p model messages)

/-- Apply local writes to the displayed owners before reordering. Stale setters,
wrong payloads and internal body messages abort the batch without a partial frame. -/
def edits (old : Option (Retained (LocalMsg μ))) (messages : List (LocalMsg μ)) :
    Result (Option (Retained (LocalMsg μ))) :=
  messages.foldlM (fun live msg => do
    match msg with
    | .app _ => return live
    | .set id payload =>
      let some tree := live | throw (.notFound "local state owner")
      return some (← LocalState.write tree id payload)
    | _ => throw (.invalidArgument "state resolution is not an event")) old

/-- Keep application messages in their original relative order. -/
def application (messages : List (LocalMsg μ)) : List (LocalMsg μ) :=
  messages.filter fun m => match m with | .app _ => true | _ => false

/-- Local setters change only the retained store. Application updates and commands
are independent of that store, so only dispatched application messages reach update. -/
def runLocal (cfg : Context lim) (p : Program σ (LocalMsg μ) ε ρ)
    (old : Option (Retained (LocalMsg μ))) (model : σ) (messages : List (LocalMsg μ)) :
    Result (Frame σ (LocalMsg μ) ε lim) := do
  let live ← edits old messages
  buildWith stateful cfg p live (fold p model (application messages))

/-- Expose each successful stage, including the exact input tree for layout and
the display list compiled from that placement. -/
theorem buildWith_ok (prepare : Prepare μ) (cfg : Context lim) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (b : Batch σ μ ε) (f : Frame σ μ ε lim)
    (h : buildWith prepare cfg p old b = .ok f) :
    f.toBatch = b ∧ f.title = (p.scene b.model).title ∧
    prepare lim old (p.scene b.model).content = .ok f.tree ∧
    f.warnings = Keyed.diagnostics f.tree ∧
    ∃ measured, f.tree.toLayout cfg.fonts cfg.env = .ok measured ∧
      measured.place cfg.constraints cfg.origin cfg.clip = .ok f.layout ∧
      f.layout.root.paint cfg.scale cfg.controls = .ok f.painted ∧
      f.displayList = f.painted.displayList := by
  simp only [buildWith,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl,by assumption,rfl,_,by assumption,by assumption,by assumption,rfl⟩

end LeanGtk.Snapshot

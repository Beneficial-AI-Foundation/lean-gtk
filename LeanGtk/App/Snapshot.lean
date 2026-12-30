import LeanGtk.App.Program
import LeanGtk.Tree.Keyed
import LeanGtk.Tree.Origin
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

/-! ## Where the handlers of a frame come from (review/PLAN.md §4b.inv) -/

/-- The root of a block of views. A block with several gets a group around them, which has the plain nature of a group. -/
theorem _root_.LeanGtk.ViewM.one_each {R : Nature μ → Prop} {v : View μ} (silent : R {kind := .group})
    (h : ∀ n ∈ v.nodes, n.Each R) : v.one.Each R := by
  unfold ViewM.one
  dsimp only
  split
  · exact h _ (Array.getElem_mem _)
  · refine .node (P := fun u : Node μ => R u.nature) silent fun c mem => h c ?_
    exact Node.mem_kids.mp mem

/-- **The views of a frame have the natures of the views that the program declares.** The old tree gives them
only identities and state. -/
theorem buildWith_each {R : Nature μ → Prop} (silent : R {kind := .group}) (cfg : Context lim) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (b : Batch σ μ ε) (f : Frame σ μ ε lim)
    (scene : ∀ n ∈ (p.scene b.model).content.nodes, n.Each R) (h : buildWith keyed cfg p old b = .ok f) :
    f.tree.Each R ∧ f.layout.root.Each R := by
  obtain ⟨_,_,made,_,_,measured,placed,_,_⟩ := buildWith_ok _ _ _ _ _ _ h
  have tree : f.tree.Each R := by
    simp only [keyed,ViewM.checked,bind,Except.bind,pure,Except.pure] at made
    split at made <;> try contradiction
    rename_i n checked
    split at checked <;> try contradiction
    cases checked
    rw [← Except.ok.inj made]
    exact Reconcile.atPath_each _ _ _ (ViewM.one_each silent scene)
  exact ⟨tree,Retained.toLayout_each tree measured placed⟩

/-- The same for the handlers alone. -/
theorem buildWith_every {P : Handlers μ → Prop} (silent : P {}) (cfg : Context lim) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (b : Batch σ μ ε) (f : Frame σ μ ε lim)
    (scene : ∀ n ∈ (p.scene b.model).content.nodes, n.Every P) (h : buildWith keyed cfg p old b = .ok f) :
    f.tree.Every P ∧ f.layout.root.Every P := buildWith_each (R := fun f => P f.handlers) silent cfg p old b f scene h

/-! ## No picture depends on a private text (review/PLAN.md §4b) -/

/-- Two frames that look the same: one title, one picture, one layout. Only the private texts of their views,
which `g` hides, may differ, and the models. -/
structure Frame.Alike (g : String → String) (a b : Frame σ μ ε lim) : Prop where
  title : a.title = b.title
  tree : a.tree.cover g = b.tree.cover g
  warnings : a.warnings = b.warnings
  root : a.layout.root.cover g = b.layout.root.cover g
  pass : a.layout.pass = b.layout.pass
  constraints : a.layout.constraints = b.layout.constraints
  painted : a.painted = b.painted

theorem Frame.Alike.displayList {g : String → String} {a b : Frame σ μ ε lim} (h : a.Alike g b) :
    a.displayList = b.displayList := by rw [a.displayList_eq,b.displayList_eq,h.painted]

private theorem one_cover (g : String → String) (v : View μ) : v.one.cover g =
    if h : (v.nodes.map (Node.cover g)).size = 1 then (v.nodes.map (Node.cover g))[0] else
      Node.group (v.nodes.map (Node.cover g)) := by
  unfold ViewM.one
  dsimp only
  by_cases h : v.nodes.size = 1
  · rw [dite_eq_left h,dite_eq_left (by rw [Array.size_map]; exact h),Array.getElem_map]
  · rw [dite_eq_right h,dite_eq_right (by rw [Array.size_map]; exact h),Node.cover_eq]
    rfl

/-- Two views that are the same but for the private texts have such roots. -/
theorem one_alike (g : String → String) {v w : View μ} (views : v.nodes.map (Node.cover g) = w.nodes.map (Node.cover g)) :
    v.one.cover g = w.one.cover g := by
  rw [one_cover,one_cover]
  simp only [views]

/-- Two views that are the same but for the private texts are accepted alike and get the same identities. -/
theorem keyed_alike (g : String → String) (old old' : Option (Retained μ)) (v w : View μ)
    (views : v.nodes.map (Node.cover g) = w.nodes.map (Node.cover g))
    (before : old.map (Retained.cover g) = old'.map (Retained.cover g)) :
    Both (fun a b => a.cover g = b.cover g) (keyed lim old v) (keyed lim old' w) := by
  have root := one_alike g views
  have valid : v.one.validate lim = w.one.validate lim := by
    rw [← Node.validate_cover g,root,Node.validate_cover]
  have key : v.one.key = w.one.key := by rw [← Node.cover_key g,root,Node.cover_key]
  have tree : (Reconcile.withResolver Keyed.resolve old v.one).cover g =
      (Reconcile.withResolver Keyed.resolve old' w.one).cover g := by
    unfold Reconcile.withResolver
    rw [← Reconcile.atPath_cover,← Reconcile.atPath_cover,before,root,key]
  unfold keyed ViewM.checked
  dsimp only
  rw [valid]
  cases w.one.validate lim with
  | error e => exact .error e
  | ok => exact .ok tree

/-- **Two scenes with the same views but for the private texts give the same picture**, or the same error. -/
theorem buildWith_alike (g : String → String) (cfg : Context lim) (p q : Program σ μ ε ρ)
    (old old' : Option (Retained μ)) (b c : Batch σ μ ε)
    (title : (p.scene b.model).title = (q.scene c.model).title)
    (views : (p.scene b.model).content.nodes.map (Node.cover g) = (q.scene c.model).content.nodes.map (Node.cover g))
    (before : old.map (Retained.cover g) = old'.map (Retained.cover g)) :
    Both (Frame.Alike g) (buildWith keyed cfg p old b) (buildWith keyed cfg q old' c) := by
  unfold buildWith
  refine (keyed_alike g old old' _ _ views before).bind fun s t tree => ?_
  have placed : Both (fun a b : LayoutResult μ lim => ({a with root := a.root.cover g} : LayoutResult μ lim) =
      {b with root := b.root.cover g})
      (s.toLayout cfg.fonts cfg.env >>= fun m => m.place cfg.constraints cfg.origin cfg.clip)
      (t.toLayout cfg.fonts cfg.env >>= fun m => m.place cfg.constraints cfg.origin cfg.clip) :=
    .of_map (by rw [← Retained.toLayout_place_cover,tree,Retained.toLayout_place_cover])
  have warnings : Keyed.diagnostics s = Keyed.diagnostics t := by
    rw [← Keyed.diagnostics_cover g,tree,Keyed.diagnostics_cover]
  rw [← bind_assoc,← bind_assoc]
  refine placed.bind fun x y layout => ?_
  injection layout with root pass constraints
  have paint : x.root.paint cfg.scale cfg.controls = y.root.paint cfg.scale cfg.controls := by
    rw [← LaidOut.paint_cover g,root,LaidOut.paint_cover]
  refine (Both.same paint).bind fun a b eq => ?_
  subst eq
  exact .ok ⟨title,tree,warnings,root,pass,constraints,rfl⟩

end LeanGtk.Snapshot

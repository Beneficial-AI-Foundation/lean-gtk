import LeanGtk.App.Snapshot
import LeanGtk.Tree.Fast.Update

/-!
# Opt-in keyed snapshot updates (Plan.md §4.7 V-5/V-6, §8.4 P-1/P-3)

The application model is the declared view key. Use a new cold session when
changing the program or context. Commands always come from the current batch.
-/

namespace LeanGtk.Snapshot.Incremental

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Keep the title and view together, so a model change calls the scene
function once and a repeat can use the original scene, including its title. -/
structure Input (p : Program σ μ ε ρ) where
  model : σ
  scene : Scene μ
  valid : scene = p.scene model

instance {p : Program σ μ ε ρ} [BEq σ] : BEq (Input p) where
  beq a b := a.model == b.model

instance {p : Program σ μ ε ρ} [BEq σ] [LawfulBEq σ] : LawfulBEq (Input p) where
  rfl := by intro a; exact BEq.rfl (a := a.model)
  eq_of_beq := by
    rintro ⟨a,_,rfl⟩ ⟨b,_,rfl⟩ h
    have same : a = b := eq_of_beq (show a == b from h)
    cases same
    rfl

/-- Check the primary window with the same node budget as the full pipeline. -/
def declaration (lim : Limits) (p : Program σ μ ε ρ) (key : Input p) : Result (Node μ) :=
  key.scene.content.checked lim

/-- Retain warnings and layout with the painted tree. -/
def draw (cfg : Context lim) (tree : Retained μ) :
    Result ((Array Keyed.Duplicate × LayoutResult μ lim) × PaintedTree) := do
  let measured ← tree.toLayout cfg.fonts cfg.env
  let layout ← measured.place cfg.constraints cfg.origin cfg.clip
  let painted ← layout.root.paint cfg.scale cfg.controls
  return ((Keyed.diagnostics tree,layout),painted)

/-- The previous snapshot or the live tree after edits. -/
abbrev Prior (cfg : Context lim) (p : Program σ μ ε ρ) :=
  UpdateSession.Prior (declaration lim p) (draw (μ := μ) cfg)

private def input [BEq σ] {cfg : Context lim} {p : Program σ μ ε ρ}
    (prior : Prior cfg p) (model : σ) : Input p :=
  match prior with
  | .cold _ => ⟨model,p.scene model,rfl⟩
  | .clean c | .dirty c _ =>
    if c.view.key.model == model then c.view.key else ⟨model,p.scene model,rfl⟩

private theorem input_eq [BEq σ] [LawfulBEq σ] {cfg : Context lim} {p : Program σ μ ε ρ}
    (prior : Prior cfg p) (model : σ) :
    (input prior model).scene = p.scene model := by
  cases prior with
  | cold => rfl
  | clean c | dirty c _ =>
    simp only [input]
    split
    · rename_i h
      rw [c.view.key.valid, eq_of_beq h]
    · rfl

/-- Snapshot including the current batch's title and effects. -/
def frame (title : String) (b : Batch σ μ ε)
    (f : UpdateSession.Frame μ (Array Keyed.Duplicate × LayoutResult μ lim)) : Frame σ μ ε lim :=
  ⟨b,title,f.tree,f.extra.1,f.extra.2,f.painted,f.commands,f.exactList⟩

/-- Return the new snapshot alongside its cache and root sibling changes. -/
def step [BEq σ] [LawfulBEq σ] (cfg : Context lim) (p : Program σ μ ε ρ)
    (prior : Prior cfg p) (b : Batch σ μ ε) :=
  let key := input prior b.model
  (UpdateSession.step key prior).map fun u => (frame key.scene.title b u.frame,u)

/-- The full snapshot including diagnostics, commands, layout and pixels'
source is identical, and failures agree at each stage. -/
theorem step_eq [BEq σ] [LawfulBEq σ] (cfg : Context lim) (p : Program σ μ ε ρ)
    (prior : Prior cfg p) (b : Batch σ μ ε) :
    (step cfg p prior b).map Prod.fst = buildWith keyed cfg p prior.view.current b := by
  let key := input prior b.model
  have h : (step cfg p prior b).map Prod.fst =
      ((UpdateSession.step key prior).map UpdateSession.Updated.frame).map (frame key.scene.title b) := by
    change ((UpdateSession.step key prior).map fun u => (frame key.scene.title b u.frame,u)).map Prod.fst = _
    cases UpdateSession.step key prior <;> rfl
  rw [h, UpdateSession.step_eq_reference]
  unfold UpdateSession.reference buildWith keyed
  rw [show declaration lim p key = key.scene.content.checked lim from rfl,
    show key.scene = p.scene b.model from input_eq ..]
  dsimp only
  cases (p.scene b.model).content.checked lim with
  | error => rfl
  | ok n =>
    simp only [Except.map, Except.bind, Bind.bind, Pure.pure, Except.pure, UpdateSession.fresh, draw, frame]
    cases (Reconcile.withResolver Keyed.resolve prior.view.current n).toLayout cfg.fonts cfg.env
      <;> simp only
    rename_i m
    cases m.place cfg.constraints cfg.origin cfg.clip <;> simp only
    rename_i l
    cases l.root.paint cfg.scale cfg.controls <;> simp only

end LeanGtk.Snapshot.Incremental

import LeanGtk.App.Snapshot

/-! # A single coherent frame before rasterisation (Plan.md §4.7 V-5) -/

namespace LeanGtk.Spec

open Snapshot

/-- All stages see the same final model. Each output is the next stage's input. -/
def FrameEquation {σ μ ε ρ : Type} {lim : Limits} (prepare : Prepare μ)
    (cfg : Context lim) (p : Program σ μ ε ρ) (old : Option (Retained μ))
    (model : σ) (messages : List μ) (f : Snapshot.Frame σ μ ε lim) : Prop :=
  let b := messages.foldl (Snapshot.update p) ⟨model,[]⟩
  f.toBatch = b ∧ f.title = (p.scene b.model).title ∧
  prepare lim old (p.scene b.model).content = .ok f.tree ∧
  f.warnings = Keyed.diagnostics f.tree ∧
  ∃ measured, f.tree.toLayout cfg.fonts cfg.env = .ok measured ∧
    measured.place cfg.constraints cfg.origin cfg.clip = .ok f.layout ∧
    f.layout.root.paint cfg.scale cfg.controls = .ok f.painted ∧
    f.displayList = f.painted.displayList

/-- PRIMARY SPEC
All updates run before view construction. Command blocks stay in message order
and each block retains the order returned by its update (V-5). -/
def snapshot_updates : Prop :=
  ∀ (σ μ ε ρ : Type) (p : Program σ μ ε ρ) (model : σ) (messages : List μ),
    Snapshot.fold p model messages = messages.foldl (Snapshot.update p) ⟨model,[]⟩ ∧
    (Snapshot.fold p model messages).model =
      messages.foldl (fun current m => (p.update m current).1) model

/-- PRIMARY SPEC
Every successful keyed frame, from model through actual display list, equals
the pipeline on the single final value of the application fold (V-5). -/
def snapshot_frame : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Context lim) (p : Program σ μ ε ρ)
    (old : Option (Retained μ)) (model : σ) (messages : List μ) (f : Snapshot.Frame σ μ ε lim),
    Snapshot.run cfg p old model messages = .ok f →
      FrameEquation keyed cfg p old model messages f

/-- PRIMARY SPEC
The same equation holds with local state, using the displayed tree after all
setter edits and forwarding only application messages to update (V-5). -/
def snapshot_local : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Context lim) (p : Program σ (LocalMsg μ) ε ρ)
    (old : Option (Retained (LocalMsg μ))) (model : σ) (messages : List (LocalMsg μ))
    (f : Snapshot.Frame σ (LocalMsg μ) ε lim),
    runLocal cfg p old model messages = .ok f →
      ∃ live, edits old messages = .ok live ∧
        FrameEquation Snapshot.stateful cfg p live model (application messages) f

end LeanGtk.Spec

import LeanGtk.App.Frame
import LeanGtk.Spec.Correctness.Snapshot

/-! # Presentation of one complete frame (Plan.md §4.7 V-5, §4.3 R-4 and R-10) -/

namespace LeanGtk.Spec

open Presentation

/-- The exact native operations for the reference raster and computed damage. -/
def Presented {σ μ ε : Type} {lim : Limits} (t : Presentation.Target)
    (previous : Option Front) (out : Output σ μ ε lim) : Prop :=
  let d := out.snapshot.displayList
  out.front.target = t ∧ out.front.displayList = d ∧ out.front.surface = fresh t d ∧
  out.front.surface.Bounded lim ∧ out.front.surface.Premul ∧
  out.delta = dirty t previous d ∧ out.ops = upload t.format (fresh t d) out.delta

/-- PRIMARY SPEC
Every successful update presents the reference rendering of the ordered message
fold's single model, retaining exactly those bytes for the next frame (V-5). -/
def frames : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Snapshot.Context lim)
    (t : Presentation.Target) (p : Program σ μ ε ρ) (old : Option (Retained μ))
    (model : σ) (messages : List μ) (previous : Option Front) (out : Output σ μ ε lim),
    Presentation.run cfg t p old model messages previous = .ok out →
      FrameEquation Snapshot.keyed cfg p old model messages out.snapshot ∧ Presented t previous out

/-- PRIMARY SPEC
The same full pipeline equation holds for local writes, with application messages
folded in their original relative order and all setters applied before layout (V-5). -/
def frames_local : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Snapshot.Context lim)
    (t : Presentation.Target) (p : Program σ (LocalMsg μ) ε ρ)
    (old : Option (Retained (LocalMsg μ))) (model : σ) (messages : List (LocalMsg μ))
    (previous : Option Front) (out : Output σ (LocalMsg μ) ε lim),
    Presentation.runLocal cfg t p old model messages previous = .ok out →
      (∃ live, Snapshot.edits old messages = .ok live ∧
        FrameEquation Snapshot.stateful cfg p live model (Snapshot.application messages) out.snapshot) ∧
      Presented t previous out

/-- PRIMARY SPEC
A native blit covers every changed in-bounds pixel, or every pixel on the first
frame. Its bytes are precisely the requested format of the reference surface
within that rectangle (V-5, R-4, R-10). -/
def frames_transfer : Prop :=
  ∀ (σ μ ε : Type) (lim : Limits) (t : Presentation.Target) (previous : Option Front)
    (f : Snapshot.Frame σ μ ε lim) (out : Output σ μ ε lim),
    present t previous f = .ok out →
    ∀ (x y : Int), (fresh t f.displayList).InB x y →
      (∀ b, previous = some b → b.surface.get x y ≠ (fresh t f.displayList).get x y) →
      ∃ op ∈ out.ops, op.rect.contains ⟨x,y⟩ ∧ op.format = t.format ∧
        op.bytes = Surface.rectBytes t.format (fresh t f.displayList) op.rect

end LeanGtk.Spec

import LeanGtk.Spec.Correctness.X11Present
import LeanGtk.Backend.X11.Session
import LeanGtk.App.Runtime

/-! # Live X11 partial uploads (Plan.md §4.10 B-8, §8.4 R-4, R-10) -/

namespace LeanGtk.Spec

open X11.Present X11.Wire

/-- PRIMARY SPEC
The live X11 session sends no requests for empty damage. Otherwise its
accepted requests reconstruct exactly the native upload in order. Each
tile's wire origin and bytes refer to the same source interval (B-8, R-10). -/
def partial_present_requests : Prop :=
  ∀ lim t pending fmt s delta rs,
    let ops := Presentation.upload fmt s delta
    X11.Session.frameRequests lim t pending ops = .ok rs →
    (ops = #[] → rs = []) ∧
    ∀ op ∈ ops, ∃ cs, X11Sent lim t op cs ∧ rs = cs.toList.map (·.request t) ∧
      ∀ c ∈ cs, ∃ i, i + c.count ≤ area op ∧ 0 < c.count ∧ c.Placed op i ∧
        c.pixels = op.bytes.extract (4*i) (4*(i+c.count))

/-- PRIMARY SPEC
Every published runtime step uploads exactly the clipped damage of its
fresh pixels against the staged front. Every changed pixel is covered
even when the previous front cannot be reused (R-4, B-8). -/
def partial_present_live : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
      (s : Runtime.State σ μ lim) (e : HostInput μ ρ) (cs : List (Cmd μ ε)),
    let staged := (Runtime.update mode p s (Runtime.receiveInput p s e) cs e).state
    let t := staged.cfg.target
    let prev := staged.front.map Runtime.Cache.toFront
    let (n,out) := Runtime.stepWith mode p s e cs
    out.published →
    ∃ b d, n.front = some b ∧ b.surface = Presentation.fresh t d ∧
      out.present = Presentation.upload t.format b.surface (Presentation.dirty t prev d) ∧
      ∀ old, prev = some old → ∀ x y, b.surface.InB x y →
        old.surface.get x y ≠ b.surface.get x y →
        ∃ op ∈ out.present, op.rect.contains ⟨x,y⟩ ∧ op.format = t.format ∧
          op.bytes = Surface.rectBytes t.format b.surface op.rect

/-- PRIMARY SPEC
Exposure and mapping force a fresh upload. A forced, missing or incompatible
front causes full damage, even for identical display lists (R-4, B-8). -/
def partial_present_fallback : Prop :=
  (∀ {σ μ : Type} {lim : Limits} (s : Runtime.State σ μ lim) (e : Event),
    e.raw = .window .expose ∨ e.raw = .window .mapped →
    (Runtime.window s e).dirty = true ∧ (Runtime.window s e).cfg.target.force = true) ∧
  ∀ (t : Presentation.Target) prev d,
    (t.force = true ∨ ∀ b, prev = some b → ¬ Presentation.reusable t b) →
    Presentation.dirty t prev d = .full

end LeanGtk.Spec

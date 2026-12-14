import LeanGtk.Event.DragDrop

/-! # Internal transfers and drop targets (Plan.md §4.11 C-4) -/

namespace LeanGtk.Spec
open DragDrop

/-- PRIMARY SPEC
Each internal delivery consumes a live drag on a real release of its primary
button. The payload is unchanged, valid UTF-8 text without NUL, within the
clipboard byte bound. The foremost live owner under the release explicitly
accepts text (C-4). -/
def internal_drop : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (accept : Accept)
    (grab : Grab.State μ lim) (s : State lim) (e : Event) (out : Drop lim),
    (step ctx accept grab s e).2 = some out →
    (step ctx accept grab s e).1 = none ∧
    (∃ d p, s = some d ∧ live ctx grab = some d.source ∧ d.source.button = ctx.primary ∧
      e = ⟨.pointer p,false⟩ ∧ p.action = .up ctx.primary ∧ p.position = out.position ∧
      d.source.owner = out.source ∧ d.payload = out.payload) ∧
    front ctx out.position = some out.target ∧ accept out.target .text = true ∧
    out.payload.text.utf8ByteSize ≤ lim.clipboard ∧ out.payload.text.contains '\x00' = false

/-- PRIMARY SPEC
Every foremost drop owner is the first visible covering layer from front to
back, eligible through its ancestor clips and enabled states, at the same
lifecycle birth as the current session (C-4). -/
def drop_geometry : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (p : Point) (owner : Lifecycle.Owner),
    front ctx p = some owner →
    ∃ t, (HitTarget.frontToBack ctx.root).find? (SecureAction.covers p) = some t ∧
      t.Eligible (fun _ => true) p ∧ t.id = owner.id ∧
      Lifecycle.owner? ctx.session t.id = some owner

/-- SECONDARY SPEC
Every format negotiation requires acceptance at the current foremost owner,
without accessing payload data (C-4). -/
def drop_format : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (accept : Accept)
    (format : Format) (p : Point) (owner : Lifecycle.Owner),
    targetAt ctx accept format p = some owner →
    front ctx p = some owner ∧ accept owner format = true

end LeanGtk.Spec

import LeanGtk.Backend.X11.Resources

/-! # Typed resource obligations (Plan.md §4.10 B-4, B-5) -/

namespace LeanGtk.Spec
open X11 X11.Ids X11.Resources

/-- A fresh identifier is reserved, a destroyed subtree is revoked and
quarantined, and ordinary uses keep all dependencies reserved. -/
def X11Effect {lim : Limits} (info : Wire.Setup.Info) (s : Ids.State lim) (n : Nat)
    (auth : List Handle) (u : Update lim) (a : Action) : Prop :=
  match a with
  | .use => u.created = none ∧ ∀ h ∈ auth, u.ids.Held h.id n
  | .create k id parent =>
    ∃ h p, u.created = some h ∧ Parent info s auth parent p ∧
      h.id = id ∧ h.kind = k ∧ h.birth = n ∧ s.grant.accepts id ∧
      id ∉ s.rows.map Entry.id ∧ u.ids.Live h ∧ u.ids.Held id n ∧
      ∀ x ∈ p.toList ++ auth, u.ids.Held x.id n
  | .destroy k id =>
    u.created = none ∧ ∃ h ∈ auth, h.kind = k ∧ h.id = id ∧ s.Live h ∧
      s.grant.accepts id ∧ u.ids.Dead h ∧ u.ids.Held id n ∧
      ∀ r ∈ s.rows, r.retired = none → h ∈ r.ancestors →
        u.ids.Dead r.handle ∧ u.ids.Held r.id n

/-- PRIMARY SPEC
B-4 and B-5. The sequence packet encodes the operation actually inspected.
Barriers publish no IDs. For ordinary submissions each operand, including
resource-valued attributes, is authorized and the action respects the setup
grant, advances the table trace, and has the exact lifetime effect. -/
def x11_resources : Prop :=
  ∀ (lim : Limits) info (s : Ids.State lim) seq caps op auth tag (out : Submitted lim),
    Resources.issue info s seq caps op auth tag = .ok (some out) →
    out.sent.serial = seq.next ∧ encoded lim caps out.op = .ok out.sent.bytes ∧
    s.Trace out.ids ∧ (out.ids.rows.map Entry.id).Nodup ∧
    (if out.sent.entry.sync then
      out.ids = s ∧ out.created = none ∧ out.op = .window .getInputFocus
     else
      Checked info s seq.next auth out.toPrepared ∧ out.ids.last = seq.next ∧
      ∃ d, inspect lim out.op = some d ∧
        (∀ o ∈ d.refs, Authorized info s auth o) ∧
        X11Effect info s seq.next auth out.toUpdate d.action)

/-- PRIMARY SPEC
B-4 and B-5. After any intervening table actions, the real submission path
cannot allocate an outstanding ID or use a revoked generation as authority.
A barrier does not submit the caller's operation. -/
def x11_resources_lifetime : Prop :=
  ∀ (lim : Limits) info (s t : Ids.State lim) seq caps op auth tag (out : Submitted lim),
    s.Trace t → Resources.issue info t seq caps op auth tag = .ok (some out) →
    out.sent.entry.sync = false →
    (∀ h, s.Dead h → h ∉ auth) ∧
    (∀ id n h, s.Held id n → t.acknowledged < n → out.created = some h → h.id ≠ id)

end LeanGtk.Spec
